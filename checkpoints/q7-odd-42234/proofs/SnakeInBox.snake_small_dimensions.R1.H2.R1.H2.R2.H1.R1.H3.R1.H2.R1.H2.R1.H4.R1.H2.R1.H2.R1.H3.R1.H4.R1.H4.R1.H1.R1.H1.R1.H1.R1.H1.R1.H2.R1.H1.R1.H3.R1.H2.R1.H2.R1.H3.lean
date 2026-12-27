import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419363561) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 3375481) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 16711884953)) (node (node (lf 385055) (lf 141303956250817) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 12885426183) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 6376104017)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (node (lf 8120705081) (lf 138553766936676) (lf 8120705081) (lf 8120705081)) (lf 5839151171) (lf 68726792429613))) (node (node (node (lf 1597587) (lf 66527500640313) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 4362592303) (lf 6241869901)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 16643981319) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 7181492323)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 128654940913716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 12544200348022960848916) (lf 139104396091597))) (node (node (node (lf 581639) (lf 2072811) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 12885426181) (lf 6912532515) (lf 6912532515)) (lf 35738356228129) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 3260687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 14362001425) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 13134568226422340206660)) (node (node (lf 119307280507029) (lf 3440955) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 119859653066816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 9150666052579048063144)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 12617996333166656897094) (lf 7584210991))) (node (node (node (lf 9887797121271134814212) (lf 17249050845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 16643981317) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 778327)) (node (node (lf 86321931657363) (lf 3490073) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 15638143173) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228276263) (lf 125358687682646) (lf 4228276263) (lf 4228276263)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 5973401625) (lf 1076488969238724782)))) (node (node (node (node (lf 548871) (lf 141303419314353) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 52233044189211)) (node (node (lf 1433745) (lf 141303889133760) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 6376005665)) (node (node (lf 5838659603) (lf 3227943) (lf 5838659603) (lf 5838659603)) (node (lf 91882494649641645491191824) (lf 126455112319016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053955576194228418) (lf 62129454243881)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 138553901154406) (lf 35737953542185) (lf 35737953542185)) (lf 102157552558725185994768402) (lf 132507057873125))) (node (node (node (lf 73733) (lf 1693419987324829752) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 68725718605909)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 10200743953) (lf 7315234859) (lf 7315234859)) (lf 15369674949) (lf 7181459491)) (node (node (lf 31338296188951) (lf 3424565) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 1630343) (lf 1925307) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 139103053766813)) (node (node (lf 84672462880915) (lf 3178773) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 15301640209) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 13134568226422339960868)) (node (node (lf 119307817394325) (lf 3309885) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 131954281152576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 7449960495))) (node (node (node (lf 1286277) (lf 141304224522429) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 139271) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 6376087639)) (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 972891882010476680) (lf 13208337187768711561254)) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103820838) (lf 136353804124246) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7583965261) (lf 68727060930667)) (node (node (lf 1335331) (lf 3408241) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 66526426865689) (lf 62129856913489)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 12765570287955624935450)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 15301640199) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 1585318752055656480)) (node (node (lf 118207768879251) (lf 3457321) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 12684861595) (lf 3424599) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (lf 51132995624981) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 141303956054201) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 10200743941) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 6241820749)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 12080021521) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 57731139264549)) (node (node (lf 84626873552489231146975240) (lf 3359031) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 4228112407) (lf 3539297) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 120960574849172) (lf 9298226494919463764140))) (node (node (node (lf 11342651529) (lf 68726792364093) (lf 11342651529) (lf 11342651529)) (node (lf 1035920284480454790) (lf 15301640197) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691389105) (lf 995415378645057692)) (node (node (lf 46731190509587) (lf 3326229) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 15704342545) (lf 7449485359) (lf 7449485359)) (lf 14564335815) (lf 129757943210148)) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442524836) (lf 119860995244116) (lf 103366442524836) (lf 103366442524836)) (lf 14027448519) (lf 61030076801067)) (node (node (lf 2214846489) (lf 3359083) (lf 2214846489) (lf 2214846489)) (lf 35738222026797) (lf 118761685827734) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 901182) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 10200743943) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933327044768) (lf 6376054815)) (node (node (lf 117110136316053) (lf 3244321) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 1044953874766004360) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3293515) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149972701069334) (lf 128657491050586) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16174948559) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3539313) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 136903762043093) (lf 13577312605488510992432)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 14832853195)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 15704342535) (lf 102816082665643) (lf 102816082665643)) (lf 11953940561512599404548) (lf 6913040483)) (node (node (lf 963853893275631750) (lf 3244331) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 14832378013) (lf 3178841) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 51132995510293) (lf 139104127639725))) (node (node (node (lf 1105927) (lf 140754200232120) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 12080021509) (lf 3154452519) (lf 3154452519)) (lf 1581121) (lf 8389369885)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 12885426193) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 59930430971973)) (node (node (lf 84628054252200188107194376) (lf 3506487) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 16712081641)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 52232641470535) (lf 7584211047))) (node (node (node (lf 630801) (lf 1711436585126035516) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 15704342533) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 1826911)) (node (node (lf 46732801155093) (lf 3277079) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 14564253833) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 4362346521) (lf 3195245) (lf 4362346521) (lf 4362346521)) (lf 33539064504349) (lf 5973401685) (lf 131407411994799))) (node (node (node (lf 647185) (lf 7382745150) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 12080021511) (lf 97318121808009) (lf 97318121808009)) (lf 5570601027) (lf 122610177982622)) (node (node (lf 7822230220957683957892) (lf 3457315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 138548666662936) (lf 62125695688745) (lf 62125695688745)) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 126459138850916) (lf 3825639449) (lf 3825639449)) (lf 6107603027) (lf 62129722662957)) (node (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 136903762043033) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 548869) (lf 141303419363537) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 1117012018962530456)) (node (node (lf 647199) (lf 141304157634800) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 6376103969)) (node (node (lf 2080579607) (lf 3309861) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 129206375243971) (lf 66527500755045)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 3825541145) (lf 128658296356966) (lf 3825541145) (lf 3825541145)) (lf 5839151123) (lf 110016382146554406048989228))) (node (node (node (lf 1597603) (lf 206716307046488) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 4362592287) (lf 8389369947)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 16644104312) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 13745439023113) (lf 3309873) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 131953475846196) (lf 434227) (lf 434227)) (lf 14027432139) (lf 16175145191)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 12544200349672429617172) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 2072795) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 12885991488) (lf 6912598055) (lf 6912598055)) (lf 35738221944865) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3293455) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 15503909063) (lf 13134568226422340206628)) (node (node (lf 88520954929289) (lf 3522875) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782356) (lf 125357211287616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 1925227)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 12617996333166656897046) (lf 7449960551))) (node (node (node (lf 1286289) (lf 16980484317) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 16644087928) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115288670369) (lf 6376054815)) (node (node (lf 99516071190675) (lf 3522841) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 14564237449) (lf 13208364209916567371846)) (node (node (lf 50031738707987) (lf 3162439) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228276247) (lf 126458199326806) (lf 4228276247) (lf 4228276247)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 725166411895472272) (lf 3309935) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977629) (lf 66526426882073) (lf 1974385)))) (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 51133398278171)) (node (node (lf 1695889) (lf 3162371) (lf 1695889) (lf 1695889)) (node (lf 25841543503907) (lf 14362402902) (lf 25841543503907) (lf 25841543503907)) (lf 111063963566275) (lf 6241853473)) (node (node (lf 5838725143) (lf 3375401) (lf 5838725143) (lf 5838725143)) (node (lf 91882494649641645356941328) (lf 128654135607336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 6241624093) (lf 3539285) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 131957099724906) (lf 35737953542169) (lf 35737953542169)) (lf 1744981) (lf 139104396091627))) (node (node (node (lf 172037) (lf 1693419987324829752) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 1187845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516143) (lf 51133398294557)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 10201735192) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 48932092846103) (lf 3473717) (lf 48932092846103) (lf 48932092846103)) (node (lf 483379) (lf 116560715481146) (lf 483379) (lf 483379)) (lf 14027432133) (lf 15638257833)) (node (node (lf 2080595991) (lf 3473761) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 120960776315076) (lf 9298240007368016167084))) (node (node (node (lf 1122313) (lf 1794235) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 14362386518) (lf 127005338443943) (lf 127005338443943)) (lf 11806208974138999439392) (lf 139103053717709)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 15302008932) (lf 1433647) (lf 1433647)) (lf 14027382981) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447589) (lf 136352327729216) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 122609976533143) (lf 7449927759))) (node (node (node (lf 1679493) (lf 1153060608667254972) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 1187847) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 6376087631)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 1044949476048404616) (lf 13208364209916567142438)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103820822) (lf 138552827412566) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 12396716465226540220432) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3441009) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 8120901657) (lf 62129856913457)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3375485) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 12765561280206010400794)) (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 15301927012) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1585318752055590944)) (node (node (lf 118208171548823) (lf 3522857) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 6241755211) (lf 66528037642281)) (node (node (lf 14832345243) (lf 3473751) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 138554572243056) (lf 66524279119897) (lf 66524279119897)) (lf 46734814781461) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 136904835801273) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 105565935583406) (lf 8389369941)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 16712016101)) (node (node (lf 6375596055) (lf 3195235) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764056) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 208915598770268) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583015338118) (lf 15301910628) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691389089) (lf 1135028616763703452)) (node (node (lf 46732801122323) (lf 3162391) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 15704662122) (lf 3154468903) (lf 3154468903)) (lf 15638077639) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3473729) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442524820) (lf 125358553464916) (lf 103366442524820) (lf 103366442524820)) (lf 14966989007) (lf 13355938164705535475786)) (node (node (lf 4362346527) (lf 3391851) (lf 4362346527) (lf 4362346527)) (lf 35738222026781) (lf 999917878962077846) (lf 132507192058063))) (node (node (node (lf 918828892453732484) (lf 770110) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 10201653272) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3277089) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 128653061865496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 130857454854342)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 16174948557) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 4362592315) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 13758931139) (lf 7181475939)) (node (node (lf 963857191877664902) (lf 3260715) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607913) (lf 119858847760436) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 12544200349672429731908) (lf 139104396091621))) (node (node (node (lf 73735) (lf 136904768684216) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260921) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 12886089792) (lf 11611234469) (lf 11611234469)) (lf 14430036163) (lf 59930430971941)) (node (node (lf 88520954929301) (lf 3522871) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 52232641470487) (lf 62129856897103))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 15704563818) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728441) (lf 6376087639)) (node (node (lf 46732801187861) (lf 3375385) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 15637995657) (lf 61029942616163)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228325427) (lf 136353669906516) (lf 4228325427) (lf 4228325427)) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 87045020344130017658339344) (lf 3309933) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 66526426882133) (lf 1080995317913796814))) (node (node (node (lf 253959) (lf 141304224751857) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 12080701492) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 122610177917086)) (node (node (lf 7822230220957885309060) (lf 3522851) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 98967321215016) (lf 62126769446959) (lf 62126769446959)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 1946378261) (lf 3162451) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 128658162139236) (lf 8120639541) (lf 8120639541)) (lf 5704933443) (lf 68727060930637)) (node (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 16711885013) (lf 141303419363565))))) (node (node (node (node (node (lf 155655) (lf 141303419347177) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 3424633) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 141304157634752) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 6376071249)) (node (node (lf 47830836387863) (lf 3162407) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 119858042454056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 6241394717) (lf 3424597) (lf 6241394717) (lf 6241394717)) (node (lf 8120639529) (lf 131956831289446) (lf 8120639529) (lf 8120639529)) (lf 6107586627) (lf 110016824881924623630434348))) (node (node (node (lf 873787397950718084) (lf 206716307046456) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 516155) (lf 6241869853)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 14295867589) (lf 6913024035)) (node (node (lf 31337759301653) (lf 3375413) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 121510599237829) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 2072763) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 14227767301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568176) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3326223) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 14630469649) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 119307817394327) (lf 3178813) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363446580124630417428) (lf 126456722931776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 12617969311018801217558) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 16912449541) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197695665) (lf 778319)) (node (node (lf 117108257235091) (lf 3162395) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 15637979273) (lf 13208364209916567371814)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3422871575) (lf 128657222615126) (lf 3422871575) (lf 3422871575)) (lf 1712209) (lf 1941613)) (node (node (lf 864779649745649808) (lf 3342703) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311925) (lf 8120901717) (lf 62129856946281)))) (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 12765570287955625001034)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 14630469639) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 6241787937)) (node (node (lf 84023517438318590189256710) (lf 3408169) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 131952670539816) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 66528037642341)) (node (node (lf 10805813403) (lf 3359063) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 136355146301546) (lf 66524816023605) (lf 66524816023605)) (lf 48933972369429) (lf 132507057873101))) (node (node (node (lf 303109) (lf 141303956185305) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 1089553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516127) (lf 68725718605901)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 11274616849) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 18143619751945) (lf 3506485) (lf 18143619751945) (lf 18143619751945)) (node (lf 417827) (lf 117660227125306) (lf 417827) (lf 417827)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 4228112411) (lf 3490145) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 120960776315028) (lf 8855504637150434525356))) (node (node (node (lf 9739988966106397196292) (lf 138554170359994) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 15435874321) (lf 3288719399) (lf 3288719399)) (lf 14564253893) (lf 130307497435301)) (node (node (lf 119307280490633) (lf 3375425) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 138551351017536) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 122060287959238) (lf 7449927727))) (node (node (node (lf 1417373) (lf 7449862207) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 1105937) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 6376087583)) (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (lf 1044953874094915720) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396146674166186006) (lf 125358956118106) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14027448525) (lf 59930565189709)) (node (node (lf 2885984291) (lf 3457393) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 12691900403601495457816) (lf 62129856716849)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 12765570287405265141786)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 15435874311) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 1585318751787155488)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035) (lf 13282160193960349040680)) (node (node (lf 10805813397) (lf 3490135) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 138555109113976) (lf 35737953443865) (lf 35737953443865)) (lf 51133264076821) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 140754200363224) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 11274616837) (lf 2751782947) (lf 2751782947)) (lf 105565935583390) (lf 6241820701)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 12027664488512300269574) (lf 59930162520101)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3309923) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 237585) (lf 208915598770236) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 1135028616763637916)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 16107044881) (lf 4228243499) (lf 4228243499)) (lf 14027382921) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 3522881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167217803412) (lf 126458065109076) (lf 101167217803412) (lf 101167217803412)) (lf 16040730831) (lf 13355938164705535475754)) (node (node (lf 2214830105) (lf 3441003) (lf 2214830105) (lf 2214830105)) (lf 68723839311931) (lf 122060220711062) (lf 132507192058031))) (node (node (node (lf 253969) (lf 7382745150) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 11274616839) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3391779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 131951596797976) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 130857454854310)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 136354072559706) (lf 4362543157) (lf 4362543157)) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 16711885015) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597575) (lf 203416228479026) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 1810525)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 16107044871) (lf 129205167038635) (lf 129205167038635)) (lf 14295802051) (lf 6778806339)) (node (node (lf 963857191810515078) (lf 3309867) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7084346957107568115856) (lf 125356405981236) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755205) (lf 15638257893)) (node (node (lf 14832345237) (lf 3391835) (lf 14832345237) (lf 14832345237)) (lf 106115288703145) (lf 12544200349672429731860) (lf 132507057823949))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 12482723845) (lf 6912548903) (lf 6912548903)) (lf 35738356260913) (lf 68725718556701)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 14227767313) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 57731139018789)) (node (node (lf 84122774184073) (lf 3359035) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286613) (lf 116561118134336) (lf 33538930286613) (lf 33538930286613)) (lf 5436465223) (lf 16175145129)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 47834326425623) (lf 62129856897071))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 16107044869) (lf 57727649128487) (lf 57727649128487)) (lf 106115557105825) (lf 778331)) (node (node (lf 83417800140907063963435012) (lf 3408153) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 14564335813) (lf 61029942616103)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 4228325415) (lf 138552693194836) (lf 4228325415) (lf 4228325415)) (lf 14966972615) (lf 16040960235)) (node (node (lf 106113677910173) (lf 3342701) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 48934106603545) (lf 1080995317913796782))) (node (node (node (lf 385031) (lf 141304224751809) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 12482723847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 122609909481630)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 4093878299) (lf 3227987) (lf 4093878299) (lf 4093878299)) (node (lf 4362543145) (lf 131956697071716) (lf 4362543145) (lf 4362543145)) (lf 5704933395) (lf 68727060930605)) (node (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 14564368537) (lf 132507192107217))))) (node (node (node (node (node (lf 286727) (lf 141303419347153) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 52233044189259)) (node (node (lf 1302673) (lf 141304157569216) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 6376071201)) (node (node (lf 5838675991) (lf 3211559) (lf 5838675991) (lf 5838675991)) (node (lf 91882494582086001678942224) (lf 125355600674856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 8120639513) (lf 136354877866086) (lf 8120639513) (lf 8120639513)) (lf 6107586579) (lf 110016824881924623227781164))) (node (node (node (lf 1089541) (lf 206716306915384) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 51133398294605)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 16912539772) (lf 4094009387) (lf 4094009387)) (lf 15369609413) (lf 7181459523)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 16712016103)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 1925339) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3522835) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 14630920282) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 13134568224772871192612)) (node (node (lf 88520954912905) (lf 3277117) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464594523139899412) (lf 128655746220096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 12617996333166656798742) (lf 7449960527))) (node (node (node (lf 1679505) (lf 141304224653501) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 16912523388) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197630113) (lf 778271)) (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 105563317338136) (lf 11745452199) (lf 11745452199)) (lf 1044953874766020804) (lf 108202919607636519910162470)) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228177943) (lf 131955757547606) (lf 4228177943) (lf 4228177943)) (lf 7583965263) (lf 62129722712165)) (node (node (lf 864779649611399312) (lf 3375473) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723839311917) (lf 5973385241) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 12765570287955625000986)) (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 1585318752055656528)) (node (node (lf 87421443301523) (lf 3424553) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 62129454227497)) (node (node (lf 10537361557) (lf 3408215) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 138554169589866) (lf 31339638497305) (lf 31339638497305)) (lf 51132995625029) (lf 132507057873069))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 11275477032) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 59930430972003)) (node (node (lf 31338296188949) (lf 3522869) (lf 31338296188949) (lf 31338296188949)) (node (lf 417811) (lf 119859250413626) (lf 417811) (lf 417811)) (lf 15906513101) (lf 16175145189)) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 118761551593620) (lf 9298240007368015970476))) (node (node (node (lf 9740061023700435124228) (lf 2072701) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783718705347707014) (lf 14630821978) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744829) (lf 1135028616763703500)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 15436226662) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 129757943210180)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 61030076801099)) (node (node (lf 35736342749209) (lf 3178857) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 122060287959190) (lf 110620845065368920025317422))) (node (node (node (lf 1679517) (lf 901214) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 1187975) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595480224) (lf 6376054863)) (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 1044953874766020744) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103722518) (lf 126458467762266) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 132505178595533) (lf 59930565189677)) (node (node (lf 3422855203) (lf 3482023) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 14564384981) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 3416479) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4362592315) (lf 14967087323)) (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 15436144742) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11953868503918561476612) (lf 1585317652275527712)) (node (node (lf 711652314142883974) (lf 3195179) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833321) (lf 116560312827956) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 13282196226605860044840)) (node (node (lf 12684894365) (lf 3539287) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 48933972254741) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 105015844126878) (lf 8389369933)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 12483436602) (lf 97318390292645) (lf 97318390292645)) (lf 12027736546106338197510) (lf 55531981545509)) (node (node (lf 84628054252200188107210760) (lf 3473719) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661834789) (lf 131953878499386) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 52232775721043) (lf 7584211051))) (node (node (node (lf 368657) (lf 208915598639164) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 1135028616360984732)) (node (node (lf 46731190542357) (lf 3227927) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 16107315312) (lf 7449468971) (lf 7449468971)) (lf 15638143175) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366241058964) (lf 128657088397396) (lf 103366241058964) (lf 103366241058964)) (lf 13893198023) (lf 13355938164705535279146)) (node (node (lf 4362346525) (lf 3457387) (lf 4362346525) (lf 4362346525)) (lf 33539064504365) (lf 1777753) (lf 131407411994831))) (node (node (node (lf 385041) (lf 7382745150) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 11275395112) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 122610177982670)) (node (node (lf 7822122132367603810436) (lf 3424547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 136349643374616) (lf 35737416622121) (lf 35737416622121)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 138553095848026) (lf 3825639465) (lf 3825639465)) (lf 5839167571) (lf 62129722662989)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 14564384921) (lf 13577312605488242360368)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 532543) (lf 6241869909)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 15369543875) (lf 6778806307)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 126455917625396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 14832607389) (lf 3440987) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 12544182333624451366932) (lf 132507057823917))) (node (node (node (lf 319495) (lf 1153058409375531192) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 12483338298) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260897) (lf 105181121517887267174711324)) (node (node (lf 5570256915) (lf 3244303) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 14228267092) (lf 12685025453) (lf 12685025453)) (lf 14430101703) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 3391803) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 117660629778496) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 16712016041)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 52232641372183) (lf 7584211023))) (node (node (node (lf 630829) (lf 17249050861) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 16107217008) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728433) (lf 6376054863)) (node (node (lf 83418980732527781374738436) (lf 3424537) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 16912621692) (lf 11879702699) (lf 11879702699)) (lf 15638077637) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 3293509) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228325399) (lf 119861129461846) (lf 4228325399) (lf 4228325399)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 106113677910169) (lf 3211631) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 8120901719) (lf 1080995317913600174))) (node (node (node (lf 647175) (lf 141304224686273) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 12483354682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 6376104025)) (node (node (lf 1677910035) (lf 3195173) (lf 1677910035) (lf 1677910035)) (node (lf 62125695672361) (lf 105564391079976) (lf 62125695672361) (lf 62125695672361)) (lf 120410416455883) (lf 1908841)) (node (node (lf 6241361947) (lf 3277139) (lf 6241361947) (lf 6241361947)) (node (lf 4362543129) (lf 136354743648356) (lf 4362543129) (lf 4362543129)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 136903762026649) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x227445188dd131204e465485a29a2b340420f8d149a0329242fa8d01082a292409580fd005e00b401580291a52290443e888114ca29746af8a450c66168c4c189851312227444f88a311ba243450c892d0272215c42981cd079a1dd45288d61107611a437f873505ea09a451a4d61805a00ac1d08a3906c60d126afc88114ba30242e886590986357669d8a549a53107c6804d1386460d12680ca490bea292464ac0fd192904ae083812a9973350c624412b8256344a61dc79d00e5244e452891292171e24407412b949204ac2eb80fd1972290461d8d2514720c8c48583671a52243444e8927186d242e2eb80fd025630ec680890a987722042f38a5d148a30ec6048a550cb234ea487ca07121d356e39f883a9973292407e841f197135666a888569aaf199443b4c49805e00b46244d5589521b3a6a9c7a1102934763d08d1c9aa32edc4944d4f976e26126a6c7b91a971a643714d498d321ba26a3cce51489351634c87b90e021b926a1cd1f121935063e688709a7f130c3794d3d8cba34ee3dc886e9a730bb404c4d37930a1a5c69ac89f135134ce39088349a6334844a74d2f8cca1a542a0c54110dd34b63e5886e9a5725141f84d298bae349e41a8ceb805a00a437f873f19d534961d088389a4723844518a0b104d348650b8926986f00b40158c371071340668985d70466340c60b883d14aa0eac6804d1f942e26e268ec7a300e5242e0168029107220d41d083ab0dfe28e451a832304ca0da45e6890a9a3704e468cca0b1a2f26bc4704d15906a1ce43938c6114b9344e2f58a609a231ce441a4c3b8bce30ea687c4c314a934363e186ec9a1712942d54d09926228844a64d038466305c6814d07913e2812472ca0f11c934165028a0712a1340e52a873f1a0308f451a4cb98bce32e267fc23d14a933f6439854d10e133ee0428167117a239e50888e699f31bfc0168029047a09a452a83030e42297267bc6ff0bf620ea67ac7750e02302a679c66110e533c620a887299df098451a4ced869e1b52675c265146933a6334887299cf1f044384ce5805e00ac66f4ce394122fc43724ce1895601ca66fc5770b3d33761ea885699b722844884cd9894216aa3d3c7a700e5335e3948cd5875620da669c6330b4533463e58ccf8cca21ba15bc3a107ea11a41e5835110920adc16f81fd054133364738a1111a9332e32c886e9993211418d8882998f215c662ca031987285c50a4cc18be220ea65fc5f1107132f6017802b184132ee38d883a9973291465bcc93181132d61d08836996717d441a4cb1805a00ac191834506d232be5e68924995b0eac655c73f18d532a63418872994f1ee4652c9b90dca328e44e89c499431cfc6344c9f8cba21ca64ec6590b9d325e3858c969937130c64ccc8d0de5325e0168029183b30741324c47988e244264ac5cf192719644394c45988a24c2648c31b08e5323e3d986f4991b1ecc4384c8b90fa322639f8836990f22944974c858756320e18d828498fb31f44c14c81868a31fe4938c7d913a31ee501882698f310240394c779406285c493834498eb228c4c449bd90fa20e24c3c9bd13de261a639c34518e326244d7892c98df0eac6354c6d942e260a635c5f5107531a61d2883a98cf2fa44954c658d42318e3e186e298c3295462fc7b910e131761ce8c5b87ea3162628c69918a13166113835098af1dd45284c558dc6314e6068a0098a300bc01686c517f220a2627c7f7189b281450389ea9897188c42b4c498d321b12623c9ef141131164538a01104d24264ff890898870f0449ec8a7127931062e0854b10dd30fe1928c3d805a00ac1a24c3b948a30e62618c1e983b30744884c3787420d1451c4c358e3620d2619c5fb106930c625985c10a9a1b8a617c7b310f130b61d08c2b910220da614c4c30df1309e45f8c2593fe259a611c6a1103930862bc859e983f17bc2e84c1d914228244144bf797ee249a60dc579148930662038472982f130c39386f8982b23ac48dc9e11235304e19283db068130461918377047a0d143748c0f924a303651089c298171a643614c098be2173a603c96b141e25625fec6d30da214cc3cf80728abf157c5fe4c058d361d9c3aa4c038fa60262600c69b0ed61d4a5ffc69b0ed62f043a989d1942628844e84bfd85e202625fdc9c31442242a5fcc9b917ef285c5014bf5821604245f74bf3926e2fc64f789c897df09041218bbd977a00425f6c0cb0b392fae10186d497d322844de4be7820e0daa5f2c23d06d12f865f0898c97c72274493834297c3229c4c04bd3802208445e946478c8e01ca5efc8bd17bb01845edc89111612f663da86e497af222c0084bd580222f4e030888b141e22ba5e8c369179f28045e6ca2112612f2e38686c2978f2f1c45d4bc992d62f1e50789748f33226c4bc47978f321e5c0394bc5884a21c25e1c77517830f9442a4bbf898617325dec085111e284445e4bbb917a02125dcc853176f227c50c4bb593e628845004bb38e0e20925d8c70d10492ebe07885ae975b0e044134bab8e0e208a5d4c2270da52e9e58f870716452e965aa870716b12e8e2eb8b99174312a42d54b9f86f60e0458a4b9d973a2dfc5c3870117212e765ce8b790e0e2df25cec7030e1a2e125cdc5df16c12e665cc85e50bbe2d3a5cccb5b0bb22da25cbc033018a063c0b9808700e5) (ReplayFast.packedGroup 6 0x1b9e569869b0dce2b5c3b387b50e0209544dc82030bae29ac51580a9014a026c3608ded15b6208c5008a051416229c44f88a3138627ac47086e50dc61fbc3f8823303d611d428b853d055609f466f83731566084c1d188fd11fe240c555888d1122225c6f7888b1156257c008804f092e033c09a4ded891a1b6405580a9014a022c0448a6f0bea1cfc1408ded09d5337e12a8983124e29ac51580a9014a026c4118a01140a229c44f8931138627ac37286e30fde1fc411984750a2e14f413e837319be224444788b112b600440308497065203442be83430316167266fc2cd14d6026c45e892112ca021418284b5083a042c416c32306d51b9e4c1820315a61a6c2eb8cdf0dce20b44188adb1046280445389c30f8602a405286e50466380639e82809bff1d6c3aa851509f137f63e18cf89bf7074c20e8448905b1a6c2eb80a9014a09f41438233105a2b6c4118a01114e270c6fa4dc9874a0a1a373c6d9130602ac054808b0112337c37387651b9137e606a834299bf080c2eb80a9014a1bfc38186bd050e2b6c1d285fb0bea18045598abf15862aac06c8cde8dcf26e41018ad30d361b0424686e69bef28044114df58f861b926f9c3cf088d37c6559839d157537be5358a2b013603fc0818bee8dcf1b642eb80ab01520294045808914de1cf4409828109d60a1c3d98233095e0dcc37389c3114e28044148adb0bea37b61298023099137ae1c68325079e0d026c9c5771b2537a639586f29bcf22bc0304de5882a21c26f1c3e5071a37866e8885697732ee45024ddf8aee377606c859c9bb70e4c4134dd985ae0a4a5ebc88d17ad375e5dc89849ba7374c5054dd5902a2b5a6e9cc750b39374650c8dcf913e373650288269b23214c6c88a149b970f9442b4dc98fc220426e3c0d9068537163608bb91375370e43888730a9a199c6e0c0850f9e230c4d189e29b7f0a34148860f0c1a057c0b184f709e62f526dec41b10e9244639189110de525ae507896a9b77121c29284ac98f3102c63c4db98a5e14ac3674db7849a1be26dac7d5049a1bd26c1c4c71b0536ce01184c50de61be43ea824e9b6314c42564daf8faa204a6d6c06500ce02ac3d888149b57210c6d4c65d16e9369e2e784d10ba919260dc81c508dd191e32486469b4b101c1a94da389821bca601c5f30ba124463ea8c02914324444508da1941220926cfc7b310dd357e4978d5f1049367618d846a9b370e344134d13805a00ac6894d9997f2208a6cbc5db19c936562578d938cc217026c8c89d1b1f280c4114d8d870220926c5c21b1b13091c1414d8783f60d426c2cd071045360e3e986f29b031d943674d7f80a205626bec2330df935ee32d86909af310946794d7794b21dac5284d5d98da280a6a3c7b319f3107c4384ceb84661bd2630c3a7106d2626530898918c204ac518860106e620e265cc8a7194b26342e04c6194c226241b98cb9194a29044408a5d06be1c9c6304ca594c226241b98cb906fa28d439d8ca514b932e60958a311963180441d498994c232c40958a31197228e467c8a491312180441c4989805a00ac1d683af148228d41918345124e24b444e88a3121a262467588350bae17fc6a34cf9825628c42fc8839025628c42fc8cb9147200b401583ad075e290451a8323068a249c44e890d106a33ae01680290dfe33e2658ca6119d632c40958a311ac629044408a5d0c0219846ae4d759432214a6aec83b0e4e35726b9c41b19e532c665c8a39025628c41d683af105e290451a841f196221c4119823d0f661bd452a4ceb94c229246b9812b19d628c26b9c12b146217e407e83ad1482173c6b8c6591a0535be50389909adb089c1414d6b8c0220fa6b4cbe10b8133fe510898c997304ac51883a70c02328441d8a350e4e33fc65c4d63883e33ca694c3a71071340e20f887299f333e41324ceb8bf220ec6818cb8994b1bfc39a87291a52294452a83670d321ee46528c4899731bfc3998727197233aa64bcc9714a934a63948c609973295465c8a508257041c0954c979892294261bc2270e621b42095cc97186e29841c9812b190300b401583231901348e113873119df1e2436845418a7e150264bca39192e33ba648c39d192133be014802b186e29841c3812b149203f46948a411a4604e40e688271406282444e88a1130624446778d6310e533be0168029082a0d9c2128a3d07ea11bc23682f5073a33ba6afc8a51419325e61b8a61149204ac07e8d5f192e29941c38827005600a45018a0b113a228c4c188e10272358c4398425108a28f2669c02f0056334a687c3f506a1325e51c8a41005200ac61b8a61070e04ac4138a0b1146238409c81cd141222844888a03113a260c42780fd005a220c6b1887310de10541b384250f6628f41fa8d65146a325c1328d0f14aa359e37f86f29acb0e7418d84689a1f325c6874d63805e00ac32c86830b4629146b0c5ef0b9d357e61b8a61025634a61c3802b0052209c50588a311c2076409c489b810a226c4624d2790ee11243f68694986f041c61b4d1587b60f0a680c6611a7532a62bf865b0c1d30de5248c370bea32a265bc983142e269a654c37310761cfc1c18a34986f29242fa8d01149204ac07e802d005634545208d2514720c8c61b8367068a249c44e890d1a4d30de6928a39064600bc0158029196e30dc5228927125a)) (q (ReplayFast.packedGroup 6 0x390e0e886949b33366436148af80c213e44b588ae9c832fe43614bb5903a2ed44144e3f8bf62b6a71ec7b71c77106c4384e3995ae38de3db886e9c6b0e1c4134e33908a210c55b8ac71c57106c64f4e2598fe0d226ecc0a9014a1bfc3888287155d255622388a5914a25526d6c23d0dc9257e56b889d8f6e1b9a419c7b30dcf1984437425f95a6097c44e88dd138a1b9c56d8e2b10661a6c1018dd9155e083c559895f0c022aaa4afcabb155e257c06585f515860e540838e3692bf080c1aa48339c562aec3738adb04be227449983731c662acc1d38aab10662adc20b832b06d6041c71248338dce2b6c12f889d126638ac55d8e3315660e9c55583a5155e20cc4188373131e23741018e351586041c71b80cb06ae36b4246895e9c6f175c6eac1d9026536b65698dd50d361ab405483cd08022b7c6d68ad70e1e1b045db8e149c6b1b9c2fa8ada9c6720cc1b98203015202941078aaf050208cc1918e2d883e0da2715c6e715b638ac1d583a1155e083c5594e2b95a6080c34d825f113a27143738adb1bb22abc1078ab31a1e385c715888115ad38ae3db886f0cc2389270bc0a9014e0224043843708e1384e0838aaa9c070cac1b54dd98152029413e828704661bfc39d872915ae2f645674bb7976e26ea373c5d704be227450186e6913f1c0c411488d882a109423783fb156d216637f88228dcf080c373834d155d1b9e05480a510461bfc1438373104d0d36388882284bf2b4c34d89b9142a1b9c557820f1566384c56d871110b2223412f83cd069a227c55d840715be1dac3608e2d10b5228e30e85b0913f2b4c4fa8a150dce2abc7098adb111a097c4518aab041e2acc1e685d70e220dcc4148a05113e254470a8adf080238aa451c3cd0bae1c441b98829140a227c4a88a01114e24c41078ab30d36385c1cf8abb079a0dcc1018e030802206c55b841706d2095c222425f90b2097c2fe8aaa84bf1b9c557820f1566080c1ab8e1315b6175c12f86e7155e1c4444683731052282c45188e11402229c4c689310196041c6ec4e2f8b022f5a70ec4f70c2937661b985d7026a09641b6881b1bb122363738aaf041e2acc101888d06a1386e0838e19882e0daa446c3cd04061b9c557820f1566216470c8aab1c262b6c3888a150bae2234203840115762adc1cb8e1a9c3303c41aa488d9c2e2b4a42cce1315b6097c3738aaf0e22083c5598207041a28544fa89b913062b4c55f8e190d362afc2bb85b50406175c301888d0b36167435f80cb06aa0d5c70183cd10b22b7a446c69b0aee175c5358a2b013618cc31a8adf00c222bc446888b1c0638741a884930802004455b83331039380e0a78e0306ad097e56185f7142a2b4c7178abf04be2b7c718c76b1c2318cc429425f93721b9c557820d040e384c7178abf15562b6c388898315a6175c0318a2f04be032c07b80ad1c3229ac515809b1c22124c008888b111a22bc03086350b3a15e47184e119c22187c718c843158d097e70986e7155e080c1078ac304be2acc1ab8407076d38be2f78ac29c5b187424685b09c572adc714c1d90836111a12fc6e7155e083c5598a1504062b4c12f8adf0ed617bc55f8351079a18cc42d425f84be17dc5554e278af615f45ea425f8dce2abc709825f15b5386e0ec882b140a227c20b8951088d097e388820f1566080c2eb8351079a101c55d8e1b04bd386634d876d092a1b0212fc39b03b220ac5028a0b113e228c4a888e10896097c09c4e118d361b042d1859b0eda3842709c6e7155e083c5598a1513ea260c1018e131c3138962fa8ac29c2315ec7084e238e4221ec41b4e21826e387e4988a2111b538762bb859f1c37032c1aa4e198bf617d455f8ac30aee38626eac0ab01521d943b38dd49c332b4c34d85d70b3e032c1ab83cd11fe2adc2008e1795be38563b588549c271b9c5578207041a27d44c18ad30d36175c5358a2b013617d456185fb0c022afc5558495092615dc708859d0c6a0184457888d11160044197881c92bf17ec55f85770bae02ac052883312be13aa708ca6b1456026c06780d717a9383e20f836a9c07100455b88ff86562072373c9f504062b4c34d80a9014a1b9c56788ff15b61ca414383a515660c8c2fa8ac3103a15dc2fd8abe91ff1b9c56789b904062b4c05480a511fe380c1408233050e2b4c35689b91c06381c56b83730bae02ac054806700ca209c50088a7126237c47078abb083e0da4438832b0f662adc40788450f61383e07e89b91c060ea455581071586130c706c5d50cb2382e4378e098f661bca6f8c37306de0db420f83231be1381e34d87670e1a1b02701c69b0dfe1c943608cdf8ece2b5a47fc6e715a612345678cdf11fd37b6508888e99bf02ac052872b098613aa47fcacf040602a405288ff04661cac14048ff840602a405288ff06e637b247fcac30406285435f85d70d7a208c50088a71262263466f81071556281444f895113a61a6c47f83691c060ea420f8aba9c0b075c5efcbdf0109380e05480a51bdb1cac14348ff84aa080c5358a2b06560c8c1b188ff156e2acc15882ab0746343c2228aba99bf2b0c2eb8cdf1bb319842e14cdf8152029c40d836d06e20dcc1c0837b082a2aec5598469079a101c42a8ade92bf12bc2e248ff83de0cac197821311fa22344458915002211dc3a988979bb21d62448c10706d9) (ReplayFast.packedGroup 6 0x210c75c88bf15b62b0c03180670be2195a762c41f1e693ae630e87e9117e2b6c56f8ec51586173c07e8eb91566211c4258ad3156e2f1421287b70f863cd456b8acf15763cf64408d329d731fa473588bf15b63b145618eb915563cf42e780fd15be3d047a18f45910234927a1cabb03b20dfc4258ab707aa0cac2238d0906d53d064388ad70f6e3c5279ac3231b960dd479b4ed1907220ec39c88869b871dd46a68ecb10a522fe56188bf1b8539f62f78bbe9b872b7c79a8ed11cfa3b146e18f33104d370e3f4861d1406280450b8a21142a24c44298f3b0eca1b6456b8a6b015602a404d842506562f141b487b305b6203c6e187190ed62b2a79fc4151db93b463f48ed11e7b109479dc84b156d3ce635087c31b593cd603180671d76195a768ced101fa3b1403180670b9e17bc32b4ed1959e2b7c73e8ad7015602a403180670c3a195c75d8f35104a280c5008a1714422854498885310e20dbc3b287b3047a3b444074f37943239ec1b54f2790fe22345678f2710e124ee4ab893a9e6b1c0c56585ef1e193cce2eb8bbe9cfb39f42f787e9108639aa798c22704f93cbe212836a9e4703642d14ef78fda1122746c77510a539f67628e7d177e2b3a73ece7d117e2b7c74687e91d8a18742e68ef71406285c50a8ee11e2b211c5694f0f875211a277bc7b9095e02a40528a2f14de20941b98385070e0dec5578aab1566044425d8025043609f414382330e6e1bac56589c50eea3a5650b8f0e9cfb3b142e748bf90861fa677b8acb0fd22b1c762861d1d2a2b6c78a8ad70e1a197473e86d9177e2b0c2ef857f0cba29ac04d886f10461f043df8a03140a280450b8a07144226744d4898d0d2221cc0d38085117e27fc4b385c10c1a11f425b4f158fd23b147918f15177e2b0a78acf230e463c54563865b1d2d3cb625784ee9e572fc44c94f2981560294537808b09de13c424e84c89e473ca478a8ac710fe3c8a794cacf1e2a2b1c32e886f1e4f02ac05487b30f8620443c58ad29e4b3c1c4a94e959e2a3c947934e75815602a4044808b1d2a39d440a4f27958e19747938abb10e6223605480a711193c9e7908ac69e4b3c54563887d1e472aec790c65d1a053c7e6b18aba9e3b1c9c41d4f1b9d762b0a78cc6690b913c5e05580a90eca1dac40787d115a53bde77b8f1580c6019c32a4f138e361bd2788c7331e093c3e50a88529e1b1bfc7824ef79dee3c3456b872f1d293a3605580a50dfe1c1c74684ee9e1b1fa4563806300ce1944782871d1a7a2b3a785c22715653b9605580a91dc93c2632e886e9e0f27bc4f64f05895202ac05284f09def3bdc420808901161f7a781c15b15553c064118eff9aba166a77ec71d0d9d3bee38e8d549df33b4c2e04ef780c6019c3cd86511deb1cbc6aa4ef38f3602ac054887b0e5a2052778c2271ddf1c7c3694eed8ece3b9a775c10706fe396420f8ee99cd20daa60cc0a9014e0e8460c4ee78d361b0a71fc36b17ea0da262ac8bf0109264662a882290b31c6436747e9958e018c03386510caa17f471f85a50c3a17bc32e8aab0bae2b0c2bf8859140e26a43f44859815602944c88a050b8212bc42c84ea8fd333cc32e886f05ba15fc535809b0d221a3c0e88541010a22f445d8a11141e25b44ba87e91406280450b8a21133a263430685c10a1e11f42b58e3709f51fa634881d915761a3c679841510de02a40538ddb1566101c1c3846f105621fc3f48ad69dcb1e6c4084ee3884a21ca4d6c9af13593b863b4885293a327443aa4edf998a217276ec0fd06d53ae605380a5074e17fc75c4edb83b2396476cced30d21384e1b983ad1c260daa76bcaab01e20e7c0ad4ed587b6215a769ccff13493b4639e8aae9d9f08f41b64ecd97621dd45dc4ecb981a284a09fc08714de04fc06181169d93215c1078ec7943e321c1a04ec58116021c761c6170cf5279e51089e69d8302ac05286ff0e2213c475fc4a915953af620a83cd08d13aee05380a506e60dec1c38ab3155617cc75cc0f102b53ade5dc88249d6b21245694eb387ca3ac63488eaf90ae3ab666189a69d571ed435086e29d530c8c1a04ea782ba183a750c0cb1d413a961db83549d4710fc3484e638bd6398a750c48d0b5d3a7e1078c0a9d3b17e45554e9b9b3e204274cc5f91a5137de2f28822914f229c2f28df69d2f367c74ac0ab0152204c432880e9d271ce46594e9190223a3e3b286c09d1b130c5674c27984e0212745c0ab014a3a2626187270bea13ba743c5e517553a162f38e8383b21a42740c0d9068939fe34c8dac9cfb34ec5674ca3847a20743728ca313e939ee5038934938f281c4e34e798e4e20d273bccf108dd39d63c587e098fb31f42ce4e738bd203646e988289ce3106c4394e6f8152029c0448087086e11ba736c5e90732209a735c06700c6195a734c995135e24e2733c98f142e27d2732c1591555398e1cc81d9104e1a4469acd35140939861e688569ad335a47224e5f8606099a72ec4af09d1396e67f8a009cb3041c2e14e579302041c453898d0b85393672683429ca70c0c3f84e4b95a6394c35686611c6e2b5c72580ab0152019c032887b10de1ec472ac7b3101d392e5698e530cc238dc56b80ab0152392a729cad30cc238dc39c8ad69ca315dc2cd4e4f995e0daa726ccff1249392e6cf88129c930e9441b4e478cc21a3a722c5770b39))) (q (q (ReplayFast.packedGroup 6 0xadc39b8e0d0b6a2a1c7d9831b061e0c5422f89111f5204627dac6e70f722d527d9c2b718b62c5c191873701fa38342da8a871f5a2d6c1bd88251406280450b8a21124e24c41b68233050a3e3c02884690372046a7d6c8811f572d6433088491f550ade15b830f062a117c5438e0d0b6a244408c831b1f263ea66588f9a9223007c06383cb10920a8215bcf931c1a16d47d48b55056e2a1c70685b51f2603f455f8b5b1f5a2d645cc86e70cc2208c3d98a031402285c5108a15131a3df42e381b9095e24427d8ca17142a215215bcb5301fa2a1c523888110fa2d645ae877519622ba408c811b003e031c0dc82b708d22c5c1e683f706460de442a822f143209fc5038233126a0db27d4ce0d0dce1f0c7cf4f938e7a3e465ac872b16aa3404706cb4f1f4a2d54261872b1c1a316c63586f90de62c5c5ad82330f660c8c1bd882514022884498836d01fa332c2ea4e0d969e3e945aa84c30e5638345a78fa919122d6c55f8a871f4a2d543958b5309863e4c18d830f16b23ed45748845070e2d744128a031412285c4f78a1513da38247c84f9388d611c47d88f929f533ea418d8b4f1f4a2d547d98f9a9f6b2a1c55f85f700a2044c27780990aa617327d4cb53169e3e945aa872b150e2afc7d88ae91f6a31ac5ad8387108a20945ae8a03142e28547d48b591f6e0f342308e151efa1f445ab4fb7898611a448881bd0ba93ed655f8a87169e3e945aa8fb115d21cac2618fb316b60e1c422882516ba280c50b8a151f522d647da8f7d08d21f441e68e1516ad3ed60dc89109f671cac6354fb18e56130c2fb8051050a13bc12585d10b9a044c2a980989f5f090435286e49f5b21147d44fab9c6e2d5a7d4c7e311053e9e57483870f7220945018a09142e27bc50a89ed1f223e327d2c84b10922d445ab8fa38cba3e863e1886e978f15ac5e380849f3f21245ab4f9d9e122d427cdc84511053e661e68f9784060d027cac49f0d9d3e3e1e6845f1f1d3e4e0dc83f903c53e463ba87f110aa0bd41e6846a9f1f0d04101827e9f1b21145ae4f8b846609f27c4c1b7031a078a7c3c1cd0d293e1668c81369f0712342b284e89f031cec41b49e78e6a20da4e1c9e713853dfe2bf8b509efb2afc523847108d221fc1e683f907ee2d7442a80730eca15cc4074f7b894e1b3a7bcc37306f62c5c1fa8468987702144b388a88f571d943fc479f8f3e30ea3d4c7a900e21eaa7bbca0f12c53dd636186c90d3a125a7b9c6990f721b92729c70f1ca53dc6195842507851eb6037806d0f5910d626086f8886710d404984329edf28644d4863910ae060c3484f6d885a3dae33888729ed30bac1504f6797ee0d027b2c64d0c9601ca7b1c61f1ec319747314f5f8bb239427aec703104a314c3744f5b966a0f545a34f59806e1b4a7abc37d1e4f0cac20b83689d2f1cec7244e6793ea20726cac21d0da134e60238d38994b00cc01b85ae986317c42d649838d321a6c5c148ff91fe399c72c4967941e22ea47ac4870a1123c62fd8b74914f207473385c0911f00cc01b85b08fd31dd456b87231e2d0a2e7258adb159622fc14587e90dfe1c3474b8ad68fd3392c56d87e9117e190c55f85770b6a2e6405580a50c3a37dc780888f140212343018a2109d226346ca488f917e1fa43218abf0aee16d47258b9915b618746fb8f0114062814500848d092a124c50b8a071442260c49389a9131a167433080cb023e2b3c53580ab014e029404d8a2b0b82170c3478691095e03f4057853d034a06042758151096e1cac1b9896512ce2abc50889ff1162232c44788f100c2037400881db04160f841938340851722fc3f48643157e15dc2da8e4b17322b6c5658a6b013628ac30e87030d320a2c44f8f011412280424989ef144227244c68c310dd22fd42e2428b8fd2190c7258adb15961c0c55f828b114e2632145c8bf095e1fa43218e4b0b6a187456d8b99194a180c5658703157e15dc05580a51e4e2aec44f8f011406123424a8a1709d6260c2ce8adb1596227c5028a07135228244f789c91406285c47a84b10966047c34c870314d6026c51586610b861a3c34880af03a6075c1458ad70f722fd4372428b8d3229ac04d8a2b0fc61cf42b58aaf12ea25dc5078a11111622ec45888cb0022021403080dd046e0824193828b03f13c9e3f486431c9622fc2da861d15b62e64652860315961c0c36c8abf0aee02ac05380a50cc2227c78085c31406123407e8a1709d6260c2ce80cb02a20ea479387409eab0c941a04f538b36261c3624ca595962afc38185770cc2227c7808a01091a288472e8ca49cd72fcc1b44e4b917e392c5678e6b0cc23d0669d8ad69ceb04847224e6b9cd621ec72587391ce939ae73585fb1e822b5c45f8e4b1cd616d47a8c7391e513d3e3b588529e9b0c0c3fc4f418c3a22fc7258acf15be39ac7a085b51e9a3c4456586990eea3d3c72e848d1b893d3e56f8e4b159e187445f8e6b1e8216d46e18f4d8dfe3ca272ec0ab014a39727a5c7010d81392e72588470fd1242e05580a90fa2242a788c5fb1e213d266a7859a930b281c4c24f479bae166a75cc7ef1d2a27a2725c7271c9622fc41a8eb911023c7a7a1c7b719f13d060338f409377281c4dd4e4b80ce392c7a0c0630bf6195a725c8bf1d723bcc7258aca9d2f198474b4eb9917e257e4af8ad291bf281c46f48bf8fd2) (ReplayFast.packedGroup 6 0x1c0c4068b570f122d4a38ac04b0dfe2afc5238f9f16b20c6c4408b5b0e2a0fe422d846107ee3de40398b5b0f662afc5238f7d0ae628644078a071f9214cc5028b57104e1f0c2eb8b9916aa130c27348b19f861f1c04288bd142222c47df87730ee2018238acf9f16b221fc5ae888116b60c6c3d9804b0dfe212c4248b5116ae197431187c30f921f1c5aa87150de611a425784c3039a2d3c5cc86910afe3be238ac255157a2914542837307520e745748b170bd6209c5018a17142a3eec04288bd1176284450788b1139e3efc3b587149fa31e4c7e7c4a70dad3f367d88a029f3f1edc7cf4fcb8afe2d3a7e4c78d0f1e01ca7e3c18910ad259e4b380849f8b0acc1a04fc38c723f061f688569f7f215442983ed07d618dc0304fbd85ba0b6c1b44fbb885a3ee633388729f6f03541f683429f6b06241a14fb390360db245bc061134622da7d6c6690afe17027d5c8170d813e9668388249f371da442a4f8d8c462d427b9c80d0a5e204a4f6c9ed13de26aa734c1bd08e137b6191810706f20db473485c69bd3330c4c74cc98bf220e262dc65d1c6d263607e836c856f18dc429404b80960eac5ad83a915d20dcc15b85e310522804510898d0cc239642bf8cc8856f2d3c15b8e0c93730d9c43849278d322d4a15bc04b07562d6c1d48ae9073a2c5c15b83230f66249c5aa8931898637a2493c7b3157a29143e187b916ae2d6418d873d101a1d943c4878b0bd62d4c4118b5d0d32280c50b89b9142a27d462d881c8df737b400842b780960dcc1d58b5b073a2c5c4128a0114422634498832307522ba415b89270bc6041c1b6836b0df61b9a5edc30500c22f6c49046fb8466041c3d9886d0b8e12bc37086fa924f0adc5a789271c1b3c24664c84b16a1249e3d98fa5124d316e42a88530d820fb41f5863708f2279e0308497116625764ff895c93931ecc3dc89279a7e2d52470c2cf059a0da215bc73d00960eac7cd404b924e2ba470688e1056e279c5ad85e3020e1cdc025831b19922d62025c8e118b62c5c4938ae906f238340838737056e11ac23883cd039a3e3402589e716b5012e2f188291a32012a493ca47056e01444708c5b162e0c8c39b8e0d0b6a2a1c55f89e716b62e641bd88291406285c49389c906360c3c18a8b591ee63eac0f081df00e60264253856d09d613047da4fab88da1a347d3c3cd1f33032c1a149c988d63e64143495b9422256a470cb53056e38344e48ae9020e238418d8b591f562d6c2f18fa716aa1cac6644fa79f4e2d6a7d5c2b71911238670689c915d2041c15b846b08e20f341fa81cd162e0c8c1bc8c8916b6178c4148a031402282c50b8a21135e249c49888e106820db402582031f15272670689c906363eaa7b9c2b71ad638342da80fd17321b9c66487b90e562d526b5c73f1ad527260288b53056e38342da846b079a0fd458b83231f5a2d6c5cc837b1046280c5048a1713de249c4e4834104060a1c13e872b0e7a08cc5aa8f7316b13eb639f8cb092c71ecc43689629f1f03140c780f89e5b19843d989638b8e12bc37b479983fa08ba346c05102a10ade15b8e0d0f320c6c4b18b530d1a3e6a462c5651e591a3639b831b16b2119c43e8c3b16ba2ba4462826b0d1a1d9436848c58e6e34044628b5499931b9c3dc8fad16a9258e70682b70f32258c7c78cc89f5b19845ad8823140228844c686e70b8e3ea63d98f93895e1bca7c8cd9f0de93e3e18d8b5908ce21f45ae8d010eea2d5461d8ae90d1a231664786e68d1b041c2f0831b16b20bd412a8abd148a2a14119826b1a1e2c5c191837906da24cc49b88c5142e27bc50a89ed10a61a343fc4c3b80a218040ac49638f320c6c7c8492f8c46214a3ccce0d0b6a2afc52387990e6e316c58b832318760f341fd83f908c20fdc5ae8073094e258c19187371076175c3008ae9020e0de47c684d9125e08cc137836d0dae24cc3b28fb0925f1984191827f04060d04497892712ae285c4cb89330b8e1b9c1b686e10f661bea7c6c323050e0a141018233068232bc1b64c3b8f32316c58b83230e6e38342da8abd148a2afc5238469039a30ec5ad8b9906f6208c5018a011416285c51089af124e24c4470804b050e0a14101822504660d041a2836d030e041c0848ae901be0784466807313fe1434459806107d63e3261dc3230e6e095455e8a45150a220441d8b590bae1804574810706f223141b68233050a136437387b30f721bee37d8b54918b041c33089311442269446d8695026e1b9c7b68567009e1f0461d47999c1a16d47c98799079a0fd41fd8461162e2d7419188c512c72d6c5cc8f791046280c5008a171442249c49883411f1e080c119828706da014449ac10715d123161918b53110232c45ac8ae90eea041c1bc88551432281c494893506820db4101823304fd1e665a98f931c1a16d455e8a8508d207347d48b5b1732208c5028a0b140e26bc4d488e100960a1c142820312c62d6443f8b5d0dce19846978f6d19e60b7434a8691010a18dc46287990ad5258e1198823141626bc4708a01144226344988a0913de27245018a171372073412a8abd148a2a147b98b5504963eb45748107070e04dc1b6804f1032206c45486c50b861714507866f08ea258c25b4fad950e2afc0ef80990cc2130471b8b570fae1bca7d4cfad1c19012e025805115d2041c1c38136856f)) (q (ReplayFast.packedGroup 6 0x2d3a811d0171dc5408647681daa03f239c5dd501d8d2234bc3188bdea037406c1cb838d15f5406e57f8391162940661c2837b15f529b61e78a6ca02f19743308b5ea02b0cac1b450138c462dd2808c5530aba13ba807c417201b0f54222500b8ad2159c5ef500989ba13844075007998a3852802c0f3080a0d4a801c1070b8d40061c3838515c13ffe0de81e29ffb0bac1778200849b093437e4ffb9dc62ce27fcc72f0d9d3fde39186f29feb012402285d09fe73b8c59a4df58d4237d27f8c62316e13fa67718fe89fdf1ed43a94fed93063fae3b586c09fd3340c5944fe78d361b026a6cd4d17161dac5be4f59806a3d627f2c0930cf919e601a803306a919de33c80950ced2a4e54f8a929fc71c3c3898b7e9ccf0df41bf8ae09a9b1da43ba8b7a98a317ac5774aa7820e2bb2551c5af033a16aa54fc5df0bd62baa54dc5df141d29de00f8a76952f3b54429877516392a4e5b485e115ed2a3e58c85df16492a2e1ed877514f62a1e6a888549507012402386fc8b7b16f41b64a2983fa28a253fc713104929ee1078c1294ef03ac539c35506a60b0c1164a6f8bf63c72536c3250712083c1a04a67882e0df42224a5b8bf6293e399883a945f07641ca844a94530aec1154a258656105c1be823d06d234242224a21841a302a4f6c69313da1fe250bc7011a9928463818c50804b297c0124a0f9496283a503ca47140d27fe52189fe93fb299c4fe49fb94c627ea4fcca5b13f127de51d89f693e728cc4f949ef94ae27ba4f0ca5313c1276651b89d8936b28fc4da49b3949e26ca04cca2f013126be51789ae934728b44d140438062010a01cca270071252e013894a8f3300d43cc40538062014a026c09d0099013e04e804e809b00ec026404f8076013a04cca290131007600e80988037006c04c401980320262012ca9f0049283e5458024940f2a1c01249ff950600924fecaa7004927ee551802493f32a6c01249f794f600924f9ca73004927be54b802493c32a4c01249d994ee00924daca7f004926ce5478024935f29bc01249a394da0092047c08f004902360468024809301240124047808e0092021c043004900e601c802492972894012409181220092022c045004901864a580608023252c00848d192962342042c9a3010925c64d18970916b278445a489993c2226244ac9e11129230e4ff88c2912727fc449490193fe240246bc9ff11ad23364ff88cc915b27fc45646ab94221aaa4ceca1113b125b6508896c922f284448b48cb9422232a463ca0f118d24565078914920b283c48248d3941e234a4bdca0712f5230650388c09337285c7334995942e267249fca17127d23ee51088fa92af28844cd48b992ae22e2060c9570181250e4ab894291c7255c471497f935e26520fcc9ef03f120764fe881c92fb27ec40e497b93ee207247dc9f3103923e64fc881c8d5726cc35548f7936a1aaa2c4c97f0b11231e4bd8588918725f42c441f991f207e2460c8f703f122e647d81f88183231c06040859186021245ac8c10109018645c8060916722cc0304899916a0182008c8990021225644a80109127224c0084dc38e02370a6d9c01d1b652fd601e8bf497df00fc5f74e73872639ca5d1c81f1745222e016888a9ebb1a647ae4e6f880e39ba7a8c5fb1ea134363508d0c9ad70ebc6b54fe18e3a10d27efc73519a930ee1d78c3a9d3f1c1474f4c8186f632026cdc5df1b35043601e810c86130284184430781420c1a185c0a10615076e04f81da81bf00ac06f430581420c12109c02d0425085e0168216842b00b410a4245807e091225ac041096912de02084b6893300bc24c4497805e125a026c029009915ae051856a809f00a402740dd805603727eec73318d51e6615d87989fb70e846874c1990fa3062485c719121536c601b8db0899301242644575815615d207ac03301e903de01980f681f300cc07c431f81520c7a18ec0a90639014e021805283cf029c0f341e3814e078a2afc0490abd045e02281168237011408d4119808a0462127c047049d0476022811c81f700cc07d432181520c82118c0350461079605381e484a3011c1284253808e094a256c037095908be01a822e845b00d4116422b806a08aa7c4c0a71f113e3e0198f8e91eb149447a4dbb806e36ea7ecc7351075222e34c86a30d4a004410a888b141e23f27ebc5e31cb13f560ec838b088d3f4e3db88709847198443b49f5942e27d46114fbf83c211ca64cc5610aa6204a282c80d0aaa2052025c04b0a0a2a1c55f842f0862026420a84c10e5632627cfccf3169d14160258b55150e2afc2178431013210547cf857110e233cc43987b30f862d3c32c865d16ae12fc5a885050ac53e7e5aa804b16b21ee46f24f9786f22f9a4ebc9ef13ad3df67e688269ef3130c2ea4ef984de13aa6e6ca070bae3732706c42b10e12856028815a940b19a443749d38f261b5a494c341117b281c494404b8096383245dc2250da11c5650b89d28097012c18d8f9f16b1012e02587150f661bfc45d83f9157e291c1fb80731ee62d643f283f5162e0fec5ae8323079a22f45ad837b0e1a2d4c25387b710aa2d5c50c8793140e1b5c4948f96917b0eac64448bb8e2a11ac1ce8b1707522ba41d58b5b0f66012c37f88bb10961bd43798b51046612bc2618b4f0bc619a46f648bb8f661bfc5aa8ba50f86) (ReplayFast.packedGroup 6 0x20da873c57b0d4e25ea872c0d91faa34c66988342a1c715dc2e150e1864a0f6484ac0db06853d661df909510863d6286fc1bd08dd436e00e8019008d3d667718b5d16222e54330865907223d645008bcd064a2f1443690daa1bb0d0c0bd83c2a1b72dac5888b9507222d741b4823d219904b60968266a1b31d5428a875aa0f31b4c36781fb20f1435e4738917052a0f1c86ac0b102cd434e3c490cea1a312a42d850cf8e321b427acc825104e1bfc388870b0bae177c2f58b8117122dac7ac8af8a19b39f45c450cb94062834690893f114a42fa864c7770ad21fba84fc20f0d323a7c3e6909ea0a31a6c3e49050a17f0c9420d83cf217d38e671c8ad29abf083c3888d5f1ea9431e10786c8a18b22f46838343104e032c2eb85aca12b0efc4218b5d16223b8c32c86670cca19845b585f12116302407e909517021cb438d8b93215e2e2284ac6ff06ee299456e8aa5064a083c84a8b4d20722be42128bc506d624cc6908ea1068a1a7434f8699019a1bec5c48bbb0e421f045c95095864a4252861cb930f722e22860cd7916d533ee16b8cfaa17f0d0c1e184451faa111c058817905ee037c4668c54a0b302c482c43bf877e42f66318b1aa1771c7436950ad8d461a945de50978fa21bca83bc7b7178940b63e48870877f0c941df90232122425c1c88ee30cba199c3328b51149a2a345628b77205a17945b68827140628245058c6d1a421c5466d89ad215a2eec62a896711da247c83b899b216e42e46ee859b0b3a11ec06d80d317ba224c28b81f10d2e37ac0ed50b98c6a18c45ee50b7872241b6192906ca0ef22b45a885e5158a2a345268391064a205c2bd857d112608146f583451eaa036c06c859107ae076c5ee86970aca143c2b4804d16e60c243978261108241dc0f98b710f661d6a816c3910bca209c5018d211a3e207c192820f0e2240b485ac3450b27205c2c986c4a167209437f87110e161c4c5a98b5516b2130c69f879b0faa1be436890a583f6093a84bcee30cba2d445ba9097214942c62fc88350e361cb45b78b73215f1ee45e250ad884e21c43e49098a15708141058e26a12f197432c832521562bb42fc88390b9e0dcc1d69096a157083c1c780d9068a24ac5f885f51cf23a4c2e68b6f16e612bc50b4c6798ce0d12854cc710b45429e1c78c7381b231cc6ee50a596da428e2fa9068a14315ec2be8bd69dcb1c6469f4ddd8bce3772463c65901fa30221dfcee52046231c58e8b2716360efc840c8411641412e7388b14877f197457d904b164a1c441df8e1da03220921dfc7110d362ac453c8a390b16280c68f887310de10a421387c718aa25741df800f040e1b0c362876d092d0efe4ca908110360ccc1df8e1d11254206840899b2137161c449504b8cba412c84548c7918e426a84fc6c51776147c5ee509d8f0a01844ee509b9dc619745bb909990822dc284bc0fd1682425620d8e4f14d9424e7388afe918f231c848cc631609423e2148872918f3b944639022a10b2ddc631c65d1dc5231e19288c7210a196432e8b6d16ea1a6c10785f12116173441c86ff095e0dcc75089c518c6423673e8b6ea11717c441a5085918e38dc43787c30bde421473c8e93170942165c89085170d421e5668a9517bd231e192858b0b6a0e44843865d16da2934562869b041e1c444128a031a3e34844cd86c30d8a0d041a280b50eda1dbc23c83d9118e379a843d0870dfe1c44385907516f1421e2f78391064a2094501886f1c6e1f0c843869b2113083c750508796fa2de4842c72320e93a8668f8d210d8a3a841a24ee59dca1964811865d16ee21045b88e7d16de420e3e18bc4a1031a9c83fc585133541ce0ed8696a0e308ec11b8bbc9dcb408c7729057171221bc3dc87c317262e3c837c7891de9415e38e907e9eb312a461c84c30b5e04f42764ee5a0e641c436c887310de415c20d87b30f861e6c772880b101a420418c8f5920dd41c683986d920e142064208b46a0e739c4839507f90de41f63d98d3ea0eb39f461c8d3f0ac2071c33d5073a0e621bc3d98d3f20e941ee36986cf20f30b1411550778f36202a83ac86f0f66295c5678b4520ae1e6c405880d063241be7b28db920dd41ce38e90718e5e415a837cc7910d541b61eb906b84160d02517c303145d41a63998834a0af21bc82b8e370f862e12833c391104d32e665c8a0091a3126406e88d112c141962129014a0c7187c2ce50619cf6405282fc72d0da141762128be4a0b70eb441f505982ce037c46688e8a0af415c3dc88411715415e4208b82a0ab1c6c37950538bbe209a828c6c317761db45ee504f8852109c5ef504d8e4220da825c86f1c6e1f0c5918721163d41266b98b14a07317fc81c5047919a22ca822c5211bcd410e05b8614984f309c25b50418146027c34a4ac7958e007400c801b136540b65268a8d158a2c145ba820f0722209c8168a02944b0c0c512503f893200444b05035890214f42ce859b01a6145c81a503d864a266a81dd01710e540e61d68838a03f407c0b25037834a02dc0bc8164a06b12644ac8f7717ae1a9425b503391ae3152817c69f0d3a1a640208e4501a640ba818c1db113223ca2a1c0410a8640be25b801112d11fb63f6856aa05b0c946368d2113360d147aa869d0d3e036c06983d717ae379c815c631205312542cd50278d32266a812cb510cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x276e332866707b63b5442a863718862f7445b8bbb13b621c419283db0f920b5c3e083c10f06250445e8a7a98870c946215047a08e037a897cabd148a291c55f860516b60e448ab8827104a17ac5cc86ff0e161c4c5748b55225e2d628abc32507b6280c6618d21127e3b547e183c310e618dc3339156a2e328744d68690a2df02bc2c185c2a2cf2f748b38bbaa2db1cbc369516b8f862e1a8b4c0cb0b59459e3328a6d0a8218dc8188694a2cb1d3414a412b805600a40958134a2c712a436b5161895216ba8afc5410d25456e19283db15b22af46af8ac922b6209c5018d210686032c868515d925a345c09a515b8bae2e828acc583016e170a8abc32520da0d0c44c80b111d6059a85bc00b001e162263fcc7f216d45560d38690907b0efc212883ca2a70c9450c8a13117a25ec49e83c3078207dc3a8829500b6082c0b380d3068d454619283db116a259c47591511daa215431d863d1bce310e83682a9188624928a8c3251432284c45e893d229a0f0a897d11d1b0634fc08981111b661f5400d8044907b181419283db0c663b5450c8a13117a24f41e183c110e221cc67982d70cb2199c33290ff225e175c8a88aad14ea2c0c45a88eb0b9a45342618373161220f43dc87391619454650c860507b60ddc16b88bd064a3d548368343229a08142c688eb12f6246c8a7c751052944be3198ed5142621cc332866710e20f6c192893d07820b5c1e18a1d135a286445e898519861814669914b225e2ab453a88b5177623ac0b380db068e16740f69134a25f0ddc897514581b60d1a897c985229621cc333887105ae33cc45e83251eaa43848368343040a03648979127228943fe33286670c663b5450c8d0721fe2c3c80c90fca1ff18cc76a8a19117a18141ed90ff0bca2a8456c8bbb11ce0ddc8a6c32521c20d0c0698166a1ff18cc76a8a19117a261419283db19a643fc1c88aa115b22eec473914b02ce036c1a3859d040a44d28a5c57d01a6167287fc6331daa28644c28cd3143a26b468388bd064a0f6c87e8f5521c241b41a18aa115b2081406990fe8cdf19bc2e14c418cde31028a4c54b0b81451e3378d2ca28b2a2456090fea25f2aa453890ff891e29b633290fe891f259c2478bba877f0efc536912ea2871a6c590514196461ee458f513f96421edc591513d8f662f12068c5e512ce2eec85c913518fa166c24a84931bce034437d513b8e4634fa701c5f70b9e03f47015139815e0daa897c843164d448e2f28967177642e4891913518f9448e06b80cf091f379c24786faa203130c37e50a78d3e1a7437d4f598cc2438a536c3bf1eb2448c5888a6d15f244045ca80d9071e299456e8aa5064a44bc1a18925125a24f463a90a7040a082c77186670cca44dc5dd842707820b5c4385137a172377489ac57b0afa1bea853c0d9064a0e3c3029101172a44bc1a1892d1a2e249449e85e715ba2a9421283c3078233cc4398871035e0b5c5b586590cca2eec47390a7026603f42fa85cea14f06bc0ea868302ce15f4853512fa25e1094896820f170244c46595133891a1b4a898c72d0e362e4c62f8b88a25f0e3c06c8325068a24b463a8925179a0f5c1ec85e714ca2b74552842510e621c4333866506d60da47de80ff046a44ae4b38bbb18aa224c6f390b9091d440606c838f0bce2b7455283250c0a376c5018d21068a109447b50c183fe0a7a536cb1106ee2c44192860522022e548608b4d08360f3c8948a6d170244ac896ccf316d544ae2fc88350e5a1c6c5c98a25171144a66908cf316d6449e2fc8c94a1831814588910121822e5264ac933192a0daa892c0fd193922565e6893d06d221cc4388fbb046a199444a50c199924302887c90d04c5440656e8aa50bca209c5018d2122022d3420d8deb91ee37aa880ca6515ba10e4552811f220240762f288271406348483690e1141626b410288f7221e10a4213886d2039448e42183bea2430f3c87250698c0241a288fc8fb136e1b0a88ec5f709861742880c425223540762f2910103b6407288dc3250bca209c5018d21068a0364069906d21c230f450589ad1412336c49f887110e6199c332911b2156259c5dd88a911da247c6f388e72172076c0b38697079215a40f9804d0612098288dc2d105ae0b6c13083c902ce23a4456804ca23302740508268a22f0b4416d8262a21b0b5c5ef50ab8bca209c5018c6d221923de2f2882710e61994333887114063484870893f18da08140168325222e24fc636820b040a083c01683250c6242e485588b71776266c3e487cd05ae23dc23d83c1067e167a88bd10b112a15ec2cd911588f6266a44ac895112623ac62a816705ae0f22889c5a3214212546f3511192ce2eec6f390b9092a168a887c5e5104e280c69090e118da21bc43886670cca109c886c96718aa2eec6f390b9091e224c885c57d01a631f2247c57b091e166a883c32515422b648838925179a24f41b59109a06602dc1e15107864a43841a180d315422b648199107126540ce1b58fbd20660432883c93f078633ec1e051058e5e2032881c5f70b9d440647688ef12ce42e487fc5410d1d43f62f28826a1f717d473c50f98f722d1287bc167182a0a5287acb471c6e2d22879cb7d0f6e2dea878cb470f6e2d22877c69b16c943b65258a3319930eb466450eb8c0239e217cc7f10fde0be480550e98e5a) (ReplayFast.packedGroup 6 0x441c1e783d7169642e443f8bbb0f822e42799c67f064a466a355c12d1dc60c9433386650cc21aac5568a3514ea2c3c58085e52032209c2128bc52216280c5008c6d1a422f3481990151f7a03646ee8bbb068a07ac89a46ab8cca199c30283250d560e3c7998b5d157a2a145ad85eb1bb620f42128bc5140628048658d21127e2f3459e8df906d640547de887f01fe08d45dd8b5911ce245c3db8167052a0f22799c38f0c0a179c06c919300fa2e542128bc522422d2c43f9197172101f633286672302109c03e46ab8cc2199433383251e662d7455e8a8516b62d3c1c88425178a42cc5018a01219634845e68b3d20660dac80a8fbd10fe002c00680af017608f45dd8b59068a266c3db820f0d553cce79980a3013e2b642f2901c9e67198433286670cb21814192919d172a29845508b69084a0ddc5e29107079e0f641eb8b4b10fe2e443dc87c1170e259c80588ed03b63ccc34b89a9130a39ec8a59032a33b0c942f2919ba0ce28045e6842518fe37ae01e803f06e131fe1c885e520ce280c6908c3f1bd631fa8ccc205068937e619283d91bf144861929120a32f18141c785e701b2464c03e87b711ef211c5c6407d81b2179c1c786650cce0c946ed9181140601f469088f70689464e051809f013a1a5c09c88df1351460606c85e7071e0c946ed883d1406282c6368d211a2e30fc1a28205224600f401d8134a23708cc85eca0917e21baa80ec6971a6a419a63fc391203a446a5e8c391104e2fdc870483d872231fa096c83d025a42f24f1c3dd10aa0aa41e043bf8852109c5dd412d907a0efc0968b1717a2278c771861d0cb219848c08b1893c704b458b89e3143239ec8c98ee2a32b1e0451051938cb2198458c85f1181220e407e83731e5f0cac7975191883645da4f1c9e31dc52f4641e8bd1077d463e43984270852215c429868f14da0f7428d8bde878b0f041e2833302cd46362fe8ba097a32c940968b171dc62bec32c86611632406419584251cfa2c7c54bc70b047a2f44412412da17a2bec0968383025a2bec54b837d162a10945718b2519e6332458c4a97a03204b657d812d164a109454b8cc319e62c6419585f5192945de1ea907383b2111a54bc425152e21ca772cab30032007400d89f6952f2bec0968b250c66278e42b83df07ba214c21288710cc22c643328667156229e451c91770f661f343e08b1f16461c8469f412d8c662ac453c8a3921fa17945018a0b198626b442b885319ba29b41ee83df231a33cc438887316321ecc3339073152e04b43e687c1163e3b94591412da1fa282c4d68a0919b6280c63685e50c662eec4b3808522462f7448f89e30016003c3bd87710a36147c18487cf0d2e168c385907102592a5e3d98ab114f228e458e8a970efe2c8c5ee8bbb0f9a44ec58f5073a1fa28045018a0b135a18cc66188530bca29b442b83dd07be33748c688730cce21c45e68ab114f228e483982db202941ce536896722ce23b428d9072a31b2ac453c8a390852109c8bbcbbb17ba1dc4848c8471641276e0908690907b20f4848837713b53e363198f8c93b720f44ed9090a2a3280c49f83c30c1221ca858c4a90da5276e41e83bf22a2109486e8c9f149a2a34562915723162dd48588c87143e276c43950b1993e2b145468a4d21ba29ec5b690b122ee2bb2858cc9f19e642c45af518b904e20942ef86ff0e162d7c83a8b6ea043410453686910303259c0c090208a1f3edc066850f2313175c8b0450f8cba29b43478bbb17ba1bec28785850c19461e0cc815aa2a30c941ed8425193e29345468ac516a218cc76a8a13127a0f04438887319fa0b5c3339150a30718cc76a8a191a0e43f46d4cda910e529a65aa87b916b1004627d897300c229a400844838a8e120c5de41ab835602dc0b34cbf8d321c1436248c3917a250241ec83d0c0a0efc21288c31602460c65f8872a30b006c4ec4cbf86e619845819019197e2c3a8c1c87321ba29d4556832507b6199c33291831432284c45e893d06860f0c1e08871016233ea8c1c66116061994333865921ba29d451a8aad07b63b5442a861d0c6e19fc8868827161e46062f8908b0b5645fe26785cca21b0c945018d21127e3d541e0887105664432461c377118545f605880de9f3f006c4fd48c39f3e181419283db21ba456c7278a19142622f449e8c3d1eaa41b41a18a7b07860f04679887110e6081405882d70cce059c47488eb119a246c06f82950f861d444bd88c3001245d45608ac9159a1c6c8454e4f90e6310e76a861d103e0c941ed86611c9e310c56085f1186232540658be29c9f26247278c3c9887199c1ed885518863b5431b90dd064a276c44c8005007a23ac1b58167126624fc1e150dd864a0f6c86e515b8c0a0c941ed915b1432284c45e8d07127a30f47aa906d06860f0c1e08cf310e221cc10280b105ae199c0b388e911d6233448d80df052a1d444bd88c3001245d456c91798bd6376a8adc6051daa18748ad88731daa45e433f8c8114c145ee2b58694a2f33b5433f915713b6209c5504f9fa25e449c1c4838f167a2ba46648f9ea24f0c941ed912721bb3f0c50c8a13117a24f486e512790e62a1455e8a450c0a0c9433089db22ea2d3c661912715d145de8ba88729f6f3f0c6a88fb6a2eb1994333832507b6276c50c8a13117a24f41a183c3078221c48b9c0cd19f5)) (q (ReplayFast.packedGroup 6 0x42c28a9c8ad116545360ec80dea28b1a3c0d48696a25315e42cd5127895244862f785aaa1bb02bc08650938be616b27dbc2cf04cd393e32185ac9bd7190c5d041f783ee45924e4c8bd068525363008a4e92371dec3f7407d80fa0c9409689c907b6246c5568a75129a2c043198ed51432284c45e893d084a327c1e183c110e633cc67e8871035e0b5c5818bbb11ce45346f58b0d11020dd457f4deb8f661ee476e8b08929b246c4e483db00fa0c9409684251bd62c344408aff10e633cc32c8b03181203f41ba836b1e6a2f34341894d088d37ae64f8b0510e21edc4238b0a9237272403e891b084a327c1ed83251c9e21cc33386650cc23edc3198ed51432330c73d88711bd6424c5548ac10bf20ddc64a5093864a284c49e83c105ae0f0c50c88bd2126021445a8bbb123a23ac8a9857d226a059c10291449f6f327c5a88377224d393e1ed832510e6393c31990dd1aa3354476a4e4f871e393c1928fb7193e29145429174a1bb0e3c6e350599aa20d0a727cabd0c6603642f39192923727241ed807d064a162c48d8ee30cba199c212912106ee43747278a19142622f449e834320b20f0a890c65d071e393c192838f1f6e19741ed8a19143e22f4452909322ee2ae45409174999b16042e04c43968a3e845a3491b80fa27240968ee30cc2199c32e83db064a246c21283771886437450c8a13117a39ec49e834306d60f0c058810d199a06aa85fccc31929424e015802d068d246e333865d11020f6c192838f1f6e424c2128c431432284c45e893d0686304c83683c307820334102816711d6246c43887c10f6e0a52849c325071e3edc32e8a9d14ba2b542129174a017028c8054cf7902e1b125e8c38b224127264e48b1119ee19745e84cf7939204b403e8b1110fa424a4e4c07d064a04b467b89c9154a2b745ae90bf169a106c1e7838922422be4738865d0cca19845b591290bf243845e28c95127e0f5a898c5f9107544be1d690f6a1ff15dc2e050d78e661b4a85fcee30cc22dac4408b93084a21c43d987b917123b763938d3e93930c9443e887b139242fc87f841b079e0e24181844512a2253c45e893f06863d5483683c310e621c467e817b040a06bc32e87c10f6e2a3456290d7177527264e48edca21b259425a50f78c023c72842d13513353b7630283251dba3b8c32c86670cc2421420d83cf07120c0c43884450f821edc4a8894f117a24fc83683431eaa0f0c1e080b102f6081487b5085978a1ee48424edd8c0a0c945ac8a9d15aa2d2457a841b079e0e244398cf310e233f45b385f9192a348449f90e107ad27261c78edd071e10944398cf310e219643dc908522422d3c5aa87271391421659f8b45177f17d45df4edd96b22d2420d912099ef33dc842812d00fa21ec43e8325217e443420d83cf07120c0c43984450cb2405c4a88c091cf63b72886c12d00fa21f487fc3b91682433632e8fe8a17f2dcc7158b48a0c30ec453750218aa215d267bc07d025a10944218cf699f712bc2454cf794ca2b74552858b064a21cc679887119fa19643338b6b0be2302407e8cfb15f20ddc1b58c9522522f3449f906d129a42fc5a68881075a2e4c67b883b0f821edc8988bbb1702245c1078ea1068a1a7c853829501620f2267dccf316d621cc32c866719fa21c456e8aa50c0a0c941c79021172622045a683cf233633ec4a8894f117a24fc6fc834322e60f02810c7b92199143e2fd8ba080fb04b403e884f110a418458783770a1d29ee3c486ce8a1f0f6c192850f084a2d6c8c186331daa284c49e83c3078221c487f88728a1f2b645508a61161e10e41ed832522b62dd4809865d193e3b5421484271432284c50e88bd12ae26b4609834320da29ec10280cb16fe143c8c490208a1f032c28750ff85ae43fa830d01900fa44bc8c58b0114ea28d4556842519e621c44398cfd16061964333910d104e209433f8e7d1daa2c2450c86dd20c1443686e83db1406330c76a88550c6e4432897c07d2316455c2128c9f225e2d428c5c63321fa331476a515780fa3b8c32e915b084a462c5268ac522ad456e21290dd0b1610948ad51a1922a0a528cfc7190f361b420afc62502bd46765c6869b16fd466e20d9197879e3f520afc15f0c1d460624084b6a20f13ec30a407d80fa3b8a479c1db116a23ca865c6950a321a4282ec18f018a03d21dfc3bf104d01f603e8dab172933ee19283cf1faa0f0c41ec93f129d01f6330865900fa20f45888b6b072239f45c4842518ff1c2c11e8825179e405241ec65d107a2f464218b04907b19641c8883d104a1c2c421908d202d20f632c832514022f3442190171cfa41745b743d9864a0f62355c71d1a7d0f5e192834307860f0406981af19f501f609683d700fa3b8a1dfca0b135a410203ec65d0cce19945268a8d158a2c145bb8b5116ea179403e883d20ce2f4463f8a0b084e106c1df89ad116a2d0485c88f310fe076c5b9900b0d2d0f5e09686ab07ae3b8a1ecc3d91f690f5e1eb884316213cce1e483c3054e0b5c68cd0b917750f5e1eb8d191e6542ce2908bdc9a330e3c33f868301b242cc04e8ad90272346483350b38c0a01f480ec84317290f5e1eb8f3390862d721ebc67f0cc2181419283d715b22aa4560839120ce10945008bcd06d6405407e823d223a2b321ebc6610cca199c7998b9514c22a842128377178a) (ReplayFast.packedGroup 6 0x4b4e1d0835499471ed43508ca2a5a31cdc3694fb988523ee2900c3932401355e3df8d56a59f176c72252cd8a2e146472852cb8316061c72252c98f7e333a963c2fb1f7a1fc2962c24b061e0bca5dccbb9104d4b0e20f8a42a58308441f08340a57f2f7495ecbbb257710ac7de8870a54f28b4513802710da0b747b792a70d214ae600b801500261874319888f140d4ade32185b0a56b07644f952b38cb23fa2359ccc30d66214a958c817145a289c013863b0c7a163c36086c50f02081c71352af8fa244ea359cc6d13361acc2cd52ad868a1afc2d152ab8ad64aa60ea8696a54f069c5ef52a3806200d495152a58e22083c720ce4110494a8e18d8286a5431964771529fa02a4a761198c16a5371be43ea824ea5331a7434f8bd686430a0c14382e106414a4e394929300492a1e5438342a52f0c0c53352958e4e295a949ca53138627ba726c5770bba03647268e58a52319a4681528f874e28ca810c15b02ae06e40f2406b806e00c403584ed204213c2946c5d903b2377c945ccb70d214a264c78e58a50f08f44ec52858e4e1bd2941c9c300494a0624a849317a949fe3198856a4fb23ec5094be18bb215dc72c8be11bb949ee6b18a42a4f3187c0e68690a4ef005c00a8013020e0dac49c897f1cb215fc93ac843136549ce0de81e4a4e319847f4526f8736209a936c78107ce2172773c2111dcd49ae3ca879300e549a611e86a306da04244495267874e49960788352a4c70f341ab4f2b8b8a3cac3745261896212cc5de525f881a103c039525d8af2496e30f8ddca4b3286442a5257890a132292ac5e10cbe400a929c99b126549462ee8dde97c72f8c4994ca78e021a6474f823d194d493e3f78c4d1049493616981f30525492e11386d0a4930f941c4820f248d3cde20f83231e6e2f028ebcd1f13d13bb634d91d71dd9491e4dd88bd248b1b0c921c819068149062888496a47f475c360523d8d3e0c9c4bd4bd384122f4a91dc3eb24731e0442a4dc38d3e0c9c4cd49c38eea1a6438087b910de270c3718dc3138e27ac34087ee93871ee4438886f0e021a643ba80410a92270c4f589e91376271c6618c0b0d8231246a2885308ea48ec4b284b50b7248e291dc51d03d6256c37d84970afa48e61b0897aa46f010491b49c38f7221bc2a4804110e2270c0da87010d321dd48e887ef113625a491c86c117d2286c3408852a473152423a8661096948de5ee922e93871ee4380877505b20b3c6a289c30fe148d65e688fb06d60da435180ff02062fba919c39f1a1d48c60df8116a45f1524916c1b5177548ae1b582d906d948a60668329068533862d685af033e3382913c737244b01442764bd98d422f62911c711104948862529120a43f006c00e8044a43b19ac6964d5f8722357a90dc7d10de948667d08b7aa42f00cc01b85b2a42b1c2c4125213891a16aa908c4ab10b1483e335886ea41b19a45b04e9b88ba3a6a905c5790c1d482606180f4a40f0c644085203841e480a902c30904c5480e8b48344a40317a406c8ddb23ff2fdc1a151fd8bb6438a152c1ed054a0a528fdc4b70b8947e63868b06a3ef07c410a51f58bb615dc2e18e5b104d250606c81348e9325043a4515d805600a44c48c3d22ba28c28f9c6a312f50afe15f831ea3e31dd43f7474987821d2443851ef8c5a18bc82751ed9426255c30649439286287a8f5cc7512f9371e1c58dc6a3d315dc58051e78836317a8f1d1e3177547963878eeca3c7429c47d51e18f8621c28efc6a911253bb61078eeca3bb21bc71b87b91705476e83b8b0aa3b31234065859ea3af2fa447c51d5807600fc54891d3841e09928e8c0a301421fda8e7c42719cd1e9e3d287a6a39b44641078ac8a39739c45a551c9808200f42e251c792ce4716454804ca38709a413282cd0611470603089788eef12543bb90c6a37f1a6c8d7c7670d8142465a28e7d167d04b6096807d112a46bc8df86590cba198458d8b1911022c5420d85f510e217342618b1f0f8642428dfc881209546f637188170b8146ee390883aa3730e548c851af912a01f45918ee30cb219848d78b18a36f46ac8d98de7236b18dc3bd8852a36718e48d8c3df10ad46be2fa85cd098645ca8d6c95d116546ae1ee91a98efa215273acd6f130a39d487151a7891a3d7a4edc9851ade26b472289db21c5468e3478e039d5a214a44ac89500fa109477186590cce19943308b19164a2ac453c8a3915f6469c8d18a03140231b4661893f179a21c480c832b202a3ef470189e3047a08d45718b1f224639f458b51a795f61c443858b1d163e469664686aaa347387459251938ee621528c4c12704cd225603e812d164e225443e887b162a2c8c20d904b0cb2198458c85f50b9a130c62f8b1ea3071c6c3685165872a07642244f338bca0cac1b590330afa02bc05b8f3318f9225603e8b25203201f45928b2722ca2c5c2f2882714022f3444a8ae3084a380e4398cf30cb2380c58c5081847a405244ac07d164a2c9c8b28b170bca209c50688a51402280c6368ab114f228e457d812d21022c5420d8f6303b238a44398cfd08920f4c1e8866705ee448c005800f06622252840cb2710fe2c8c8408bc4a2eb1a9411b86e4a1031edc840516580fa04b48b2887f16463b8c32c8661163239f48b9d0af163d459603e8b151ce219744218b1aa2b73ab434951578e66))) (q (q (ReplayFast.packedGroup 6 0x3640358a4303b20c8c1ba81331c1e236a46ec06b14860c8c00b80150026178446e8a07199226cc2bf865b1dd5237608385e100d6290c0ec832306ea28b401380d90aee04cc46e88db18da34845e68cff1bbe0d0c1b5922b21c61714318863507c248da707cbcd1c1d27de1a188bd1432372a0f8c839106a1cfc1d840c18af217746ef86691cad01ae0f88013002a005c93b80150026005c0608a6300d6281c2fd8ca480d7030453189f7002e004c00a85d700d6294c94a85e713e501ae01b8031006a1ccc03549f7802a004c00b803503e203045318fdb13ee4a8c4f9911314a600dc0188633254e283c39985f500d71b5c2788835100e01aa953c66117c14a8e8898a530182298c30080c114c60eb400980330062055c0ad81df1fba0472889c0150026005c01a81f10182298c7ed89f70646444c4e08be9190e286c95389d906ee083c1a280d925454a9e00b801500260eac95880250eea3842889c0c114c6444c951ca33252b0eb400b801500261804943802500d6270c94a528791021ce441f5113802a004c00b803503e203045318fdb13ee4a9c52b911313b24a1c191837901b2083c9788344a22703641bc8323145a289c00b8015004e004c1d58729254600943ba8a8707da0fac9788345041218cc4298a19130a444c2ce52f1917a4bbe50c8e10a54f270c52f92a7146e0eac958c73b25454a9e34c80d906f20c8c107823d0e0a3a7c1a287810efe24ac492892d117a2fc45e688fb135a1b941b492b10f964a9a060c1f1006600d40608a3b07ea0d5a85dc7b71809421612786fc818307c400b8015002642144ec80c114a6211485d89fca5db1f1c4b350bb806e00d497690bb14ad4bb61bd8595104a28045e68a0917e2280c6618323145a00dc00b8015004e004c01a823d06d237d421589f90daa1d943c4885310aa00941f683eb0f72493c43786eb0a3248da2cac037006a1bfc36940c1802e00540099277041e1c441bd8323077228b40138825140628045068d1f198634845e6923b068a0d041f692d91bce22cc472895d25c2165406c80cd02ca030440b86c508f2125a970c42d06d64b7e0d98872a5b31dfc86392d38a3a214a2cac7110b2a4b4a96ac0b102c94b4e1bd88251406330c4298017002a004c943c76b109227e22cac37b041e0c8c3888825140634841a083ed068a330c91d8a0b135a28045e68d1f087228b451380270b2a214495290c70d3e1a7428e8bd7015e48ac8b340c18646289c013899b1b861a745eb80ff019a0302842d287257242128d4c3eb23514afe216810306d54ade41392939cb61712842d287256e4a4c2f58a330e7a4212949d2b706f60c8c5168a27004e209c5018a011416330c5e689ad10ae214c7e18fbb14da0fac3b2929314a61dfc95f52b786f6005c00a8013004a3b345298037006a4b42949c037006a1cc436b528783e2005c00a801324ef21144fe4f33830636762b58696999300dc01992b6947f0fc444c894685a721fc6ce41f1947e0b4c0f88cc89ddf24ec5068828999333245198017002a004c4fd89fd25b227dc1bd8f331ddd43b62ed8826a10b0ea49514f33884a28b451380270bca209c5018a01127e2f346798fb910e233f47994eef802a004c00b92d913ee0dec212832b006600c4503807d07523bbc1b580fd02ae17cc6798a4a9ddf24ec50688270bae3292664c017002a004c4fe8eef1992281a777c013002a005c4fe89fb070e4b644fb8425065600dc01a85e901b231141b48eef21da294c3cd90cf0dae27bc39892869ddf005c00a801313f627dc2128037006a009462f9085025a295c7778a52a1db00c401a823321da0d146908a0310521bfc38892e0a1db08cc0188035041e28dc18d8e00a10b03642f48387084a0cac5168a27004e376c5018a011a422f341a28ee310e233f41b5836903d606cc7de80ff1776429c8424cc9806e00cc00b801500263b8c32e92de83e3004c00a801705a627f451f92d913ee43b46648379242e283c0f88a07090717c465241f186f21974212832b145a289c013861f0af237746398981179a255c47d887906d618340f88fbd020603fc2414cc98026005400b82d313fa21f45198601199143b60098015002e0b4c87689fca42f28fc212832b0cc249da664c0330062004c1d68cc902b6055c0ef811ca1db0054009801724e9373631d88528b2b175c00b8015002618742ca9217140d0b4e51f8425065628b45138017002a004c16989f7193e0f6c03e92b91daa2f1450c8a13117a39ec49e8fbb19e633f41e183c1141e0b5c5dd88e71b9a298c1d592d306f228cc87685f9110220ec7ec9292a5a70d0c1b5817b0355373696a8dcc85a728fc212832b145a289c0198017002a009c009803525a60d541ab89fb06e60e7c1e689f30bd6209c5018a01198624fc5e688572366278c1e08fbb19fa0da431b8de705a6259a226c355089a0d5a975c47709f14ba666290fca5cb24ec1b652778bc249da96fd2b71365373600b801500264b7c9728a071432373465251558cc64552973c10b0b854b9600b80150026462c76a8a070c3a223a971c899128e0fba970ca3706360a02776c70f1dd94b4e019803525a54b7e019803525aa43f48c58a031476330c7308356a5bb209496dc8fb1401338e11e838519c629fa96cc033006a4b5e2038356a5ab0dcc1bd86791475) (ReplayFast.packedGroup 6 0x438e39d883e9aa3354460950738cd239c2822c7811d4b0f9c42a4e018e2220aa6efc5fb24e937461f082110691329630e8dca94bf1ee43fb4a578cda21ca529c49701aa46b2525c3ed01aa0d22523d01710dd290e1678870947711b42348809110528de25f84ea946718cc0f88a2d90363772513cdd11b9519e62118bde8b2b15fc32d85c2880318cc728425d90fa20da0fac5770b89073e35186a5112501ae0d381a910e501a642a80379986253a01ac61d10a500ce3dc86ea80631ee43f840278e6e1b5a00ac2d90029005e0fa81eb0681005616684448027004c5298a3714be00dc01a916c8027005c00a8013080227ec51b8a5f1bbe16542eb867900d228ec0358a43006200d44138a01141a2f344528ca5088a111c17a8ea51496009c39e8e01050e08cc1d19072804f01ac52186791bbe005c00a8013080227ec2ca85d7104e28344528ca5088e3a94525844504ba0abc50589ad145a289c01389d905ee295c0e9803318aa22cc32f851b0a421a3a019c017002a004c20089fb0b2a175c33c8827140631b45008bcd19fe01ac5218ddf141a2294652844704ba11141578a331d4a292c4ec82f70066291c52b81cf0aee1c445048cdb00d2289c01388ad119a013406e859f0d7e124c13282351125073e2bb8ddf002e0054009840113f616542eb867900d6290c5168a27004e041c0e78fd706de17142a4823512ce41142474ea58b2a01ac5218017002a004c2fb92b49467377c00b80150026165433c832f06d603fc0848a330bee283a52bc06b03ae290a3c5c32f0afa266a12ec0170026005433c806b1486377c20089fb0b2a175c4138a0d114a329422282f51406347c51b8a5f21c608cc12e8e0113b2095c11e86c314ae1a6c39189f90fa23df437b89fd09a21e2c4074033880216540348a3b00d600cc01a85fd1d49380601880351c01438e00b8015002610044fd85950bae19e44138a01179a377c0348a3b202a26d47be929513f932960348a3b006600d49314a638d2e14fc2b54a37802e0054009840113f601ac5218ddf0b2a175c33c8069147600cc0188035175a28045068bcd114a298c1e68445088e0bd418181cd03b228dc51983a302a209f407e823306dd298e0348a3b006600d41ab4401802e004c00a8069147600cc01a8355074e27cc1ab867914c627f42008ca5242e292a652c5f50b29298e0358a43083e005c009801500d228ec019803506aa0e9c4f98357079a19e40ec90e3088d16560098015002e01a451d8ca5065626d494a89fd0cf201ac5218033006a107c1aa835725720f3442b8a19143e341c4528595088e298c0ec928ea52b00cc01a840106ad41ce4f9810706dd32960358a43083e19e4652506b8bba396233cc06914760dcc33c4ca580d228ec0358a430066005c00a8013006a329473d893b12a228342ca9072994b005c00a801320d62544683929513f616560348a3b0066005c00a8013006a0d546528a330746276441287110b2a294a652c06b1486005c00a80131cda3294503529586d208cc1b58069147600cc00b8015002600d41aa83a5074e27644f9823d020e295c60b8a0ea4f718a442b527590f634ca871c94f19864ae442b507394c60d541ab83a7079a41cc4f9506b86d603f40348a3b00d6290c0198031002e0054009803506ae0f3422381cd02a64ad279ac5790c521672034c069149601ac93d4e0f87c241aa155c3e106820aac22240998c663b52034c06b14860dd404c8a3321c6291c00b8015002601a42fc89fb0bae3cd4413406980d602645198e0f022601a4018803302a649cc2e750e58be616ba79ac06b1486107c2da809906ea3eec4388cfd21ca3cd2889c6331b9543960358a4306ea28045e683231f7a280c690841f013228b4513802720662eec06990b907c20d0a707c013002a005c70789fd00d6290c20f88730cba49d279ac5b514660c8c5168a27002e005400985d70bf227ec413910b14022f347dd887119fa40ca707c06b1486107c03481e52572383c79a50e38be6329284ac90104293d862a486e29c1f02645198033006203f42fb81529be7253c6618dca999324241224c9d917a39ec452834106d2095c4fbc3e5088910761918375083a042c1b548dd87c6425212ec2f5046600c401a86ff04ba0a0451b48db904e3414223488f86ea105c6f944838d3a224a1d9c72910750b2e249889284b7107c62f4099802e0054009809913f60cd4035811f07660c8c5218375006200d42f581d91bb628045058a0d179a345c45282cb13fa377c1b4844904660bd413e89d904b604e406c8a071992223c4d9861d1ec10bee32d8fd68597005c00a8013013227ec2f5806b1486376c50688a507ca107c7ea409980d6290c20f809883e30f9406c863313ed02660358a430026005400b809913fa0f940ec832306ea43942238a0712a2120c73d8be7149502660098017002a237450785f500d6290c1ba8013002e005446e8a0f0906291c6ef832303e243941f183e110f600942f380d903b2236c07e810301fe02641658c9d0d210b2e191806b14860dd45168a27004e26a44d88985117a39ec452834506d2355c22481eb05f6123a04cca2d144e005c00a80270026187c85c89b30ba2173c2ae867501320b2c6ab8bba83e301ac08f833503e1377e03592c291b7004c00b801511ba283c2418a470bce)) (q (ReplayFast.packedGroup 6 0xc9c14b88b8a69718343a3886ea38347042b5534592ee15aa097c12f0d2137163ba8dc49e8f1da47a35341998646f63148852a33300dc2234f8b8c663b827a0cd1f131d3c164cd893317cd3c0e05480a5046608f455783ab0e760a12080c5df02013a4638e8f049ccb0c9c8cc4e5d891a1b3a444c48d1b02214a080c101159e29ac05580a51456222456586611cba1bfc3958723268a2abc56b8a031402347c67f8e650b8e170c43784af102e160c2c087bf09d212dc24689650d8a081c37d4e6582022b3c4448e5d0dfe4d145008cff140634846368d1f0e562abc05380a501fa3a441b9839b1cc93a4607e8acf0e462b5c3958aaf0dfe19845658a6b0156029c052809b0112021c515808b020e2aac0a980cb02160424748848d199a13a425785c10aee21bc55f87c10f7e03c45dd8ee5242e1bea748c0cb0112021c0458e910b3e2afc0788ee5041e4d1a748ca6b013628ac40b858110de1b143e087bf040e2ef272ec8890cc22b2c2da80ab014a019c27784f1095e12142568e5d104e280c5008d2119fe17042e3881b01fa21cc748900315553a4605380a50112021c045815302b2032c0788ee5068a083c20f8aaf07522aea72ec0a7014a021c1b9838715562fd60ac815b01860472444c101159e02ac05380a50e3a3c1427784f1157e12bc24685771b26263c4bf8c6d1416167c41380cb06e60e1c78141018b6a02ac05288890cc22fd45008cff0bbe040472e8abf0aee170425784ef0e5e3d02080c5df1596040430e828b269a2b7a72ec6d90b6a3ca439784a915ae39743dc91bc97eb177c2da882311131b6405580a501161bfc9a141018cc22b2c2ef889f140233fc5048bf1140634846368d1f0b6a022c04387030d321b6405380a501360224515881f02022aac9a988890b5a032c0788ee51d2203f40ac8373242e4d6425884b31cba123479486c5041e2abc5fa93409d23177c44f8a0119fe280c68f87030d3202ac05485c710de39743d987b9091a3a4456b48898d32484c362934b04061b642da80a9014a083c5578f290e7a2b5c4448d4507523e2a9acccff14d6026c51585c10b8e1ba48de85830b020b6c3e58cf311264d5e0d88c5482032b2c44f8a0119fe280c63693532426227c50589ad1406347c68387030d3229ac04d8089010e28ac04586c10d8a0acc0808ac710862b7c37389c31ede1dfc8a387cd26ab01845ee897917760416035917a8203227c5008cff14061a64535809b145615fc67485951e12266c2e082dd020a04040f79260a6a70224043808b157e15dc2e08e5d091a166c9a8c6330c3e2b7c9a7c843158d4d363308a6b013628ac44f8a031416341c66189ad1ede214c373914719e61e043bf87cd22aa2f7a9a5cab3269303c42d653478d8a20641a253458b6a029c0528087104a208c1b985db0bc62afc555815b02b2039408e534389de495c27853418e0620945048bf11a8a1cf456b533f8636203299ec7670ea516f640d85bca6773ce459a4a67804203da41ec4170656299c41e83c0a6670d541a8819b26654ce61a8933787fa0ffc039533586aa0d4436886d3033614cc999c2c700e54cc616e86611eb215dc0d885c10a963702997c66110de17042a584b6a65b1c344114ce7859e339a995c72918d14ca642988570ef60f7c6f351bd981a33fc8de5327874a0e9c029532585e210dc04a87dea64717c42d553218a6a067c039509b8b0a426a98fc61b109606dc0c68172a63b2654306920b10e6151c0d680b102f60b7445a8c55177623ac44990a702ca0cc44cd4bc78cba37dc2f28a0314163c247808995135a1254905887314da1a3c0d682dd178d407e30a860d035a05fc80f531b8e4a092c37a53199cfa30e40e38116a62f21fc18d8814a6274c4c42b93158d0619fc46d53139432287c68388a5104e1a1c223531190e233f403582d117754c3e017802d0d914c363c5832d11254c2e03089dd0f05497e5d88bf91c0d35f62128bc506d21ecc6be4cb78bb2036c92f8cb71c8927ce555801b003a00644f9530986460dd41b4526b8ad218c4723525f83ae18d4348508196c642045964ccd88ea3332009c01324bd487e009921e8f4f004c3d35137802649aa670c01319c1436e00990da811f004c047408d80260232022c013008902460098090808f004c0234ff580263fd2024c01300912a0e0098a829ecb004c7b2479f80261e7a7e4c0131f9134760098d1c98f3004c63c46478026191a5fec01317f901ce00980728f2f004c3cb48ab81b2076490b8dd1027244dc455804e93cf330c4cd88531f8611e431b863313cd4c1e2fe80f4a60b4b6c41153038bfa054a980c5250a0d373e6e78950a5ff06440b952fd8702373a97dc7130e1a276411389e0853f0aec14f52c380264b0a97cc31504f94bde29684ea88a7101c229819506a54bd60ca846ea5e7211421b52f18332078a965c843108a26cc63189b49ecf0dec1918f6710493cc61ce8f30a45b14fc91652c38f661ee454189eea5730d4c1ab83a504593bae2bb8eeaa56b0f240f98244a51f0f9442e4bd3892a124c5e94a219816288494752b1820a19c42e152a38476445c37241a98f9a1b92099c1050b8606a40995295841a4a3e1038bd4a4c715dc2cf820f242e124c1a2834910320ca496586c311260ad4459521784120c9c1a251ad820e04ca8b6cd5d0b3d) (q (ReplayFast.packedGroup 6 0x28045e68a031a42347c09f8adb14d6026c515837b1f763c0c1d48aaf041e0d1406d80d30b26266c85388d511de04340ed922b1a5e2eea781c13f15b6022c044808705163b941bd939d15760c8c7378a01179a280c69080a9014e02947818203041e2abc13e823306d20db420a80fd08d23e9c0a84481957e39bc5008cff027e2b6c33091fd19e60d8c2bb86611cde280467f8a0314d6026c679886f13361a6434d848126613aee2fe8eba9e2f198467f8a6b013628ac40d8329064e33cc4378c410b86224c16e93569e070c8c05480a7014a3d9c1a283cd019611a479f81509d7739bc5008bcd140634840458089010e0a2c772813f15b64e7455d8101158622fc75d4ebd9cde28045e68a031a42022c044808705163b9409f8adb273a2aec2eb85e50bbe4d8455f8ac31d773aec1918ebd0752480c5574ebd8152029c052815902b603f49c88ebd06d539be0458089010e0a2c772813f15b645e45558e13104637dc41285df1e362afa709c28b027e2b6c9ce8abb0d5a019437f8711155e0ea49d78dd8851704fc56d939d1576029c0528e13157e39bc1458a03104e0dcc1c38aab01e23b5e2fe815a9cd70f7491c428b810e0224045828b15be39ac3118ac7198604fc56d939d1576029c4258847086e2b4c76b8e150e221c341e68aaf1aca2b5a76bc28b15be2b4c3b5869b1c262afc735861d1a3e4e7455d813f15b639bc6cc86c104be484a735ccc3273a2aec09f8adb1c262afc737828b15be214c42b8f4f0efe1e041e68ad31cd628045058bcd135a29b476b83731e064e9c55b4f039f7629ac04d8a2b23662f141958de71f7a259a76bd39d157602a40538089010e022c234841510e619749cd4e6f814e02942eb85eb1dad39ae3ba8ad7027e2b6c411889f0dfe3c5c5674e13827e2b6c2f2828b15be4e7455d80a9014e384c1fa8e6b08d20dcc4138a0319864e9a735c089010e022c20a88730cba392e4258ac69c270a2c56f813f15b62adc7dc85e50c66364456b939d157602a40538089010e2f146bc8ee3086e1ecc56186651c260dcc23483cd10ae2864683889f22762b3a709c425065618cc09f8adb0bca29ac04d8a2b104e280c5008cc3127e2f3442991b313c63ef43bf8bde9bcb0e7c932428ba73a2aec2038c230515337e68f86c09847211442f8e6e85171ab4145939d15760224043808b10d62104421887f15a62b1c62d8ad6981f1ab4145876510d6210443f8cdf15a522361918f968303008407a413f83022afc725939d157617ec6078acf1bca2b5c4e187b915be21f44468c23211630c49918839027e133c60f4de591023a4c7a84c0f83022afc2fd939d157602ac0528089010e022c7458a6f0e4e39e456183a107560eb427884ef10fa22043308ee5155e2aac24684af15be2b5c2f093ab0e1e400c7a090c683034e74535809b181e2b3c6f28adf275618cc4298a19143a26144d68e8b158619842ec8cf30dce39143488a6d22aa0b7473a81809bcb303c567939d157621f466b8aaf011602240438c191dca223405480a71bca11cc1fd812d156d37961078373075a2aac1918e81124a3a2c5e68e131585303e9ce8abb0112021c045939f1bca2b7c60c8ee51cd62b5c3808f0306e60eac1d68aaf155608f4191820f181d3c0e9ce8abb1bca2b7c43e80a9014e385a735c08b0112021c9ce8abb1bca2b7c60c8ee510fa22349cf80a9014e39ac70bc47307f6385a735c37307562abc78183230e0a39ac9d64de5a73e4e7455d8089010e022c4e18ad7110237941b983a107560eb47728aaf15560c8c1078f030e0a303e7408c0f2759379605480a71bca11c29cfd39d157602ac05487b30f722b5c440939e9d2b19842bb86331d2a17029ddc2af056a112a9dcc5210a361a5a9dbc2ad060d4ed633393b3884621ca9d8c69b1b314ebe9cc822ea75b1a643724a33871628ca9d5c77515ae1c8478b4f598bb23d629d4c76b0d36385436183cd04060d429d3c089010e022c424884b15a62b1c9d2c6231e9d4e8e0fd822ca7430e5c911539d9c664e8420f8439273a2b4c7e98ad710e202ac05487b30f86203c4088acf0e4222129d0c6ad00ca019c9ce87b0a73f1ce4409539d810e02240458f212737211c56353998152029414381fb05094e5e143828503f608ba611cc231585349e20f89971ade22944d48d26a72b1f043fb5393830a111a9c8c0cb068603c4559538f8c5e18b45ee538d8362170a9c5c3cd06e63df274ace95131d4e262bb8f00a70f0fa49c2c63d10ad4e0e05380a500c6056c0ac80c301f14e061c0836e86031df418087f0a6ff1c6c41b537d8f8238329bdc3e70efa3df29bcc77d10aa0ab43f851498a9a4522620ccff18814dde11083569a8310846a04d918eea1c346c853759a9e3cd29a0d34114054dce1ea8854a6e32aac1b9839307362acc62c8aaea6df0f9c222453f8a7e15343f74c27883e2f9a240c57719fe17042e18a6b01361a64240886f10e61f043df81b1184d4db63b38d98a6d7074434853698cce31529b3c2af08894d964118bf90d894d8e05580a5095213aa9b0c5df117d4d7e3b586c29e6302a4052808904a60e141c0837b155e2aec7988ab2a6bb089c9adc737050d4d663bf8852a6a718b4429534d9456026c4598a6b269a08dc4494fc79a42330c1f68fc706914d36535809b145622cc6f38893122a) (ReplayFast.packedGroup 6 0x3641bc83429b370f5494b42ff891a435a031c06301f2029c052808705fd242e1bc8e8085ff4e0c7a08150813704fc565809b05fd23be09f8acb0e6a02a40528dc8829f1964678409b8136242c567808b0112021c75e8ee5155617ac6ed8a03198628045e6885507d63344477409b9216026c09f8acb029e08747988d9b027e2b2c748809b029e08744d780e51d81053e0458089010e3af4772809b027e2b2c05480a51dae4d6c09f8acb06e6053c1d48f0d157620941f28323140634849c84ed781363b041b98d9b87522aec0458089010e3af4772832307ca3b5c50c8d07218a366c45f4ed7811602240438ebd1f4d3b0605380a51dad3af604d813f1596089c75e8ebf81e20e8c1aa4ebd827e2b2c55585eb1d7a3c344118a0319863afc01a85aa9d7f04fc75f4ebd955617ac09f8acb0136089c75e85a706aa4e2c1ab4ebd827e2b2c75e809a9d2304fc56584a31d2216d445f91209d2304fc56584a301363a4475ec22725a13a4609f8acb09463a442d885ab0042018c9834e91827e2b2c251890b01361cdc3698f290bfa2aac78580351432341c8bc4dc9844e37225cbc3db10a92ace113839d06a1242e04d813f15961c7c044808701163c4474884a926c6130c56d85d70bfa3bc42578ac315563b948bc8a0119fe1984801409b827e2b2c04480870116019c557809b0dfe2acc567905b15b61c4c56b8ec109524d8c261890b0bae17f425e8aab0a1249bc5018cc310a6187431185b1158e021c032808b00ce212c33e8b970c3539de20f9308956704fc565870b05ff3c4456d409b955e026c515905b15b60bfc567823d070a20945018a091402330c66d8bf1179a39dc37486eb10aa214c40c85670c6e18e41b6836917ba06c45594e77870a20945048cdb1406330c11e8a6b013628ac4298fbb10aa18dc31c856717ba2acc4378871085648ba559ca6b01361f343e58bba8acf0ac415682628907392c55b42ffa0b62b6c5578385104a28247838a031986213c53580a9014e026c51588531f76215431b8639079a120c56b88830ace4df45dd8bdd05fe0f9c3fc8abb0d0239da241c0870112022c3118ac7079a18e431b8adb155e0e144128a011f7633fc5048cdb1406330c09f8acb14d6026c515871912162b4c75e87b30f921f1c5598bbb15562f742f582b1055a098c89d848304663cb45614ebd978a3cea559c84f027e2b2c53580ab0152026c51587b30f9222c4409880f156622140788ebd073e1b341ac505b827e3c445654fab8b7a3962647c233191d3e9e5e08ee49f2f1bac19192e513993d46440905a9e8317e408e4f1b915201341334f038bfa16b275ec61d0c662afc07885b09cdf175c2f2936126922afa709c0f106ad37e61f2924924b136865f48da08b2731b468f85929be3007c07c4dd9874617f40788a14981f347c690924494a717ac44f47e9888e112c16783068b273eac2cd448186460db2145c69f03d61b0a12fc70d0d364db209fc0a9014e0224043808b273a2aec09f8adb05163b947378a031402330c6908bcd09021c0c3868e13159e2b5c55583870646097c1a08e81079a2afc241836b082a10942378ab710fe4e9c56f448381fa041c61c8ac284bf12047098aab027e2b6c3868ad70e062b3c3888aaf0dfe39bc5008bcd015602a405282031bb20a041198df1020e2b0c69f84c30fa2097c27744819cde280c690808b0112021c1458ee5027e2b6c04d8a2b09022aac2f583930b262abc1078483102e206c952936506820d1474082b50a3e11e45294483981e2b3c0458089010e0a2c7728593155e04fc56d848115560e4c6fc8adf090620643f492a4890728ac04d813f15b6022c044808705163b942408aab072639bc5018cc31bf22b7c91d8fc31a3e164c55792d91166370c1078d2114d60d144cd80cd090537e60458089010e0a2c772859300fa211455b4c0f81160224043828b1dca164c03e8ab7181e37be4228ade981f303c7378a031a3e022c044808705163b942c98aaf1d3e083c09f8adb197e147c34c8481155617ac50589ad14122fc46618a6b013628ac7e1923b1386370c4cd8de700c20ca45eb897908ea1b8c3e58ebd213d303e7378a031a3e022c044808705163b942c98aaf1d3e083c09f8adb197e147c5048cdb17e2120455583930d324a8c03e8d21141a4e7455d881b08f20d041a283cd056a0354066934d181e1dac56f4593827e2b6c2c98e6f1406022c044808705163b941928f1b0d32266c5008f0309022aac69083931bf23ee42f58bcd127e29ac04d84251dc62f141b590150cba3ef43e18def177611e4473891726ca06ac15283c89e3704fc56d8e6f1402164c78184811556280c690808b0112021c1458ee5072637e47dc832504aa2f3449f8a6b013610947718bc506d6405432e8fbd17763154473890903564ad2781c6651dc5164e09f8adb09022aac2f58e6f140233fc55b85930cca34b44378acf0f66152c3df8ad70e4a400c69f8ac28b2704fc56d808b0112021c1458ee509022aac7378a031986211456f923b1f8628045e6809b145623bc3bf8bdd0b253af60e8866722f53aee3e6887105b24eb22c9c39314d6026c2c948ef9f860e4c535809b1456214c31b8bdd0b270c8c95f92bc8acf159c3df924e89034e7455d808b0112021c1458ee51d7a3aec2408323157e047c7378a0b135a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2944138a03140231b45e688ef04060a1c36983a9091a3c8c55548ef9a42022c044808700ce3b9419180a9014e26bc1a283411556032c1e683a90d1a3cfc23444838bca04fc56587370116022404380671dca02a405380a500fa18cc3b28483140628046368d21179a23bc1918a6b15560ea41438285040608cc1a280cb131a1a32535c08b0112021c0338ee5027e2b2c06c8e810b46080c24686d6945b04fc56587370152029404482852732094a477c08b0112021c0338ebc890717940458089010e019c772837b104d0406080848311de2b7a4d7cd2118da022c044808700ce3b945168e8091df01f43b28895157e18cc2f2808b0112021c0338ee5072204fc56586d10d9e080c2468d51156e23bc5018c6d0b3615e472548ef81160224043806720ce3b9244ac13f1aaa2b2a241c255108a2adc033881f11290bfe38986a119c504060338255103e04fc565872f15ae225455b8def01573c5c75a406781562b6c0338e9d00ce0dcc09f8acb015202949ae40ab80ce0dcc09f8acb0e663f7456181011576306456f8e57130233fc33080aa820323bc557837d00cd02ae09f8acb1e222afc03383731fba2b0c2bb87331cde02ac05285c1095e0bfa033ce6f027e2b2c2418abb00ce3c4460c873307422afc56f8fdd1586395c2bb898119fe04042e089af095e20cc37949af827e2b2c033848315760e847ee8ac318322b7c3998e57130233fc7888abf1cde040403e87650d9e15dc05580a50116495c17fc4ef0c0239645554101827e2b2c033848315760e847ee86611585019e033813f15961c743978737155e1bfc56d80870112022c5678ad70f723c245638ce3159e1a8478a406795b6120c55d8e6f027e2b2c0338ac302020bfc254849f157e29ac3018577135e0e7c41382211aba3cb217fc0671586198409f8acb0d9e35d417f8e3894d72b6c55f8ac309062aec73780a7014a0404413860314020e7c0718cff14d522fe2da88bf027e449c5654067827e2b2c2418abb00ce1b44110924b155e39bc0448c23049e20a45048a0117e22f346148acf047a37d4569884920ca2ada611c483157638cc033c06500ce35d417f8c230f5d38ce09f8acb0112492c3688aaf04421c2c1278c29159d120e2418d279c662b7a241cd2715b639bc09f8acb00fa209c3b28a031de61b3c24684a909062afa779cd2715b639bc4138a0d114a04fc56587370e5e2abc56b8d9b1e2e3ad455b4e8b8c663d7a72bc07d0eca04fc56586cf1e5212a455f4d279cde04fc5658f110e662afc7458ac30aee3bcc4a68aab1a4e2b7c3308e571e513bce56183a71556076409f8acb1e222afc3998e6f1a4e2b7c7948c6d134e3c7a693c13f15963c4455f8e6f1de62b5c08381d90cc2349c7ac4e8b8112021c0458f3110863a2a798c13f15961ccc05585f5106a10e40548adf00fa1d94443841f191a203a737c13f159639bc56d8f11157e17642f38ac315560e9c7ee4e6f8bd639bc555495f9aea0bfc4af44838c660224043808b18da330c2cd8cdd0af2120a796c13f15961b4c8ec83549e5304fc565807d0c661d9472e8f5e9e3f0224043808b0cc24d443484ea986ea3aa2702c0cb0b45074e0e98e049e2f1da403e4f0da366413a785c65d0c461a3a76bc34106920ca406f4dd799ce4e5217fc13f15961d943c882fe81eb007c07a4d75827e2b2c3b2879b05ff01f456f409b8bee13c203ec09b157e18cc03e82ff1586375c56d8ed715ae35d42ec813f159626146838f5f10463a1c2468713159e3bc45574ed781362afc17f8ac30bb218cc09f8acb015602944298e95143212bc4c2872f234e13aa6ebc2ff1586375c03e83a101362afc2ec8633027e2b2c4a68aab10a619844edca1913b6287217fcdd700fa04fc56582ff15b60e847ee4ec18e5a30b217fc07d01362afc319813f159602ac05285e505fe28644c28d0721fa3b0406585a3091a208c37f84f10da617dc1a793709d830dcc09f8acb06aa089c74ec385155d375e04d8abf1bae0bfc50c8d071d3a43f456d4e9d9576375c17f8a1f114a330c044808701163c7c5618f21083e2b1c4258ab706560f547148e9d19293a2e7908ac69baf01f404d8abf0c66214c1b98abb027e2b2c05480a51432341c6eb8adb072e2abc11382870dfe36326ebcabb11de0df4557407d80fa375c1b9808b0112021c772809b06f22aac30093829baf022c04480871dca0dec56d42ff8136384455f407d9d822b6c6eb808b0112021c772809b157e18cc03e85d70bce17645558ac327060bfc1d68a19251e2aea6ebc09b157e28ae3198dd680fb026c55f86331aea01f455b808b0112021c7728d6f1d1628aa535c15101fa3d62515c09b157e18cc5618f5f0aee04fc5358a2b1096405c4298e95199a284c50e8f1711f626b481a8e469d1701f455b808b0112021c772809b157e0bfc06c8f351c950bfe45e8ec115b6022c04480871dca026c05380a5155617e41919383075a2aec1f283430196054c07e8f3680fb3b0456d808b0112021c772809b157e18cc05380a507b60c9442d8a19130a22f473d8343019603645558e8b05fe15dc56185f902b60ebc03e4e8b9556029c05285d70bb2054c0ad8ac301fa0ebc745836d155e08f456742ff9826080c319813f15960bfc2cd4ec181362afc5dcc5e50c662ee275ec37b1dc93a461ed8a869b93) (ReplayFast.packedGroup 6 0x28644fb84471782372c1579311030a42ca694c6011a514e464408e92a71f17c42e65383870e0e0457353718e4e09729b6c21d0da54d9e6618c4aa6c70c0c8b2536184360d429aeca0319860f6c19291511da947be5018cc3239e4d748f7935f8f7e483a8f7c429235647bc4b39328a6bb473c5018cc3235621cc67e866d12ce2eec9c79328a06b105c81a535b86f62c629abd0171ce14d465e98b0287ef0fe41fb8072a69f1c74053534d89e62f7a99ec41f167d274634d8e150ed627426e0c87119fa370299cc2b526cd4cde1be832d046a38b299ac37306aa4062999d333160e1c2c5bc53338e061c44584533197021c4458853218c3e2dd2031c06326414c9e0319326a637018c999530d80c64ce2983c0632669004e03180128f4f018c3d3513780c644da670c06319c1006e031801a8033018c00c401d80c600727b2c0631ec91e7e031879e9f93018c7e44d1d80c6347263cc06318f1191e031864697fb018c5fe405380c6014a2afc0630abd01ce03180728f2f018c3cb52e5856a4b8a96dc57725b643b296ac57b0afa2fba968c7030422302c15a8340a57b1c8c3e984c10ded4ad66748b76a54b018c0448019003a006c02486f6a52f1a6438186c0a52b018c322864100e549c61aa821b008949be0cb9264a4c3176c41152578d364d7a924c2c3045d3e7e031801d1f3d49160318f650f5d4906031822724961b4c2999332a473107c5a4523190320db281ac381206a2092917c063266d48b6161819f0821487e16382c506b148468c89203806e4dca8ecc0ed234f0e7c1a94e739bee282c4d68a03198619842bb85df0c661b9c7e186911ce629b4439806b05ba23ca8d1cbad2343105c81a51858b9a17542fb81169a57018c00e91849383030c08b443d86ee08f43828699041e1b144db89c1181a2f344898c87275a1ba41b4836d2546098c1a083450a9606c4156843d030e259c695519585de093a871c021003e12b4038822e9c831c3472050db80c6006c00c801d1369435e4d486610dce18cc7dd91470f9a1a3c7b7885710a62eec96682b517b9431603184a917421b3c3698aa30a6a0b1403950c18756220487150a98aae1224283509f8e521bd2843c72b18512f1e3818f090c3e15e43dc8bc69cdf06fc73750718e321bd2833c71d0de9416e3818b1e9a4f1cf46934905920a23f281aca0d114a28045e68a03127e330c1ea832b19ba4dcc8d5901507860f04290817f0ed2379c00a81f323413fb6569899a9fd7184c30681af25a92ed634d8bb49f4f04540464f5f902620342b2876523453d2e1d78a149dd310941958ee886e3109419583709e83043c0464f3f825a2c4a79dc9c316453cde05e81649e6338ec5894f2d84920a0a794c42510f13c7e2ec8e949e2f1f0c5904f1592ae21cc437860d05ba151c6e04f118d363faa779c32b16253b9e2ec865b0d1d38661ba8e189d6b15dc754d27d10a53a76598820f15f939d659b8775166139be06381729caf2c545718b131c9b0dfc8c84e4b80c6006490f4e398d3238e271fc6991e9538e637187050e022c32719c11101f2056a70bc52d0cad383e2a785230ae937be08985ce9bab03641c58dd4914f15dc2ec88a7103a12cc258893b1c7d2f8e5f18be69b47018c00d801d003227f26bec4c91aeb13b4277852b0959357624684ec9a7301441434d2780a20a12671c2ef0111329e0f88aea8113018c0444ca39f1a214a613c32b1af9308e3ba8ca698331c246514bd384aa04b256fc43924e12b6e1bf8c2694d70c8c5354ad78e863fb23eec76f1dcd1f6e031818f00e5194e3ed80970fb9193e327806f0ca52b4e40c930c959f00b494a4acb805a2f4a561c70b19c52afe02092609577177473a4ab7866a04b2557c03f20e12aae1c892a494d70de472648f3813e23ca516ca55210d289e34d933c83e30e2c0f849ff8712383a4d7c79d24211dde3878776931b178c937454388fa150a4afc705232923be3ea931a917f028c916489588ee49020fbc2a903ed120e17390c0853f07f414f413f818e48c2080c4ed0aa213c2055c0630036006400e89ee8153018c00d8019003a27fa053cda3014b018c00c801d00362a0a045c0631a71022600d90da80fb17943198cc71055019e5ae8f5916d5018e031813f159601f43978ad70e6e019c0968ab70156349a03ec06300fa349a043c8e3131501f6031808b0112021c0338ee5027e2b2c03e83e50eca22543688abf040618cc6ac8ea880cb0e342f28a2680c7022c044808700ce3b94031806506f22aaa032c06306e604fc5658101129a2b6a031c08b0112021c0338ee5027e2b2c0808adb1e222afc3998abb00c60eb455583230bce03640328adf00fa18cc3b286d10d9e080c24690a91d0101960528845156e019c0964063814a040456d8abb0152029c0318adf10fa385a031c08b0112021c0338ee5064604fc5658fdd15863c4455f873300ca01f472b876513161b44643820304563a0400f80631555029609f8acb02022b6c7888abf15760eac7ee8ac30aee02a439980a5050e080c0458089010e019c7728a2d0646335c43e894d15be2aac3198c72820304fc5658101155e1cdc2418abf117e22544af8ac28907022c044808700ce3b941bd8abb02022abc2418adf0116022404388ef0c3e4d3a477c13f15961cdc2f2808b0112021c0338ee50152)) (q (ReplayFast.packedGroup 6 0x2a4ca3154ab8dfa260aa52d45b28c25294501882317361b045f48a1b10a652a62ef8b6aa94b516ca52546196fe2e546e28b90a10b210c842538996a64e245bf49bf937e2fa463a8a0910462d6c7288b68a10b1054649848d002e36ec26784df1b621384272861d0dfe1734a3090850e721c9ca559410a10b173430e86ff2952008c20a86ff295a516ca34872b10e21ecc84254ad882a1bfc391873d191a158c00e81bb038a260c20a942b28d210cc228942902b21dac8008b3516ae2d9419592daa8c3005c267848d0c3a1bfc17882ed0dfa260ca3087390e7e52ac8d789b7181a510aa55d45b082a51a64c19468a8c3005c27084cf0b9a123430e86ff28c252a65ae8b6b172a529e2bb85db1e01518600b82f1099e0bb437e8983091a187420a86ff28c2516ca34c853143226ec3609428a8c30bc426782ed0dfa0b8c26f841510222214a309468a94b347c6618853235d005e4238016a94748bc1ab547196fe51c45ca54a1870e2bbaa4fd3651dc62cc24f7c4a700e523d64fc91e113dd005e42588f4802b005c00a549d986217c406185d0a8974784599832507b61d245cb5443971e2e2479c8b10a82f215c3198b571f362d629e8c32527a123d62199417082a324ca258437012e23d436584150c36511c226871d0e6e510a99dcb3326762bf2a4dc7df0149526659987b9166d525e737861aa1034204581549584ae0d5aa49cb39164a0c941e15351a6a22cb2a48cbd115f1523e07380c8a91b04ac518548b966a1da459b544b812a23d4a255489864a0f3c1e14c3f987e28f2a2acb4723c22d12a0bc84b28aa505c21b54879d3a2c4aa42cb35165a227459b4f179e2e2c7aa41c7b71eb5520659b8e911645505e0a79416a8ab0254a2a5417a82e025c04988f50c36511c27085aca8ff282450d882326e62d2aa3ecb8f0f862e22a3dcb3516622ce492f8b36a8f30e8c1a954778e524212a3ac01900492f6611e8bd8a82f212ca0b542f973e0dd45a55417a82e50bc0e08436a8d31c8ca34546590fe2042a23c0c5288d3d1e5cc8b5b172a2da42bb8f46a82f0bb417884cf082a210c37e94651926133c27085cd282d51cea08941b138650728d7cb81171e46bc5c9546f9a9a2152a32c739099e5194270946ea8e32e1c4e18b90a8df0bb417886fd082a324ca36c5cd28a1519626782ed05e21bf420a946528d151ae6fb8b5ca8d31cf4a21546796ba49845b55465829e10cc26782ed05e21bf4a30c6ff091a1054a15946113060bc426784e109be17342288b9906a250a4a31c20326c9518617182f104ae113c2958810882301bc0388410a8bf2d0c1f28b1ca8bb087c164545583920704a2a861aa8b735345c08b8f0ece2e4aa2cd3831049515e58193a1167d515642388f4a8a71054a28c87310e2506c3dc941ca89f3874a26cb0f17a62ce2a25c1c90382186aa16cab716762bf4598942d16695126a22812d16622ccc4e18b36a88f063c0b95445825a2ceaa21c12d1666478459a5441970251045c94d15864a3452a20ce07171d45b68b68822a87f1a84372543d966e2d245918bd115e950ee5ac857716cd50e65ab86a116a950de04a8097086d50d65968577165550ce62f8b92a2ff13848bf54318c662d4aa17cdbb082a1156649861a88a311542288810a85b1dac555542b971a47845c35429a84e21c28b5d16b1719509e5bd87c316f139ce21d8e72a84b0e949b05417a8424774a0b443d864610f2a10d41b2842508e3308b6aa84350744e1941f8cc22d82a0ec66116c5506e3308b66a8332e147d08b8aa82f2e145c594158f8621da4c1c98316f61a845bc541396f62de479c8b069e8f3d1c5c8541197262dac44e8b8e9e8f2e347a38b5aa81b347ca06540f8cc22da2a06c6612801502e5cd8b7ea8130d441ab83a301ed501e319859aa80b1a6c9b25403972638dc5c7540196d22d845b38e0716c94ffe9ff85d90bc22ba29ffcb4f0bce2baa7a3c6331e8d4ff61918a96a7f72f0491ac8530c662cf2856d23511f610ac85653f98efe0ad45ef5283a50627829fbc1bf018e04729facb890c522dba9f9c703275a314c41253f1844e0e741ac47c584761f1437253ef86361c941424fab931e24cc7d553ed893613ac9f5c52309151106039825708814fa610d8f2ca7cf14c412b53e58afe196c2ef85c086670ccc47d53e38be64d229f0c5f327ba03c42d685311eca004c9efc22306b14f7607890e4a7b71c7c37a53a789864e9a9ecc2ed049d4f5e6dd84eaa7ab1c7486253d3940628246618f071f8646a417c53d187b62e5c9e7c94307854f364728164a7970c3c13e53c987ca111a9e3cce30df13a867508a02a78b0b8c40853c38fa61f5472553c19026202c160831ca77f240445953bd803a006400d8a0ea75f1c4c5844dd58bd61c4c6ea9362a6cf0f548bb9367129d4eae15e831ea74f1cac37b539f84420d529ceccc519b94c6e114931b0da94e6e25f85d29bab34144154a6b97c2041c7408a6b0c6618d43188dd5042228fa976c2e1063d4a4e3e492ec9d47176c2bb929324c1110607683528877177c33086330882215c21d90ed141626b47518cf2887710ec67944418c66198450c8a1d1a0e26b48768cf308821a429ccc38116854e563148612920b202440282c884af10142018072802b0f9400a844506820aac12b8245120a0852859c3e512a2) (ReplayFast.packedGroup 6 0x4c0c0ab83a903c92e6e59b8ed5164509363ba8b968463516c118407d9736093403e4e6f8cb21732541c22306a129ce4e18b48849b1cac27084cf049927ee5ac89c316a90936126865908234774a0c424d8b9a5144212948484632e647a394a51046280c68f91af0d8250c203ecb9b046201f426784e10e8239bc8bf85d10cea19cc32c86171c9616b4a708d9f049908c603e84cf09c21d0424686ff0822185c2d6934901d64c64118441180fa133c2708741091a1bfc8bf84110c3a16a494a946113f629dc1b98a7293f751844fd821f266a29ce939940d1049104624686ff269208c654994d280fb12b4038841100fa08c47378741099e138424686ff22fe174433a86730cb2526c7fe804502223fec800927280fb10443d984ad1b62332c0378dbb099e1d0424686ff0c3645fc5cc8f47299e01f400f80c514e5104620884ad00e21d0426786fd274601bc270848d0dfe2a0c00f8e6f22fe1964a26927329c24cd2737c12d29092a0e07c944d025a4cd4a3d4411899e13843a0848d0dfe1044541801f01c65384a734a83899e12b40378dbb1b621394270848d0dfe2a0c07b824d271601f432c81c7037a19d40ac8f4706e649ca03ecdbb09ca138424686ff0c364c7c8bf8e6f02b22e647a3941106e60e7c8df927300fa50c492f941aa717511c00d861b0ce61964771948488231d0426786fd095a01bc6dd8db1091a1bfc539801f03f64e2c1aa835708220e7ca73867522fd29ce03884cf0e82516c24686ff045a29cc1ab83cd08220e7ca73917f0cb2500c43988551e2328644dd8f10a9cf2e64a678f46a7171bf4a2d8a8302e6093400d81fb0c3619cc1aa835717323d1c9c59410a9cb107c5944b9b908e2e6aa2ec0f301d6095c039945d01192fe60968b3916622bf4a438b1316660e445fc54e387b60f1aa70c5d101863fd254bc425152d537e11e93f2a9bb1b9c59f4bf9904a2fe465f4ef386463bcaa6dc6611f415366599941d1ce22d12a6bcb65298e33caa60cb992856481c4114b9b90862e6aa27c5bd0dd149ce43988252102280c68f8f1097372e6c32c848d0dfe185c27087230e7a527ca159207289e20949a4946b24e64fdc5985273a4e626dc6068873084a4cea939cad7070a2c2a74dc82506e619640ad835324e6118474d549fa856481c8008824a85b2bdc2f38b5aa40f280c68f94d51e2221ca840c42516753c462128f1097372e6c24686ff210214c42708db10b52133c39e85cd0e46260ca668257292a37941018a9328564d94a0f949ea1031bfca6084e10e461cf48bf8983285650b49039349152640044118a03141228045f88bcd26760cac2128ee31e5e266c2dd9080a9ab2cec5c49083171d3c467888b30a9a7533ca68cb391af22da2a67c8232002280c5008d1f179a5344a678c27167553466138b30a99f309c788cf1116695336903812d285a2ce2a60c48d0dfe510e391873d22fe2e64a158823140628246838d1f18da330c5f89443298200b4528940514b15306a608ad715922a445bc8b5321ae2d82a60cad115322d945ab90d7170551fea608b30a7ef509c5e24b9b891a1bfc8bf84e109ca1c8c39e8983285623d4a16920728fe4fdc30e8b9b1b614fde9a493f6a8ff4004a2c8a0914022fc45e6933b084a33cc84053f7891a12b46dd947f0822186c1b9938327ee0d4c071931f02b12b7e5a68adf16d5532e59d841b169953263e18e3aa98f2cd420d8b46a8572ce4212942aa98b083c59354c38c8636c25cdc5a9173523d659d8b9516222d341c2841711e92e6e4c194bf143226ec68394c316fe2e6c41154c395ae1b145c68b0b04064cd4911547f973201f4a3f8b7f16a62d84a1894a680fb2e347ad807d16ad51fe3b58ad717d22824a3f88231671530620b8b42a97f114442b8f4f1eb552f6a5e87b90f6e2e0aa5ecb850f862e2aa00c3a106a50ba617482e3059146fe4df91bf16a62d6c5ac8e0716ad46fe4df94012712529c5c691bf172151865bf8b8d0d365182a5dc37b163952e63308b64a81b503450150efa1de2d82446cb6b164e223457c40179096005aa5bd4a726a1436e09690daa96b2ce476a8b24a95f337459e548b870a2a5a0a7d4af2916214a00bc14f002d52ce5ae857716d552c6a318656a8db51b45ab54af9daa52b65918ee1164152ae78b8bc4a8db47845aa5463833a067c1ab5453965a041c57253f184ae4fc200bc017082a1384267871d0e5e51b29e2cb2b156e2c5a6eac3991ba9005e4238016a10b1b9c59649fb93f6278484289fca76333cc5965085804a2a6c6c84c7f87b60f5458a48f596762e245ca8c7f162111465988cdd1685113e12b8352802f053c00b444d85e24f1200bc017210a4a5432185a90a62187420a848d0dfe113424e873f0e4e113c21983a104ae29dc1ac821f11e9113e0968b3516622cec3b59468889b113c00b84cf210a16942e692950b52105424e845128a25214395812d086610dc99281c50382113406486fd043e011a228d08509be005c29884cf0b4a173437f8643089e16a420a87230e7a260ca15942d0866481c12b8437012a1f842288352a40f2a3c0968b3516622cec59c94870ed64ec2227c017210a137c26785a50b9a4a54321861d091a139422787390e4e514a227c2e905da0bc4049843329561bfc20a94a50e46481c228942b2852113c22b8bf5120a))) (q (q (ReplayFast.packedGroup 6 0x55de31e863b1bcd55d62fe8baeaae71a8c37142ffa97a556417f5571870a2c343b48b0aaadf14fc2a489eb138e3192aacd4bd17890bfe5998b3715fa0bfc59a44d78baa135c2e7551d86f62c5aa34c0f328d1545e1ed8325078149a635292689f6f08ec7db4beb97d60d12a25c38515f92a5e70e8a031412341c6618bf126762a5c5908b1f1e722bea54bca9728962e0a54bd083152d512e212944aa99b21cc43792390f725502a63d4230821530632c9564a93f52f443854778e2a1d4aa34d2950b61510e25d848a88830e7c2204f9f80323e7a8c9c3eb23254ff61f58856a2ff1f344b34f1192ce247c1844bf9988228b24dfcb8916222e545a68b27072e4ff232bc38527f9005e03e8727002d05cea0f956080fb210c5fc944300fa45fc39c8847257101f603e944302e62fe430e848d0dfe211c425917f0cae51c4a2d951710a63c44a34465780fa05cc29894430e7a211c4c18bf922fe212c24686ff0cae53344df820328c551ce5a583e51649511e59a8b331bfa2ca2a21c84b093e5472a10c23d16014bfe5908dcb168d4ae6a10841080fb127403e5207969a2e246fe8b8ea3971dac5a14ffb809201142e94653976e495a242ccc7104505ce03e80210046121c00b884710862fe430d884b0e72127c39f872722fe194ca248ffb02e6024c2424ffba8e6507a0b9c173288e4bfc03692b89d370e841a84485890a008ca3b841097f3211c00b8bf90cb21c9c2084bf98e72005a51dd55910dd005e03e848d0dfe005c42388431476127c24e917f046128ee03e80171086211c425848d0dfe1cbc24e944289cb2ce4a0791ca89c32e3c5a38af316423d6ca638fd4802f210c42580170cb2211ca3d4017908e212c32c807d0e46541c37f848d108e127c391873d17f2127424d84df09ca138432c8485002e095ca6085d114762fe432c949f1ff6481c09d81e11d3522464488ae89477196437f8a3b0e461cf45fc839f293d541ea83886eaadb107c58a556b962e083c5805569820e1202ab3c49b00e5559643995571c6e48e2ab1c41f169555866818b42aabf1964aad555d87020e1457f48118aa61584408555b90e621bcaa095598f86555e6818b46aaab2c8c5b38b592a7e2f8457a55539f422c2aaa8c24705e5553e58487c3161555365e68480aa97107c5a352c3804a4b0c43755498aba158437e55478536080260cc3231831531658c8f170dcd4e26a628b10846308c49c455458f6e2e4aaa1d23910e1550620f8b44aa7f52645ac553d8e2a1d52a9dc3e51f3501f6425807ca8532d0c20f9428aa730fd46f2553796861dac5a3553594122fc463255338c662d5a118cb991e8e08c4411869b140631b420055318bca54be3198d90aa5b1b9c5b249bfa7122e643629365137e2d6c3198b94a7132e645c08b6128624e22a91cebb17bd54165b18b3f1bfa2d92a2ecb55167a37f45ab407d908601f253bd47f285101f603e872700fa1ce453b4fe5812e3f9253bd51d00fa1cfca2495232a0a129403e873f2a3a0e8412b8a7728ba16a494a8359043e54ae0478091011a4a0aa2ed5232a0a129412b807d0742138400b85ad269203cc039835105760af4234945d03c554a65c495279726096c5a6552593862cc2a91c847297a42147f4865922fd548655b8b1caa0b01f4a8e87270e7e1ce437f884728b65354a5e950510a62f14a7d55059432271ca82551f8cb251eaa8ec73300f93b2e7658ee0944b2c7c57d8a251629525ea4b85cea96f4e745aa54b1a9a62daaa4cc63317254e763198b8880fb210c03e4ba398da394203ec07d0e3a01f43978ba29d9f17342578c6497472e8c5c38b910f722f1459c4ba397463b3c03e517396762e245c991e716993b3e27085310c3a1b2c24686ff099e12a439b939d29625114767865929313b3e2e980fd1de6406470e8a031402330c5e68b9b22e62bf47678b32a2e73b548b9539daa2e52dca8f939d2a3a52540658b991046280c63685a32a2b2d548578b58a73b4e74a8a551f9656529c5965515904a0e5ca8a551d967a529c59f54b7a96e4f127abc23d1ead546e42b8c7f1626372c594551998fe539c589551796ba529c5b555159606498458055139ce243e44375511955e1ba2a87cab72a1b38ec58a4ba380fa1cbc5d1550b820e3cba54bcb35152e2c2aa84cb35171e2d1c58591b915e510065c78b6508022d5aa83c873298e1f0ca7c4ba3908e2e8c03e4ccb8ed21fc25d1c71d297a2e8c665917e97471c74a15871d0e6e52f437f8ba3104628245f89505978a4ceaa81cb37156e2c8aa80cb35156e2c82a7fc0c7008953f6a0e938aa9f72cec3198b2aa9f32ccca7bc41b168953d60e381bf0c3553cea5e86e6a10b537471d9084a9e3107c9894a9786560e1454b5499825a526443754ef8cc22cb287cd0f9169153b659e8b4d08022cfaa75c3c1035a059a157c7f7055e1fba517cae9160228bc59e54e9878e0f0c16a8294a9cf0f9459454e1987a28e297ac19b25e9534e3198b4e80fb210c03e54cfa6ca1b043bc8213a77e084aa52c109157d47fe8ff8824a937030c0225485882e2cf2a3dc873084a2cd471b8b3680fb211c03e5461873a0d524fdcb5313f62d72a08cbc5166150364379403a7161ee49d1cee3166d4e2e7718b32a50700646d180ab00364a0a99ac37b068549ce5b58d0117113ff610c820083cb) (ReplayFast.packedGroup 6 0x1bfc5c295ed1bee28247998bf11d754f9e9ee95e327ce3792799cb850d322e4c54e8a5d15aa047c37f8a031416347c66192d3135a3a3c9ee95ed0bca574479951dd970a211c8ee53cb848e4f2aa93c37b164531261bd882c8cf30e1c57a430181a20bfca3886ff189219e45be8b7916861ee443787b917022a445648a511b1a280c5048cc31e0e0c044388421236a567233cc6ff0cf22e145c48b452a4e36343ba8a0319864114429886f259221cc31b86390f82108c51655279712295454a8acd1b1a1dd45018a0919863c1c82288530d0218dc3f787c12b3919e6a9386ff13862b5452e8a9d169256bc591838d104a280c5048d072b5a330c9698bf1216634b48228fc31d7619e2ad7c6ff1b1a270c54e8a5d15aa1a6437f8a032b5a347cad78e8f2aea2bd2624c2ff01a251c462495f3970a2de45c48b55273a17946c84c498dfe31245288ac915222df45c08b4316a650c43dc8e87140628246618f0710a60c04438886f0ef61084ace4c498dfe57b4a9389c315aa297454e8b490bca37dc50195ad1a5a3122acfcd3b1725312668f8c4919861a64437887321f21ee43e68ad517265744acf55f1832a065c1a955ef95ca2b9c66e8af8abdb2d644e18b5cabd72d9c4e18b6aabd302d406f55e78afa0372af2c87f10d611cc0f08d1cabc717f49a4407da43e01f2199d0a106662f5a482c4af1a910a6e14d821f1209437e0e490deabc30c9447d44098f46102443550b59a3e348485a899aabbf007c07b55dd873a088c13e40d18e7a0342aedc33b22d957661e7838d0889575e596832516315756051809f0d2d574e362851f0f0906160c287e8aba31e046cc82b110a9412e8258b12ab9f0824a7455cd8676167a786ce6b1e19389e2d1859b01b6389a3c7c32319290a763c7829ca2ff199433391b31e1a379c8bf8870ab970ff454155c990a62e5ca7d55c7a476379aae2cb3319ba2d12a57d4af1655548e7e19522ab8718cc503542baa8221c214ec3fd062e0a7411182c881a3034442588472855069e0d38692ab830e547144a218ed61a6479c89c51a3e330c3c58ad72b263d3c249863d144156fe0358692846f108411b4e4380c22f744bc8e42ab7b1f2c25986e29c872eec2b58e42ab73257c3c095b8ab771dfcac995b9976e3842adbc95f176e4112adac04d04d156ce2f58aa8ab6317ac57355af94a6398c2f58a03141621bc31c8637198626b43e587cd208a4d52ad6ca031412330c9698bf1208a3aecace55ab813e02842244d2b803234aaad4c53d0dc5569e34a95a592ea15aaad1c849288946c631e91b081a3211c06855a18bca2af2acfccc325a608da88bca0b135a280c68f81d90bd64ee434b8517252d0b3e88b8871059e0b6413152ab92ea4aaa799c6650cce1794319896722ce215c4ba8f32ab3b19943338bbb17ba566e31c83e910ad08ee11d87cd2759566629086c0ab2f08f41335393941a22945018cc307d24e4c42b52d39986347c3bf92d3252d5636020803f0dd1537e3e68e0ca6df0bf49b753858a3e214a54bc3ed2709034617f87e30dfe260c54b94df16f62c2c068958d2b2e210cacc8b8eab2f2c2c37f9596ab332e0c43787cd1a5a296454c8ad11406282c6838d1f198626b44af8e8f2aea2bcc2f58f6f26aa4d6631b93589d1f1bfc2468e8f00f956365858b8316f6260c421959716ae2e3c439886f0f9a34b452c8a9915a20cd45018a0b1a0e347c66189ad12be564c11b92058bca38443198f6f231e4b9442b4237a70e19e2068d4df17060bfc5bd898310861bfc11b80d1140508deacb8b0a81a32e3c58586ff01a20e1432c866116ca28245f88b0b046e2c2c37f85ef14022f345048bf1047a1ba41b784af01fa174a11bc6ff10da36b2068c3851a3e2d5c5048bf11d76336c4af8c6d14b22a6456887e301a2563467e86672b320214103823712464812ac6cd1f12be5632068cd1f16ae28245f88ebb14022f344af8c6d14b22a64568958d19fa0342ac9c4950efe1b02068c23d266e0dbc0d980d0ab1b2d5c52c8a9915a221b4ac654df952e0bfc37f94df16122de4ac9959f2b3a566aacfc6ff1406565aaceca55152a2b3419a8d1f1986495c56b8f4f1c2a083428e818b1132251c6f3886f10e61f1c949904f08460fbaac9cb790dfe1814acb8a032b26566e4218b88ab33199c0685597870a2092ac9ca55152a2b3468f8cc30e2a495c56b8f4f1c2a0ac428e818b00c2379c4b995891802199c94955898a8a4baaa6fca970dfe1f0cac494df10de210cac955958cc22c0aac9caad146a2c44ac9882506e64ea44e28df506ba4782ac9ca031412347c6618bf124ae2b5c7a78e1518ca3aec8f082b10a3a062c91b54df870a537a86cd0d908fa12d427c896d12c94ea668f8cc32751537e3e194de88ff15242dc847f0969562617f8b070f86260c37f8385104a28245f89588ab230fec4354a9790862a5aac7c32313352a5e17f8a9717122e04588947d164e0e44a6f4a978dfe2a5aac6c82514122fc45018c6d10de1b8c8ba88710a9206d40684a9790962a5aac5c20f24ad56266d68b0685ff212c42382ff2855561e25d8048a63701c498d42ff8e5e1cdc425884705fd56161cb839915c1560e59987c31669560607585b0aaff2cac71d8b3caa1b54345895447a97a511aabecbc5166d511e5e29446aaf738ecabcc661167d)) (q (ReplayFast.packedGroup 6 0x58cc9ff96392c8107c619281f0994f3a741928ca69d3b412458c4c1586e61814b1e8c1516762ca4a8d83e51432261445e8a3315ca0ebc7798e9d06813056b1e8373025a0ebcaf68699182958f659593c5075e58f2b20d631165558fea8d94919a9e28ca946cb4d29965242653cca716d6508c5a6928d15f1329ea8d8a1912f615dc6538b3ea75b2ccc5c48b4529f22bc4ae2803722ed30562128c1515f22d345e88b26982b1094779951b18fe28645098a1f117a25ec49e88a50afa47847dc887107820f0c72b93ad0f9a0a948708c14ac7b2d745748b3d162e546c01b919aac772d74a428b0115d22cf41fe8d09237158e6b1c8b6b1dd7508c57c8b4d06563baab1cc4252c6a39c466e8661143e2bac452963786fe45dab1acd79167d58ce5968d63165158c65a7962f9ae62cf2b12c5350a5a2052b0fcef3278a04b4a1a8b13290e31cc57248a796d642047798a65154a2b745c08b1128462c9c34c8377114d50f65ac9239287957b65a18b31163a2d4c577841b17a155660968b32aa4347ac2cd44d79086135c5999625108e556226bc07d0e66135aa3ac735156d135e03e873f2c4a135c9fbd503288a54944e195209c730bb41294a778f722e4a4f3c7b916f91b8e59d8b5d15f22d3459394cb17a11866af68af889af01f439984d700fa58942fd86ff108e1ea400b85ab0b5e03ac53b83a129aa190453b8257252a260c30c83510406087ca95848b095e12ec4f394bd0dc6271468f8cf5282129de53b94bd2a52270cabe4a21803651d226bc07d0e6601f439f8a21170258945c9962f0f722cec03e8b110bea135c2e680fd095e38e44e6893b2c3d2886b1295251442211c9fb4a2180fa1cfcb1288470dfe270c5c58a5d153a2b545ac8a21161958beb12962f25534aa45c9562fac4a58a6b149525aa4a2cdab16cb7d16f622745b05629ac5258aea0f8ee2ac53270cb13d41b1dc5589639c807cac4725fc4be562183f6011a8f4d1e91605587e11e8370a2ff45fc8c74bb79c622edc7f3561d8406495ab0dcb3d1656585471d5619884a2caab0bc7c316c958563e18b56ac27176c5ac561186ee2c92b07c10707060db28eec0db23b93ad63198eb4a79f0cac1ea9373082e4f3ab06c2290da9582e5c28b491eae2c32b04c1d915e5581e1c08b46ac0b06440394c15982a059aaccc51d2b313fbe3508feeac072ad4971503594a22b245be8b31206a2d0ab00c1bb038a0562affc45110a6215c73a877507aa2d22afec39d089d57ee5c28b79296e3a32afcc39d06a557dea1d95d0abeb0c5423455f396762d745b58577065623eaaf6cb5d16d6494459343fd9656508480a429b87fa0a6aae8c32b133556be5a78e3116d50d96374836511f556b6a998b8eaaeb52fca7d94312a661dac9b98e311679548e1d48470a8d331fc42a53ad9826395a9aac06d28d149ce5b594b1167e487e66e8b2ca40b044402242cd97e23c1c3de93ad059a1fc28a2c7bd0fce45145dd51dd81a62b2a891c66705b2226c4b4847f06c30d844cd48dd90362372864c6310b452a7e2f58ae293cf506c20844b7913a2c621ebccfd07ad0c0632c951285ff2f1467c8b2880fb210c03e42439986215419b89e681a3487c94a407d85fe01f40688b7d16f21ee4425941080fb034417f94710dfe090c8ee807d0602208c25b85df2bd512de2ef8b628603280c5009273198633fc4e18775159a295458f941d16c621bc43992c910a63f0c91d85df0f8218dc6f38a2d1eee06c42e185c70b0212da03ec2430602034417f94710e821bfc1ce90c910462e6454f95e301e255d403e9294a1930bfc06886ff28e2090c8ee8a03198649cc4e1920522464322954d4231a7521de1b38876a40b270c3ba95f310a61874af151dd95aa297454e8b93170a506c5b386990bbe208c5018a091416341c66192d317e226b47b795d12b7a3aec9aa4f338bd62be2747c5eb15e1090e17f80d10e8251c41808e8f1e661bfc12192a913864772121d205154a2b745c48b270d321ee4332866706f60c8c9f988250486280c5048c5517e2309450b94cf88fe266a902c9c3163e1994333837b104a3b3450186370c72330c91d937d14593cce5918b8517261bfc79990c9908e1042799ca9d14ba2b54332866706f620945018a0919864b4c5f8923b2a453a3e37f839d1e663a3c86493e7240a4aa669d8b88a40b17bc4e1877515e217ac4118d911406187466185ad0b56215407984a5079a2a0e5418072a1933a3c69d95f29d1f1bfc56a8a5d153a2e4c5c286991d1e2bd42f58a53140628245058d0719864b4c5f889ad1ede574475d8d2d1c853a3e21c86ff10de3a3c6fb8b592a72500a747cb850d322a7452e8ad5066a280c5058d071a3e330c96989ad1d1e48149ee8b589e671bfc79992a92192448e5c48af10eea199433385eb104636445018a090d0218dc31c8cc31e0e1fe43f7885505a20ab451650c9873a0cd42da82550dfe1a643dc89c314ca2a9456e8af90cca199c2f588231406282468f8c6d1e0e2fc474790c9142e35145e2912316762d742f795cb252a16aa891c5eb0d320e1c7d782432246315402d8c25299e124c25a52a995aa297454e8b93170a2bd434c86650cce17ac5298a031412282c66192d317e226b4ae88ebb12ce25d46f3856b0c724aa2799c43927ce57cc79987b913862f144258b3a9e67) (q (ReplayFast.packedGroup 6 0x22041d5831b193219f40e48e68860358cc180869910860cd4b20812d0e7606f419a95ed1e924a3261dc4e50cb230ec54a8b5514aa2d8c59985d90aee0c9481e897b12fa269c50c8c752a1a210c9ce918f171130ee27286592c0658c461d92a99a762d9a61dd6312ca65914b18884318764aa2b22d6310cb234ec5ac5631908619649508b2d165653ec5f08ae52c5f0eb43009286987715dc65941bd8c02014439f90110cfa071c0de8c3aac074acc27255dd90f61cecb1855898a5e15d23dec315044a329a272c18f16b62ce45c38b6917325624272843910862a845308b950c660f6c35286a30d3215dc42b8a19143a26144d68e8b2a1a452c5eb88ed12b21ef428b8498ab13063c80ecb5b203a2ce26a9c5731aa5543606d86350b39538e06d859ca03b2da42bb8cb3203913960c784e4a63b15e498e4243805a090a535c5d914d553661f2962ea1af176486b48b18f9222c2994d1ab2651079602881e497c70c8c5f151d9880a47625ecc70917b14f861d193e0a72b15e49ca518fa082463a455c38b11554c76015931ca4c733949314e43a082390a535c37914d541463e39050a1af334c86b42f9a3a20be2997c5df265d07962fe81e4a62302849884f75a61e3dd28d1c38123450b3638082cca87728f4b014f1181423c42941c01d250550be3818eba996f18d465b526b8bb249aa9d6c33517a508fe352823e84771c1411d47c58d421f12773c61f1dcd3a461928e909c330c8c70c5301862a5772975c32529c5491629a92449ccb0e44732527d88725362204c87f081145fe28895889f2f0cd4a174d398a224baa243c4872601018e163806299670c94319927d1da9329e1d48d388f7b15dc6ee868f0d2e198c0ed444b813e0284225423f8f7a08fc3724bd1816253a20c7c843031d219e4338fcf002524d69ff943b16ce2bd4a0d8e5889c32d1c59f86611f422d120f8c935169d063e65384d7031e0dcc0f883a10756556427088350b9e173444080fd095e3cfca81812d0f722bf411e87091f2d13862fa8ca683e3211ca6a818f108e07c41d283a706e613848bf818e89c359142708b291bfa2cd2270cbd10c6600dc2704bd1884a515201bccdd006e46420f8cca70bea063c42381f116762d745a68b27288a532c5e841f1831e329c65985cf01fa18140f883af1e7e04b4a7d8ec5165107c69d681f10bce138457253ad9656291455e8a85167a2c5cb0c93ac831f329c7ee818eaa0f58ec113828705060c3c12954c99eae2c42270cae729922bca0f8c1f10c66546c50c8a1b1426287450f898513ae26b44528cd314da541c27086670d421f0ca869657165228cc572565790e238ecaf0842715722a042bd8bbb12da44d4b26c2911bfd329e653964d194e500a717c5831c5d58ee1109306994f135c6538c2d2c7559568a086e6aca7340459b5651a96e2bc476a8d4f24a1593ea6d8af2ac9b2d8cb248b2cac8f2d545ac961918bd2f8e06c837917c558eeb1d96472c97500c5965647ac76591c5b19649a15e2d9ab23d63b28071984a0186e69e9718047a5563b994e063c26b8f512c7653f27a8cef30f121b3c36882031ea2591c0968ae5165653eca1a8b1306f231cab23c88121820c6cb21c4dd102958eeb1d8b2d29b62cd2b1dc18f2c6e329a7a8c6011ea158de09688811fbd5366615837f15c5329e56f8ca729b158d60718352ac630ebc41b4ca7ac66135c65396310c024fdab18d6412b8a18ccb1a962999ba287c4528e4c994f58cc0969629110e35acb1895c50c66546c6538a19143e205c4c288a51bba395ab14c18f09ae04b47a486012c713d269ff96310c6658a46538789102e1b3c2468f48ac5318cc65386a129ad57165738d7315d551261d3894ca267080c8994f499e92546aa1ec3af129945dea428b3d15d20dfc5a78b3d15d245dc6848e1aa7ef0e9c41d53ad86560dd4b214e1b86560dfc70d4e9d9cf642ca615c37506f22b9a453cb3d290a58da0f8cb3316aa2d1458f81f115e1063e0c788a718563a748bfccb329b13a7661595291856549474e93f7075e50f44e195ec9d3b0dcc1d283a722fe58ea615c3a107565122453c8a709ae31aca7e4c15864a3ad2453c18f18564aa4b14818f831e229c74e8c1519670dcc5c494b729f257149d68cc30bf20e9c7798c94982b30546594bd197a20ebc57c4cb3908e535260ace9d114e063cb238cb30c66546c50c8e7b06e617d42e780fd182a3cbc589564786e60e941d3964522fe2ca467c88472b0545fe319917f19ba286450f8e7b114a46447ab8ae0a2ff10943198b4314822ae45408ae715fe1a642f395b90e0a08f4add9015126624e466189ad236645fab22d63b16553a76453818f1d3a5362824c97b21653a7656f96452c8218cc74e812d20923cfa74ec3af1d3959161b983a5074e3a74a7d86332c75590e8598e7b1c3158be1c580d913932724859561f8656266c4998adaac370dd464a4cb3908e586a453c4d718d6229a615c4d718d5229e0c78adf031e229ca7d94b10c6658ba453c18f09ae20ec3008e9c831f135c440818f18560dcc1d583ad2ab232cc9e288a70c66587a615c4d71855063e26b8c2c818b03140c780f6ac7b17e4b1cc3af10752fb640d8bed06a54126b208a3d156a2cb459d943516622ca42ec86612a3621bc6798a190f9a108c4c28d6f247a452c55f85c09d3b) (ReplayFast.packedGroup 6 0x4b9e19586b2915f2e145c48f8b17051ed65fe822500e5198e33192e68a772d5c5aa8abd148a2d645d28bab0ed21ed45018a0919861c547838bf11dc2505c7f787f10fde55cc31b8639055a14ec45753d79c1e4f5aadac3032b695c7638d9694ae372cdc7438b32ae3318cc2bb8a031402282c6838c6d19fe26b47b78e4521fe47f48e4868f0d2214f4b8c501d8aee280c500899b19fe1a9487f901d23f957deafb8b36ae33069409088f2ae2f18cca8d55e19652578458a5715965645de8bb8b5cabe757cc5004d5f879e357ab67c72b2d9d5c4e18c880cae2304dc554570fa5e211bab86d33310495c2e15e880eae1324cc240530380a24c0a912c5fd24495c1e0288280ae0b1c8c03e501ba036209ab81c7230ded5c0655891cd15595bfe3888b0cadfb2e046a58b88aad32dac57c8b27072655a2b7dcf97173e2c929b6c73726d95be61bd838715c50c061808b42adef1c74b484d7f875235fa63bcc7710495bd65c98b2307b62cdab79c1d12015301e44a8c071a715106a2d8d1f1986214ca2056f18a3a145c34756ef971e1a6c5c056ed897a122ab75cb230e1a2c7222dc45b08c22fd2b74ce2f1335468e5c291a316655b9e4b391b6adcb0c5c11182869cab159472a56e397063d3c5bc56e181e20d62b6fc317050e0b1440756dd874649028d1ca55159a2d148d18b88adb72e045938aab16215b669c18826adaf2e4c3868b8085930c54234826d05913c3e0ef8f0eadab2e345bf876b17295b4e1f291feada312f427356cf84961bda947c1d7088d06f61f281bca0b30f94947832306ea41626e2c5ff2c912ebe00c801d008503463878dc4802f17fc9a480f1074e03442ff83a7175e005c41d4fab9432330c6b78fab20053ec61ea8fb112655b362fd8ca09a130dac68493c886032bbc598830116c159b62fd966c98671ccc619506b965a2caca1a906b15c95a7eb4f8b3cad971d94367945aad93405459b56c7874e43dab62cb652b5a35a2517ca2f16b15b0e6da801aad83107c5a656bf8aba158437956bd85ca0b8437a42eb85ce0bac37a489191222d3a19dc9bb0d8e0cec4bd56bb8de2203ab5ccb5d2d6f17645b5455fad2a022c2af86f4ad6b0bc43ef56b3acc22daab58c04700921be2b57c87d19ad5ab600e801b2d155aae1918b1cad531be437982ef0fbd5a9e5ac87b716ad5a965a98b61283e43fab4ac6f919c61bca2abc55b0aae1bcab38d69515f129ceb388a72ad471a843aa4a7394e62d12b50d67116995a7e59f8ae72d3b15dc83551cbaa96107c8e5569b820e2b9ab4ccb3116662cdc4e18b3aad2f5a44367852900e540f681e8b629b930c8c6e4569595e22bd44e18aee9fdb3fb45a2569380d6111ab48c6d3058a1b3a0dec32306ea59aa0c7c1bd1096063c32c8f4927225032b0ad61516a95a3e52c8a9915a22f7ab46ca5115222b245ef568b809201142ea5689964e0c8c593890b15f13e061d588811f015a1e12982849e93212c7a455ef8c663a0caf754c9967653245a656858e7658f2b3ec6332cf95a0e40a880b05ca0c72a48c63329215a063b58b20acff215c42a95ad0ed650c2188c311050959f697f8e312cfa2d0aa48d4911b9559f64298dcb25fe1dac58e54d986465362b3dc79f0d9d59e627784ed0a5615d2b05d60b166d44c61d39130acef0dac79794e4abf757ec5c45675967a0dfc57440fb833a03eab01c5e72c0522ae2f388aa9ca71d9c729567386ea0df457d5671883e527a416c375105959be2fa966d8e7e20d2b35d05910ad59a68f58ddcaccf11fc68650d7931e35bc6368cc321ad28ae4fd85d916f22e145c494b70eea28ac722566593ce1b9a535c3230aee41ac4c789971a42238c535494d875a25324aac41f1f76340c5dd959d17ba287c0eb83e912a90b2e4c2897b0b360cbc19682caacc7507468156619ac62d326b4c5771ad1597e2b98814acbb01bc03687aeacb715dc3198edaacb301b41148bfcacaf1e747bd56558e6a0e94920530da45e4c341a9822901da01cab29cdb90ae955ce2589572aca322a46f3804d041609a2b25c32312f559261d78a4eac8b075434856398cc25332b18c41f28a1580e4c288df117a22aa79dcb1f163a3cec59355eb8c02534639f9638837b207c42581bca94b340c59f54039632358c58a50498646107c1ba904899631ce465852a981524a366b193bca35b2d3c6b18b3ca07b57ac5b0501d821652927f6ca7316853d462eb8ca0837b06f4a6848898c6631b466188891d1539a639b92409c3f089cb1d8c99850e0a0c1708252860307641bf8e1b1c3e46b20dec18f0cb24e2c0de818f0cb2500c95441bd837a3d2464c8e690d320c047608b309cd3063c5898b191cd2595264cc18f0cb24e2c7a88c992c963264b2494031933063c1808ec119313cae26e86ce99332cb459585d9286a451c55a8a3d14fa196459887392c5e1b9c7b68c9915ca1f3462a8afd020e396411e87051e56263c2588fec9ea3063c32c8b131cd234ec5914f49a566063a730cbd915fd30ee1d28c8891ef31b4661899b1cc22fb2272ce4d15d50c06950818e837b06f45c383010d4223da180d01d037b139461d884306022d8c5aa8b33066a2e24aac81bd2ca10c0632c83350d321a8418088431e922cc459a886f0f722cdc3968f509e930c047a4865925520c04a018f49866a39a639c812d1933))))) (q (q (q (ReplayFast.packedGroup 6 0x193c203886108d908c60e281410dfe03f4a7a8537046221143cb901728f536c60e28141019636c4a4d849b27d613a26d8c1c502821cfc39b873d0dfe03f46be8b991b6213a42b28e0f0a5a53d46dd8823140628046368cff2d162d3c2ca8b50ad17529cba0859c9b772d6c5ba8b690b2a3b4c7734db18046071407e8dbb1b6253d437f8d7d0461529e2bc857716bd4f7e7c68d909afb086c203940884632e6444189fb28e211b46fb83cd2e8504760a280c70752014408e80950226077ca838dd90462008c6be4231823a031c1d481df142a526c028814501da08c42768489012a044c9a18c99044601cc29694f5038a0d3c6b28dd92a0e03f465094a71b13211480b884128f504760a280c701fa0ea40288d89142a4f7cba281e119425a2c72584bf0aa20474278801f1b4a32641298223050a01cc18d84a5294d5a2e06393df028a0ea4028830f194e0a1410d973b022212ec2e5968a9b13051406383a900a203c407180ed02763624a4d823109da12ec08e4d898046086cb1d8d890036047425f8d748463526c24d825700e60c54b9f4145818e0ea4028872b2e9e051472584c127be13bc07185551a7e04720a2c72b075201449f480c7021e07140ef808d142a12f407684ef09da14ac0a0c2572bea01ca063c3a900a208c439593e9018e0254ba5974d04ad031e02883a904621cacba78141028a17dc2fe86011c96130406382572ea240241ac575184ae1cacba78e4b09824fc408e80211b4a12b423984eb0ae2220a063c2310e5601440638d8aae9f092c1878284ae9b043cb9b808cae970504118872b075201449f4814506b25cf4725810f038a023423484bd201309ac37c4d8b898215b427540c7828208c49f8872b075201449f481450bee17f4300849b0a6614c40229739018e36941a98dbb0e56175c1e683f51b160a14125843708e2220c9e190089b1703f418d830f1b16392cb5f861aa7e34fc42538ef09b175d0c6c58b8117264cb45ca4d8b9f1a362c50c8d6f2e8e5d246c88b750b2a2da2ba4cb730b2a2d9aba3cb6d0b2a2d82ba1ca031402330c67f8d8b16d616545bb4d8b9f1a215a118c05107520504ba285f70bfa180407e82311b160d641e684072e855d1639b9506ae872e7481e89fb28e249845018a01198633fc93f80669b170ea407e8601028217f42fb8231044e3694a534231828a0ea4028831b0e7a349c65381fb2e7e095c11385f70bfa050430080fd075201446d294a70e7a15cc6c58230a94f2e7481e89fb28e249845008cff1eb108c610d822709d612342998da504620c6c407828505de094a118cb9d207a27eca388231294e211cba0cf8d0c3e2ddab9fd6872e7b025c049830f050a022c23453df8752014450a84ef09da07842958f4b84ae4f7c0394d8b875201447a58111097e12ec08980451b16392a7a5c3a900a23d2c1428ca703f65cee129809701265cea7a5c4af01fa5cfc2338f4b2e795cfe07e8e492e7b0c6c1d48da52dba2e74a38903d1d4627ec6f2845d1bb15cee264802102395ce608781df0d195cde25e93ec88330bdc20c9164ae6b0e4c19480cd06892f56059818717a90b96b2186cf05ca13744055643ac861b3a76dc61f1db537ce1f283031be6111264ec3e5083e372c8598c9d143d5cce1c5841f1d3a2b6a17dc57f05f55cc659c8e9116495cbe11986f6ae571c7cb6e5725967e176c59e571f9a062d225f3cb4315ce0cac5f3571b98560da2b71c37f15ed5ab611486d0944300745105577a4962ac2ab9c16729d155c638f924a93f3007400c801b13f154be57f839b15cd37363bd8dccaa4708843684ceb99d60da2a56c1df2a4552663948e48a6c72cf45a38b2916861a6cb924be7967e2d1ca4c8be69e4b3c949b154998d36494a994cb5d16b236445a952cf8e321bca8efc5eb0bca2ba28dfc113220546ae59b8b31167653ec6c84d8f80325ab267ad1ab2aee4ca242ecb3b166254bc59b465f83fe093a29dcb3d162e465c57442cd994e07ec12941cf973214ecb8d857710ba073c5c28d8f29322b545c58a9d14ba1a84195865f2e5e3aa4a9087652e5655c20e7cb9910ba0b340e78cf517063a1c4448a0299eb2e647c58a191a0e209c7438373070a0e1c5848e1f15e12176ab98b888cbf2e2c591837b23bd073e3f181cf104e5c7c41141cf8c661f8c2bb8a031402282c6368cc319fe26b466992cf115e52b454b91a910a607d4aea80d30e0e0dec191877b25ba073c45942cd8c661f8c2bb945b173a208c8df8a031412280468f8c6d198633fc9678f8b2dc6217432f8b7b030e198c1668cf5092a0ac4b47572f8656209c96d8a0314021a9c3548cc3179a33fc42b88532366198c1ee87712e4d477e3198577104e31f45018a01141600ac6618cff135a52b442981f52baa0c8c88580db0ee21dcc96d88b30d4e477ab94c37b2e515c9e4598de711265c9c084922aae5b059c1e3572b891a57de11386d68a7714ec5ae4d8f93062e74afb8d8e8cbf12cc32f572986464b6a0fac041007a07d4544572792ce2f5c084866e8cbf197c87f56ff808200f47518a88a3f33f8c5c896ff16f93f8e7f191f9161d5c965a6832b1d6a2cfaaf9c0212be55c8e5aa8b3d16a61c0c6c657218bca2caab8dcb2b16762cd459b971b198a3e2ab8fc37b174d57ce25d91849c3f014470f5573971e2e4c35095f31755) (ReplayFast.packedGroup 6 0x280c5048a0118da2fc467f859d2a7e18cc3418b8114ee019c43b8d44839f08c41d4831b0e7a349c0238ca7004658820a2c10f018e17dc2fe86010bae0ea40e78233028a0c6c6934145973a27eca38903d0aee208c5018a0118da33fc2ce868321fd043e06385f70bfa18042eb83a900a2043c2579745028a0c6c6938233039f073c5b48b6304a62d820e7c1cf16b62e54a0786331ad1073e0e78b5316aa094e381889f18a635220e7c577039e15dc6c9898f18da1674a5b86330e062e020e7c823140628245008c6d17e233fc2ce96a51a9252da0a2cb9d13f651c481e8df70aee280c5008c6d19fe167487f86332845043e11881cf021e025c06385f70bfa18042eb83a900a25d140a24231808a0ea407681e10d19073e1d480512e8a014404980c70bee17f430085d7028b051408e814505ea0c6c5ce89fb28e240f46fb85771456280c504916d18da3c1c246859d09d654fc319856514ee1fda08ec3a900a20b34142410f818e17dc2fe86010bae0ea4028810f01c60064ba28f4b061e04740a2c73d00fa051208ec28519c604742b9880f0a6613aa08ec1450c0a212ca38903d108e073a087c051075204740638601021e08c403e804704a602246b6928284a7011402883a902a20c3cb9e834f194d08c606385f70bfa18042eb82310e6e1cf40a2423180a20ea408e80c70bee17f430085d7008e541c0a2404787520144b72804700e5043e02883a9023a031c2fb85fd0c02175c0a497451e96043c0a2873d008d05165ce81451046280c1298c6d2d164092087c5f70cfa17f4300805100fa011c9eb952b09364bdc98f40478752014418d85731a4e13ac24d8046818f01141d4805102ae2fd46bf80cb01e2038c0e681df018e043c21b811d08ce0ccc2698231031e01f425c44d3866610dc0228d7f03be01441d4815701e21cacb95974f003a35d2118c23109734d0c27696790a565b9403942318e6e1cf439f82308667011402883a902ae038c0878d7f03be10dc08e8467018e073407880cb17ea012425e84890972134c39f833289a701146bf80510752055c0718bf501e2031c087843703be04742338049097a122425c801d061e12bc065934319320a14a83822319c60b9c039852f0ae61d8c80b903d13f628ac2ec8fa12d8912e60c7807d263e385c9a144678ba612ec7fd4437821e01149cd8467021e01441d4804502ae038c0788d7f17ea10dc0c7807d09720c54039856d09fe13c4298931e8973119c02280510752055c078818f00fa038c5fa8285194e07ec023822309724fb4039446797ea014439584c109de15b4039845b84460c546534437812e01146bf81df0752014421b873f1ad6116c23394252d0d10de06380451afe073402883a902ae038c07880cb066610dca838230886f0ea4028831b0ae20a1465384ef03f612e4023423197322e74118433397321bfc39b873d046308c40a28823140628041298c6d19fe5a2c5a78b510b7e4f920a2cb9916b62dd45b493212d16196c945410f818e011402883a902ae03c4065810f202215742a986ff0e6e1cf4395873f00fa13a4246814484a7280c5058c6d135a5a2c3488f8d16b90516a3889fb0bca45b42bc8b7716de2db44e18b72821f01146bf81df00a20ea40ab80e30cfa0474ac380451afe077c087411d84364f2c00d410f8ba219f2063c051075201140ab80e301e22fd46be92cb080e35fc0ef80c7097200741878843021e349c17682d2821f011402883a902ae038c0788bf51afa4b2c25d8d88818f01441d4804502ae038c0788bf51afa4b2c20380c700e6088ca0440c7893613b4274873d1c1e122a022c0c7021e4f9c088811317ea0ccc6be8045097646140638145023a1cfc03e810f27ce2fd419981111afa011425d811300a219ec04b855304a613a4980956686670ccc269810f022604440638bf50752014421b830f05da09f4980821b00e6011424d84df8a06510a21bc849086d134e19980c7023a1cfc0a2810f0e6e4f9c089811100fa1cf437f83a900a21ea426f84d3091a260c4fd94711bee280c68f94411f1a46ba26fc0c717ea043c0a2811d0e7e01f402880230976137c274849b04ae01cc111930105d2094a5fac3a901da21860f08a1489bf137c24585230a9e142a199c10f0226044406383a900a20ccc26984bb09d24fac06383a910c228540f08f4a90c30ea4076813b0281134e022821b2796392c25f84e90ada095c1a84333821e044c088814507520144199813b03c2134c7258f4b0936011410d93ca89a7025c93880230936094c98080728667043c9f3811d0e6e123439f814500fa1cf437f80c70752285406580ed0282126ca4d81e913f651c4441846d0bca37dc1fa916d2356361450088170af215ec50c8b77151a2b145268b73066646da118c23116ba2e645a98b5b27be2d62087c0c7021e03c42d795e30a6257f2087c145023a1cfc03e873d0e6e1bfc06380fd075201440878bf5039a04ec5cc8da504622d3c5ad8b510b2a132672d882284632e641188b7516d24c8432d8ed90b2908c64118a031402330c67f97472e9208c45b58775194508c64118a0b135a280467f8a0318da3a8c2ca84af16ee3e347458f830d2d043e08e873f0e6e1cf40a280c70752014404a810f038a077c0e38a1501da36c426784d309921224118886110962114327486189ae)) (q (ReplayFast.packedGroup 6 0x30b442589ef018a28ac89894fb083239ec43b8633114e2cf44a783d519862a1e423967e90ef1c846168a2b16222d341be929e883327bc4a888a716ba2be45888b4d08322a945328add10ee3eec1e88cfd1a31229e31988a715d128ae5158a872d8e2baa543c721185a28ac6b18a8695bf2d4c7a78b56950f5b1c5734a2b9456212c4228721185a405c19a811f1a062d3459f8b412d3e16ce6b785b294571c846168a2b2d8e2a1c4218adf202e4ffc8118bf5965a2cac5948edb165d2b7e5738aa79ac62baa543c721185a5b1c54395c515c92a1e4f78cf316d6534c59f8b2d1cce00da515c9ef23d22444a1a8843296628ac08f838322ee15dc3198037167d28ae8d69435103615dc2be8ac115122cfc9398e3b1ce20df450c86650cce39ec8194a178cd243fa488c911294e2d3a507c7b305fd27be21294e490634054a29836e8b4f2db45bb876b16e1141e5538b5e8323107c5a040c58a0e4b3c39081912c76008c11090cf0ff63a4c41a87890f661e741188bfd074e518c3698c2d0b4e20c4062886f1393196430d90168b4f169c418d4a305fd141e25785070e42064411086d3099a20d2283c1910442433c3cd87650e4258ec1d3837317fa36d461688310ff641c411981ff0d56518c28380f30b59141e9a78507109605ac80b8cf11381141e9ff97150a0e109480a89331986384456f419183221c844344911a94e3dfa434c49f097a3bc44e4485d95d63a0c59f434b969a18a459e41918e425ac4b2a8191139220dc41a88692cb230b4b2b8073099a130426886d3069627bc00c93c10f6621740e28911210927beb5e8dae93934a6c967487795f22c445a695c116751bc680b8fe88a0f2cb45958e951675064643487212d625954b2c8c2d0322024c283816910ba071412786f50f661f4415089c12109141e390965910ed064639096b12cb2141c378819110ef1e7c7bd80728de31bd421a87d50031141e96787d32e39064639096b101ce01bc43d88692caa1bc40c883a7049e046c04b82eb019205b40b78507109a1e243b1419181ce0d4c0c880c92892046a434c7211b0621a443b84c32d2927061ff83ca90ef5954049824e90d31c84614485d82d2523a043c0870271200e39d8c688b330c8c2cc468d9d22539c54345b39432267c7718a411572188c2bf860f0c1a158e42988570a2a05f497245099de63fa432c8c0901fa16cca8d861d1862032c33e8563195e14222d9c5b3143114267798e5706860f941ed8b28818717c439f883b2c7a030c284467d92a239ec7f488c72ced16ce73d85628b330f3c698888e8adb2cdc5988a171665158e77996768abb071c4e04509acda21f42848841108a511a295c61d2645142639d887b2115045608385e10b29030e98c8c391cfa030c08a8e4f0cf640442b08275274d140e3cd8ef489ff083c3878775248d134e4408d1089731894b22449b96a6187c5b644899f1a2ddc30f8b5c88cf4a64353878288bb370c193878308b71aa44cd443787ca27221a7c4af1ab90b3693380f110d2004c25285b285932cb49e78b3e84a71224118c5570a1108be3de89ee839f210c80b4145897a127c27540c780e61e9c7bd404780a20ea4ba7804506364fbc653808903be011c03682c505760b0c11282c908e658040e285fd02a203e487180c70de21344b6f40c789d6200c7fb404780a2011418d83a927de329c124804703be01cc11780c72c4212f424f84eb028a52b423981c5033605420a2c8071df9031e1d480e12e71011e03780710ae608bc253879f2d7613aa022c3a900a2011411882530e565d3c9f482cd00e6031c18d93ef194e051404481df02a2038c02384bd2c4105162b98d8b0fa614cc40740c7818e17f411882cd00e60114129805107521cacba7834f01c65ce400c93f10d1a15b42608d8b27ae14cc21b828508b60fd424181450ec6547c2b1414588b60fd4028825304620b34039872b07525d3c1a780e32e7200646c5848d028a080c9f880c70c02073c2fe85f70bae1ecc3eb8f472a5a58b412f957c88b70ea4b1a834e886f11741a9434f84620b3403982530752014439593e92e9e031c2fb834f0e56126c0488436869f08c4166807304a60ea4028872b27d25d3c06385f71b160d3c21bc08d141e20cc952434f84620b34039805104a61cacb9b42cd84a61cac22d4253821e073e0e780c70bee210c6c441cf880e08c406385fd07520c6c39e88431a3a579498b852d0ca1043e06386010bee17f42eb80450752014408780cb2e8a1a340e68253059a0c6c69381cf06a50b3608780cb0752011406385d70c0217f42fb80512e8a1a340e68253028a080c5ce82cd17122e045ca8b5d28ce1a645059365284626b42cc8690859b01441d4810f01965d140638601173a011434681cd0bfa17dc2eb89fb28e240f46fb86331406282c66189ad10a657ecb3286910eea506a129c6ff0e7a01f41298823141626b4166833396ba2dac5bb861f1af50b367c690170d21094e5c88b5b16ea2e545bf8b690eea4c8432d9171125d073e08780cb028a09ac02283a90d1a08c47a580512e8a031c2fe86010bee175c1fa8461023a0bbc7b989fb28e240f46bc885c828b01141d4868d06b21174653410f87520144ba2804500a20ea408781cd02a2038c06385fd0c0217dc2eb8145095e073c5ce89fb28e240f42bb88231456) (ReplayFast.packedGroup 6 0x19649618ac79bbe385c56393bc9c2f006c00e80190092392c0448c170bea063c33d85d2958f2b1c6b180a89bbf006c00e8019158e02a46ef928c990b0c8cb994ac78e72022400e801b0032010c6428ac7185a3b92642c73b19092b1e70b8e2310962b1c00d801d0032281cb17867b13e6187c06093bd0bea3fea711c5fb09a5385e19a90da9bbf17c47fa4a9b9c46385c4f98ddf144258bc54d4e238032006c00e85d71fea4aa270bc019003600742eb8ff50bc24ef2707c41f06ea0c8c21b4ddf8fc62a6c2eb801b003a006402480431c1e377c41796789bbf175c6ef8a9b1cf202ac00e801b0032392c0248c1f277a1ee42f089f3207233e40544e0f8fc62a6c6ef85d714de296c70780a9137a4a0a707ca9b1bbe29bc12d80aa9bbf006c00e8019140e377c2ec93bc8b2f165c1a24ddf803a175c00c801b1fe92a6e7cf85d70036007400c80491c96174454d49d9904e27645d680a893b3208c37f8373003a006c00c80430112377c0558bab0e16288464189d89bbf1bfc1b9801d003600640218089070a27649f78283004a4bec75e4a9b8036007400c8a9a9b77340c0544db58cd234ea6d7c71d0ded364e37393bc975f1604353899a920b006400d801d1346252c01c8baf0112281cae185e51b22288468188731f7602a4215890521fa227c1b9838501564fbc4ec49059406282c6838cc3135a3dbc708885714da4fe241ccdb510710c061d2830085ef241443b818f10961b8c995890510ee212c371818f2d660bdc6d849059b2636bc4824db1910e43ea6c9cdb117121ca441a8d93110d36d641d873b110d36c65a6841f1e4247845bb8847171d2416b5989051b6217c4b50872d218936c64248fe9108e1d1a482cb891702481c4248b110e0a08f47f494c90cb224dc9c78bf1120936beb59885d1699364e7c08b4d10ba36267c096b29b0b1bfc5a287031c3e2d0a6bec38121f935ee2e581c72d2935c6b5f9695038e17426b6c0d70b39357698e886e9a634eac2344d19874a32aa688c4c31d123b742aa96a8998f480c8074cafa0aa06368ca86f8822317dc02886cf0da2127c10e82251fea01cc08880e1019206340a94c99904a21bc504865917e23b3a629d11d2276044c9e14c299dbe37da604ccc71049119e1ce95ca88bb330c636857924f6214c2cd82b5030e147c6f3889900c2233c4b089dd1812037419c845d08ce266a604c00d01661acc24c445d98da166c28f914b08ba2f5a462c00d01624e54905854509f521d6923925882e7213c18083a5046203143908c2d05ee302443a88c502e530261d383730db2196432e86611cfa42445af8aeb006e28ae4258b2c918b0c0443a83a5109e0bdc2fd9327074e08c43908c2d118a3d3c5154adf80da1952515cfe91092555a462ca19143a35bc4d68d0315ce2cfc2f08e47118a400a43ac301074a213c17b9327074e3a2473e84c318724c642b881c71d86527242ecd711cf90c0660496c706021984711830128461c84616823110ba2cfc596962915d5217618091bb109617d480b47478cba2dda180c0c51c4629bc39091bb0bae08c461683010e8e2cf45ae8b4f22622ba40ec8691134e330c66e8adf10922caa3a3c721185a08c48dd8e2314de0c0451585d7066a21746368985134e28647b786910d1e214c42b851b056a1d1c93991312bde2a04520918f28751d1e3908c2d018a08c48dd8e2314de0c0451589851432215c15a85d718da269c820898112ae212c61491311092169c62985790c1a13d47a78747152229445a1823710e9314eb048b469853261450c8b612b5e21245b2485d8e4230b411891bb1c4629bc1808a2b0bae3024614884b2d16032c1a996c7079a3abc42e4c29967e39c45964c098bea46ea515c5f516d50c06b638e230e4246ec2eb8c2d066a340c1808b4110963fa22d9c99f14321834307918f0ac50c062bf8b4d15ce16cc72c42318e4208c463485f52d8e08c41d28e2306025b3422ac84b09110c063908c2d04620e947118c690bae5b34a58971529f618cc77542318c3a229c6ef8721185a30248dd83a704622d34614841f225908c63908c2d0c46314c11882c9a02e28aa118c61d114e302462991bb074e1c8461680c50b5a16ac065849d094a211c118884b13de0b240ae845485930c044f78cf316ca1dac164430195de2d842f0830098a718744538c0923760e9c614cc3101d64c62604c5fb114d28ae0c88872914f28ac17b85f524e90bde3908a2b185a0bdc43b8489018a1c848988c2d114e2ae45408a4115ce2d0c59e8b410bce19742bc84c3212e2d1c34d8e3110de1f2450c87c705963eec62a48a78e4244c44538f2115d9229e39091311cce12240628053114e26c67908b50914f107c0ec85e71e4233f44388a8d149a2db456288a70d2e269c4d88cc3114a214c93684490efe0b444aa48a78aca3a2243bcb4d08333c845bb42f78e4230b40628a2b2262212c20c884705ee2864a5f8b4d1a0619645df42f79cf60bdc57c8b4d16760dfc94e906485ef39ec4c289ef10ee229caba8b31147a29f455a8b2915fa2b94733933703b2179c50f88a51f7633f48b2844726de0bdc1f48955225615f481548a79cf627bc2da88a715ce2bfc1c1929e914f27bc73383d519ba00dc5e28a1306563cbc5388aa9127a39c40d98cfd221121de59e8ae92cea00dc59544198e42))) (q (q (ReplayFast.packedGroup 6 0x20845698b4710924332695c5e516792b4e5a0955d06e62b4c1ad8d851fa62d22569c84f168234ac3b593a91406208c2eb8ad3167a0d2c725c5791d512b4e56992649b0b0cac1ad8b29109251546748c53167d2086aae8b9f27060dcc37f8d8510425b745a1870d1692314c59f8e951c960cac1ad8b29109633a45a04e958d362d1c423884916823a0e4f78ce89c97314c59f837300a25b94725884b168215fc674897d06be25fc2ca4e4b98a62cfcb6e8b43109e27bc6748b41108e2d1c3b593631c2f4a54af14d2b8d421a6c5a2972b16852b4e07893490b5e14c40cf865495373ce45f984b0947f082400592170682061c8234a078afe15e459f85ef167927f64ab8a1293e71cdcb6e49e1822630e24dac623102e330c4ca88530e971d2c30649b3807a00fc24049a390de0b74439494b8e522ada482c39f080e11b22dfc5df0d210bf639b8d548367178c41340ab874226f2054c5330b5502962f884c30e4e39f4044d0112cf101263ba892e80871c44ac540258c7600763b8885280370d141a08187056a28fa00cc019120a21ba00cc01b003a006401280ab011201243d986fc80735bc42cd4025804a3e7c0528d2b008602a41cb870b153620ac50688a514022f345048bf1140631b400d801d003201244d1894b0072392c11e841f266e0dbc716881910360cbc6818c0310e21ba432c85bf03661f349de8bbb116a174c37d88d908ea04342f78a070b36459417e90b88087006400e801b00864b2c4fe44b1870a08f483240438962006c00e80190086281c54d80251f3e0294695870b104628045e68a0917e2280c636894b007226cc4398385047a522c1b785b910322b4c1b28475280d26ce0128f9f15360294695870b104626cc43787cd0036007400c8043140e268c4a58385136a47d41b1901c936b00947cf8a9b014a34ac3858823140226cc696801d0036006411e8385096230940218a07179a28245f889b50dd227842bd84b493c32a6c0128f9f014a34ac38588231406006c00e8019140e08f45048bf10dd231b44a5803913362b4c23a95c30b3526d6503894b0072205c40c86a50d460db444980af2b8631f24d9c4b10036007400c8043140e2a6c0128f9f014a34ac385882314022f345048bf1129600e44369175070a08f42dc8dad10321a8c1b68893015e18cc63e44b1953600947cf80a51a561c2c4118a0917e212c40528d2b004a3e7c385801d003600644d18039047a10ac2168c0318a912c600e801b0032268c01c887110e633f43e6936880872a6c0128f9f014a34ac385882314022f345048bf1003a006c00c89a3129600e41c2823d1806010c40c832306560cbc1968dad1dca26d43e6953913e612c44498c55085a040c1b744b1803a006400d8043004a3e7c0528d2b047a1c2c54d882314122fc440c86e90092392c2588c1f2779010e0128f9f014a34ac3858a9b104628245f88a01047a300c1c28043179a280c00e801b0032268c4a580391336522c97086a50d4610ac4d98c5513c2224a601cd2d0f96152437549e1a77a029469580251f3e1c2c54d8823003a006400d8a01179a08f41c2836d0092392c07f8c0313e526ce9709269228e31520d4c819064e0ca44498aaf035231522dcc81b102e1c2c6d6886d2915010e40b8a9b004a3e7c0528d2b0e16208c5048bf1003a006c00c89a31296385c9de91470b06160402186710b725442021cfbb003a006c00c86d9004a385c9de857f136601f454d8f9f1296268c0528d2b0e16208c5048bf1102e28048a385830b0221bc3e68bcd1406347c01c8c55155e224c02185fd13e60e6ca2740438092010c27690c5091a27841038cbe9c2f006c00e80190092392c60f4dbb8e163ce26d1ca01179a08f41c28a0917e21c2c372881906da0da40d886a30dd645d466d810702122afc5eb91c51f6d363e38f86f89907184c28a8852944315fc334901f0b8211f427d49d9871a42ca052c0a513b127e615c828093b336ec482c6590cc2363c9de40a5803a006c00c80a5136a241432e884b1365241600e801b003227e405289b518ba27841fa8e17004a3e7c9658da3073a21cc4828415200a078c2368d65110502960128f9f1536006400e801b13f24b2c6d189d91402385c4f983871f762f345018cc3073a268c021894b007202241958bc5084a1ecc7de8e95193e259c4d980a5236e01f46418a209c2f01144fcc0251f3e3b941bd8ee5004a3e7c54d801d003600644138a031402330c5e68e1713660c8c74192bf003a006c00c89a3129600e4421884b108e368c4da89f911622f12741cee5004a3e7c54d882714020c8c00c801b003a385c4d98bcd10964b84741842513693abe395807c9d2b007400d8019008602243e587bf01564fbc5104e83804a3e7c54d882714022f341b4836b1406007400d8019134600e44388cf319fa1ecc81980a5017602ac36f899a9c2f00947cf8a9b104e28045e68439003a006c00c80390c0a197464f867b10de0b7419192e11dc626d470b92770cba282c4d68a031986188c7e18e6794da393e47986909c2f00947cf8a9b104e280467f8a0318da006c00e80190092392c92e82fb140e4ef42f785d29bbf187c2bc8c729b2725fc505889e958f25fc2e140258036006400e8ac7004a377c05587b91b25377e39396b09b27364c2fa801d0032006c0248e4b0ba6) (ReplayFast.packedGroup 6 0x175c41b8841108a210c172849b106a17d466a86f08937405c48883731de64b0c4be8c7512fe41ac24d906d16322d3c5af925d15d541b6779897d1a2e523447d892512fe31d495a91c911fe2b8c5748ae1155241b48708663084a40ac6f3929310f1126e58e8b5309362d82961c91121de450c95a869b16a6126e577849b17c14ad659a8b0b1dd22bca954c09501261f82952cb4108362cba064c0c901194a7e771866115d52f9e5f38b28a287450c58e529b895e5cba932cb471e422dc2906d62f1fd131ce2129414906348345b645a59cf620c2172c72d10f620d42eb929b0e5a1e6c36882030d9e123443d884310822114932883706e609dc17283ad08b23bcc435861d0b4a17d4933901712224a7c952952118e62c843508b1ea54b2cac5a7943911fd4a7e5748af315e21a84a90529b8f361cb443d964310694a5617782e110190b96b2182e50da14a362fa872709862efc2b08ffa92e31514149891d12e20214336917ea5171cbcb2b445f901e117c405528396161dac583418d831a1bca93bc6912de61a3a93ac7b31c7549ce3308b189dd3041c1c18ee91cb10c861d6825c85830e941139571050e0b041905271891a5b2a8c3c0ed230d0c861138320a4db02242e64e898bea1ccc74484c30d561554b3c4e498e6a3922934c3a126e1499e39690cf1dfa34cc26e84cd2c86202c37c827b057a1bbc11542e585ca0af418e526590421e6c760887b0e5a20d4b2c964305ca0c72073c0e70119496643e8fdea0bf1e2482f525388da11cc171831ea40f17ec86246ef8046007cb1086ef0da1480e38087bb2b521fba8f6c6990d3e09128efcce916cd471658d91bb962a4a4458c51ad8df612445ee50158656494c80a51959d264ffa8c2c3ad137945de4259016a2eb3c8458a5171832221c28b2cf211679451e6b18b18a25b2cfc58a8be115cd4496191966881d303a4046490b8646242a884c6672dcd438eacf8b88a1b74dd48de5091abe2078a83fc7cd084e21c2829c623208f47b4497501d908e42a43b14ffd8d4641fa4fcc4a926d9086610c89f91ff9403e24e84e6a0132bd42f18b669ff717446bd85cc9feb3e0c2eb93d49f6f1b443678229095601ca7d8c7b715e53e7e57a85e916b13e0e8ef942c9eff1c747bdd6bf2d293bae7758b6c9e9719745b647d9a61e294213dc27b20111f5e3eb87d9003109c637982710df93d1e21880188f2f2ddc3348b6a81ef0114203839d10be03dc6d2835101ce1e5c68e88450e563d1c7a5846b061e09ac21ac6f5086a1f7a7a5c1bb286e157a7a3c47308da09ac99286f481ef1cac42f808f080e0e744208353248203dc3d695f1192119e65418827265a19e2541cc5115053bae3868b729507528441347618e521d82047c39d012214cc29485352b02023c2038a8306a11d8643e8cb484031edc5c8408f812214cc29a95811de20e7404782490436080413f87a90ec216ac395828309b21bda13fc725063609fa047c0910a6614a40474a838436023eb76808d811a023a048c39d200a095c541408f8122023c00c4ee596ea2ce45b48edf8cd23b8a76ed2b516d53b663e880710f1a203c2918ed89db73ec48324ed990921d8c241921a9d9f2d6c3148b749d871f543e980189d7b08f47ae4eb389823fda74acb6d0e1e2c12741cb810e1e2c42675cb7316ce2c8c57a8b930bc2196c0ec86231d65281eb6780188b6f2d4c3868b5885730ae418f422386562cb2088c2231652212c5a0884902221974ab2422382222d2411185b717622ecc4138b43168a175c9ea90fd167916de212811116922ae45408a411fa62d1c4208847169a47bc5a041118b6e2cfc0888b41108e212c50341118b6e2cfc0888b4d10822114503c9ef28aa323489d411199d62d1c2db8b3f02224abc5a2411199d62d1c4248b29065627bc503822329162bfc0888b430d321c0c96e411199d62d1c42489ef16521e240888c3726ba2c52675ca070b6e2cfc111862319d628646838825104e3a0c59e85e915ce314c5a286a10e161c0c4bd8aff16860c8c4f98b149d07175c37f8e83167d33ae7a7885316861d9450381110cba2e7a088c72f2cae3bd459e85b7167e088c41288270bd22b9c629811119332d143858afe973f280c4ca934a940f16dc1118b9f165221244258b47168215e459e8b3f140e32645a2909118721c8cb5f8d7a99331f0c64c86ff0e0643145a14b9f8b6e2cfc111842519d628045e68bc51dc63cbc3d9865901fa173c503913b173e2d02675c4250b6e2cfc1118825104e1bfc2eb8ceb167a3a0e8628b430e062d148488c391b0635ea675c5b7167e17a42bc8ae71682314c5cfc84728a916de1118e831682212c5948b9f0b76280441385b71fd116ee5e68ee30b763cba5cfce831682212c594832b13de211c5a38b9f044647844cd8b450d362d0c38c8e95104e28045e68bc50f6633aa74ac5b50bae4f54b924e838afe2e7c4ca8ab9150229043348e83077221244228b47169a33a47b68a0513461f1c62a8d85136a266a6c2c32d065e224c27b901e973f088c501905295a7449479748218f3630da111cad3173e4e0c410955d1d7e088c70b4821aaba2e7c9c18373167a36145a6882115a6211c42589ef1bee2d1c50193a916863f4ca2a96dd0e4a2d226c2c84315a72d045698b4d108a4332569cb9f2aba4e0c4f98b431682)) (q (ReplayFast.packedGroup 6 0x1e4442393f4a6870e749a154439b6a2e22a20cd03169950ee67c8b41140a2cfaa16cb5f15d6436c06c8b1899d7293c67553f58e8e438a9f5c3ab1fb941b6ab6906ca5bb2c6c55b8b2e958f293c57a488d92222ddc5ae888d15f22dac49c81070bba19a4563506da28221c26cdd06d16a920de6cd894d240e20dc96e53c58c52030296ec7330f221d9442492dca40f1ccc90350f9a1f221c2724ca5d153a2b545c98a4f16462bd491c8b4929b22d626cdc7890f2220dc3b288471c922124a81917313de4f146cd93eb27e950966a792c2a8132d340ec8af899d733ac5a45367882e4d9a9fccb5d16a22cac574936716794cf6334933c906f212441b93f90742296a9fcc8370f221e24724c887186520de3c888470f121d949fc8733110e3924a048836a7f3211c3c483a127f1506632e8b04a82b197457641239cf6243c1c1826502460db29fccfdd27f150261d089ef22e6366ca0496470c522dcc8578b2ea8134fd45aa4d9b90a621c450c8a1f21f239ec452960b0f722ccc6cd8b08a80f2cec5b58b111dd22be29fcd01728190b8e23982e308d94fc68ef8b72a7d71ee417f5235a9f64dcc91a53e9808a2ab29efc6331bb94b76a22812d278a4b74a7d8b131c22179c06c8a192267261445e85a32266242a2d2c3b30b4a30d29b8d44d21d74dc487553d7975634ec50186651986473c88453cfa2f22bc2734c7091cd22c3a9e5d0af170d05be0b7808ca78758ec073835280632eac383803114114986683871324c100c67838030997315dc2ed8cb921d94f0620f8b3ca77b15dc2ed8c409dff176c2bb8eff21d94ec624f96d0a737206c2f2859c8b1f205c429858f0d812ed63888bb4a2f7432c8bd42e385c64eaa9cac5df13465c629bac2b520614db60c1818b0b7d4da60479570a6c703f424051c781de19142d64a4fa6c6293c5b9936d031e0eb452d8b7d002e2c8c5c28601238e4da4844c3230d320ddc3829088a38f293c5b9936d031e005c591832326c60eb49b68a4f16e6063c52d8b7d170a047c56a8a9d238e4da6af58b0ca38f2714499890d047a0ddc3828dff0476300c97091c6a3a71c1411e890d1266271413192e10476300c7884dff847a0ddc38291d2949f4d8c1d686010c0a4db45c28a4f137a2e4c32e8dff1dc62124a925363a6d235ac9b193749d930df47645369961a4db45c2823d16920df49ba8ad5153a297491c93950e663a7459183a72262296c5b3818f26d13a7674e9308a72b48e49ba884f161a2d243008ad5153a29745be935d16460e9c768535d86fa0c8c9ae537597264db44218b730cba53329b8d12f110d4dbe04080830f9d4db6897934b28365c7a9b4d29116e54d8e4278886a6bb083c4944e4f8cc2260463689851882269c7b78f6d1346393a88fc323041e447a764c3e506463b229a6cb5916e62e4c3118ad5153a2974636845d2d154d2e3938c149ab335641a04929a1660f944944c9b8e4e326a9a1c40508d14cae0e4855ea647030c30b532194b6063a98fc0f12041427e2fd8ed08f1f05c4a13884328fa1dac3e18fab0e761a3495c8b451ac62d8c2f8909f10763c5c1b98bc12a82330c3c752b98bf6430284fc5f110053eae39f8faa88673e842198c649f571a340b888432572185e2f8908b107616961d5888688671964257938e82e31a342fd817083cf17847d5417182e20ecc1d5928d0f66212c84241718d1a0ecc1d5837310864cac394883524fa427c98f8019182a1bd43798233049209cc25e883510860bdc44381710996203c3b2884b13de079ca3493b083cf27bc2d28a1882e302340b885ab0b5e2a8ca4d81e71096185c21981caa63f130437b827509de15c4443509f8496427a93ec5ff20970ebc1d9468d831e1a3472bc3af21ed30569468d3e8d1b1a347c0868d031e305472b8bbf274e19d47614e5790964c844f78ef3108608cc37195751432287c73d88a52e36395a60ac8432642212c60a4f318dea09cc4094c15abda1b8caba8a191426535c34d876b182a59047988b3f29222c62798c9850aee57845198661209530565748ae515c63054575468da642212c421927d263e516c9918f310d1a4cda798d6ef167652cc5b5961f16991a367798f3105fe0364878838b0d194c8e9918af4a66f2cf459596a71c754c8e7d88ae51c762b9a798cb15227e3cc298fd27d108636c40c7527d87564c7a763cbc107ca49f47635321831e0c041d2931f909632aca3d941b0cc22d9483b8b2ca5e311cc23581bb25e14c766b18b2ca633506c6814ed38d2a3b4c72c5301864632761c48c9c89ff0e245e183e509fe286297dc9fd0c1d4bde7f68b4ca5bb2b8c55b8ae4a5972be46ee8b5ca5872cf46ee8ae6a4b7496c5ab4dff96e61974a0c41f383e637fa74bc8451d2d47ae92e857923d530ae93e8c2b16293a5e74b925910820b94a23525b95e62dc492e8b20a0db2bc45b7925b163d415612490869d2f130c94690549ae72cbc5958ae524ba2c4a66acb4d2e2e2cf227ac4f526990b9639c82e497eb237c09b4be796de15e45aa487b960a15e458046f180e201b4328840885cb21ec41a85fb10f620dc422884305ca0e9c1d695dd025a2ca424dcf21165d0b9643d88350bae20dc1b98841108a210c17285f51222405c24d8e970742229c4f78be72cc61bc4b2795048de324445fa8d732a09126e43d88350bea) (q (ReplayFast.packedGroup 6 0x332273cc3211a7a514c596833b0472048c595823110fa2cec7ac898f19862224a5f4d3d86760c8411c85b3193717d4261926d00a632161d583b286772ca498e833b064208e42d985f5098649b40298275210d0cee594883b0bea4c72190c5b306425b1c589432186762cec19096330b6624b64f78c9a89373944636892c86770c8c19a8239166e048c59582310b661b6451e8ab514fa126c5988e75190a2ca4a8c8375178613fc82c8d591432286c66180d323ba082473d8f071a7a50d419d86b1214e4b1c48382452b0134f65948375064617e44f78c94990b44bc2d9449b8b6644bc24d492d934e391a24dc323066a048c5958231165254641ba88571ab2286410189850da6123424d85d70bf23944596449b84622ca451e8ab514fa34f211cc2310b6628f455a8a7d05ca2cec24d892d165232140628b1304722b9469ed64926022bf2642c2e5167616cc64281731625321649685b3190a2b945988b2909360b9459d82311d92412c57e4c85925a08e4594492d893616cc3908123165608c4616888121822c4c41f8c35290e0eb4572890b125a31d487d92511659126e24d81230bea50d4118860115ca2cac2d9872104722ca46168b131bba262c6438f812a0d126e09185f5286a08c43008ae5165616cc3908239165230b45898ddd130a286444082e51676499c3b295c884730b9459d8123165608c42d9843902e658fc589412382462ca424d8ae504722c4c1188a3d156a29f469e8b3b190a3fa476288c7165937ee32c8e7c9a7b34f40918b2901864c7269ec49b0472048c83085b2824716cc6fd85b3182e388c2d981230936014c633c71b0bf612a427684f10982561a091c1231c462cda091c5b3182e2cc411c8afd290e3bcc387849b15ca08e4589838f16761dd411885b3147a2ad453e88531ab228641f583ed137622f436486c3068a033409192990466379c28b8eb90f664a1224dc5b324fa2bf411c8b1304623bcc1bb912f1652126c59d8ec92a322cc46ac863f8406455a24dc5b3225e2ca4421849a847308e41d08b29264e16cc31f8b3705ca05cc59d463f8b661f8c31f423994de16ca118cd3d165617ec11c8b3705ca2cec69e8b2b0b6608c458987210c3a28f455a8a7d106a16b444080cb1c1e2ca211ccc67047218dc59d86212ae9319e31c86252aea2cea11ccd3d165616cc11c8b2918ce2cec6fdc87d1aaf17ec73c4c679aae08e45948afd0fc634f4595861d0b6617ec537850f0b5a16ac1b983a1166239d4065848d16263bcca43870f18ce431a6abc239165234f459585b3182f0eac53742398fc634f459585b308721c9c2fd8835110e08e460b8afd26464c7260bc7e30b660954029863f814a4c7211cc5b31a7a2cac5378373087249f4b638afd16263bcc4f78303182e355c2d98d3d165649f457e8303109e2ad453e823908921a0c681423992a239ec7168f21047218fa60bc5b31bf6254473d8e2d083a08cc60b8b2ca1af07ec1154d3d8b16187caba94fa8b67435c3f185b3031e34f459750d78b66063c5978b370cba48342d9818f165e197486b93911fd1435e2d98b2b031e2cbc1728b3b0cba2ccc55a8a7d165a435c835559f8e663552ac3d5891aa916ce90385b2ab0328f455a8a7d165227bc74e45b38b665494ac08b2d0cc2388c7f45581966254941728b3b0b662ccc2848afd0e0a5602284c5f12d0a200c7c08c2b0a115606a928b33166216cc11e87390be220ec41a8373110227bcac08d49095e4acc9c75581939a24ec1b788c71fd154965999525167634f4abac843165d34f65998d3d166d16ceaba8ae5031e2cac59785b31661541ea43890a8b67187c32e85e71fd210e459985790d3228f455a8a7d1f7648744d1940d18aa0b941658b3b135228647b795070b663bccb345575831e2cbc59995751e422ca28c2c601230955d61d6962f0c0254944de8b3aaacf17fc41d552d8cba5032a95c209293a370a4d0c5db165918fe4b389a10c7d547e2a682d112cd54462fa8ca100a61c9c261926caa0f10e43148579066a28f455a885710a61dfc972818702fa16744c089570cba482aa82c63d270b035c63e4effa1da280c661863b270a3bfaa7ad387004a379c11b929310e1539e969942f17bd3dae2118f6aa9cb1f04a6cc42110e153261c68bb1198a2f0aa5fce7510a552de0248b36a95b199c0358690a6d7199c9b5445d98da117479a54a78652034c1a2549d902e206c85a51ada14e1b0c36082092359526e24e85aaa92744dc7db548f835e06d4a494943972e250ca8b53cb8bde4312870c49f2dd93b968708b9127961bfc8708ee5246b44f43794ee5a1c248d41dc884709863b9291ad0e1172241dc5c650e19672212c5ba8849171a316c5c84087810e16721ebd0e107ad3a761ba8e9c9d8f0cd47635203909e48d28d5c58b2d1534261918d08a05f213caba4ce599ca40ba769c5e11da5465634c920297ab00ac5ea4869804621a2734d721235537ce3838e689853162c8ca4a9b871237ca2ccc3750b31229e3198c2882db1c2c54d40eb8602229a046c0eb011905a60b6808c81f305a404640e181c20232072c0e50119038e071808c815b02b40464021804203e20bac02102e9007e00f8174822f007c08b4119803e0462a34cb050c522c021a5c34b1681519e25f94638bee174aa27cbb3104a1c2c58654478f12) (ReplayFast.packedGroup 6 0x4a1466893b52b36431a3ccc3e90c7230223adc75b209617940878bad2a6d1d6e3ad841d0e061e6241fc4bb201d1e6608781bd284e472c438475b821e54dc427882510460dcc7b08399071a175c73c8fb51bb20144078926f20410ef62119692834b466442b410f909e022cb6a810f1c463532087c84f01165b540d283a1209606f40c785a70af218a40878d4d1102260cb178e931cf230a482c88f7251106967da884f01165b546a68739083a213c04596d5037a063c2d3904b021e35344408d770fc61d9443787b30f86202c54c8ad10aca06942eb85e7107e0eb473c41a58c523c2c4d489a7130a497422e410f909e022cb6a8d4d110219847499058811710740de8983077a34cc3818b7b15222b24a13808b14062824505871517e226b46688fa123c21974333810f1cf231440d282d905aa343486c875a834b4a146a687e3218e259c31c92aa821f213c20e8d330e062dec0458a011f42199c6688bcd1406330c0de9333250a043c7da94bb2d563f0c95d8fc4811706f420e8d330e06509c6a6933306361bfc1de9059109e2a0c0d2811d0bee329c0878051075243f404b80930f320a14825808b19c655449248871084a4c9c1e58d6b29fe03940ab4d6b897612749124d33877a41646998825104637dc2f5904b1cf24f9c1bd8fb49a6710740de8983140628245058d0717e226b4ac68cd11a662dec5648fa11bea47848918c649a6710746688cc31aee4a146a687e30ed61e045688d6b1a6601aca7386390306215a6b5c41d19a2330c1de9059037a35dc2f585e51cf2412c9f38fb51f863eec8304d33a85e3344699866729ce259c31c89751b3934ce7b78d32877b10740de89831aee4a146a687e30bbe19841de88231412282c6838bf1135a3dbcade89a30dce4104863942700d61e04699d1c10d290ef6330841d0e0648620d2ca83021e52ea05cc65b0c46280c5008a0b198633fc4d68857056a26542ef857f0b864db42df95d51336183c0d280b91bce0ef49e64c618ee63e848f0923718c927863178fc0883b06f420e4465978a06fe4258122837b213c0df96d51a9a06f44409537241a353442781bf2daa1c8423281bd110254dc4f08d6320b217c441d817102e60ec24f0c84f037e5b542328d4d037a2204a9b872124fa559c1d3812d02463c849334465909e06fcb6a8d4d037a2204a9b868d241906f64278d4d037e5b5423289e10d1a12246a6884f037e5b544f0904b0e4231847da904d1a6635ac1d692832a6e3b240de49e18bfe34ca232c84f1a9a06fcb6a84651cf2213c0df96d51a9a43ec6ab905920961a3424492a688cb05cc7da41bf88ca06fca9b89e107024b1a232c84f037e2784a9b8bad08ca499e42585a6a457358ca9b49e19a9a17ac2ef85e52a0e39e482c904b13c23b0a0dfc1bf245617ac2ef85e51cf241644f0904aa457213c6a6922b0f6606fc04a931d24ce213c23285a7178a212c993522b909e4ecc2d395072456212c963522b837e025498e884f245635329d9d507037e025498e884f1a9a1194933c82724573d841c380471cf1119632e86231416341c4d68f6f14da499a0dfd31d087235343b28ec3297e4c9ca2980192aea41649d98fb50ae206fc95e880f245611948528d0eaaeb514c00c8d4d263a360aa29cd4d1d861d9498e9507109e514c2d38313101e159478589a91a0e209c1b98f61070e092c6938e78aa0f35342ef913b20b152fe427945318c6169a963d3270656109436c8827140628046618bcd25764b1aa29cd4d10964c9c6bc90591d8644eaa1ac57100314ece1bd92850cc2177c3738c81104e280c5008a0b1a0e330c5e68cff1eda26b47b789a31366410486388b10a962dec801878122cd4c763918d4ca4cf4a147dd9266a58f33f443992851a9a1f8c33390c700aa46cc98e92c6a64f2cd498ec76b16614b1e54c8dc0a50b1dfc3b88b7aa4cf268c863522b9a9a0c6c3b2873d101d32de33a867300311f8640685050fc110765bc876b1705021e06c8086837b175c5bd87710ee62b245288a91109e0c8c0de8de301b25b5473c85f920b219842bb83751b9632dc50c8e7b1ade439c4bd841d0d525c9a906cf210b4d47766a6962f28511a360c780eb10961a348acc12d0245116e196845a84ff086c13f51578ba217340898f7aa20f3b0c40750c79f8a2dec3c0968e9f8b1dcc3b5968c9ec33f147b09282a0c31dac3c08ad129ce2e0a82ccb650ed62d82825cb570ed62d4a7e2cb111ec33f147b0945b070a58bcb6a4fc59f8a2c441be8b4c9f8b4a0c7e2837d16853f16941876b06fa2d1a7dad68116393d867b08b1107062be27b0d283070639e6579876b15dd36a618c8072837f1c8c2b8880a82eb286468388271b51007e0ba81bf003d05d6a7f81bf02e9074e34786910a36074a510ca0119fe280c4ca857f1442456400691069a5b34b43e58f609a7b0fac7e2885493b3330c54b48e39046331454b466f84121b12336c37b06464b822d9c32306f60fb47da8c088677107c4ec43218cda4eca118c12316720e041188b2884b30a5c0fc423182462ce41bd838728962c4c0228ae4826722244d341238b661c9c19d81231cf232d2091c12316560c845728d3d165a1774a299435046216cc36c8ab514fa2c4c77980d906f249444c0898b179a33fc4718c87090248ac33781350266242c0f58c5504b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x582c5ac8b7314b224ca181c3d50606479c5844303860620f2512d449218e43ac86385a5149e212451250d9913a2dc2523c14f148d431e4228841029e2f14091508b8e662e8c3c88d54a0fb14b42744bd181e22f42830c23d06ee083c844910ea05b1e4c89b82571e27039ca004e91940a2daa2d2c5a50b16335c748894d1e253fc671d81229f63405c2084f13949e16942c58cd7029e50f476d96c722e2212ca8781229db7063c1a54e918c022ddc0c7884b2d8e5344a2245a5829e2e8c7ce8601103e063c42596c70b4a4dc2724ccf316bd37a60a7886e99af053c7844ba398662e8c4a6888698cf0e947ec4ba39866296c44383ab00a615420a5c733095233040a590e488a721f41d0840708d611cc0f1c1bb08a6078a3a4d0ff1746263a176c5fb27a9093e3b4892e837b0eb4ab3414fa0c2053c56380c11726210c85f81bd049e2d9c08386690afe170c4cb893b1ac643c412e83731e5e211459b424fa97a418483e41bd829e2b1c52794bd20c2179c2f096a716ce4c8c052c053014903060de96a7029e2b1c127913f1716293ca5e906105da1d2442590bf0c52030464d8b668e932b1c1bc832301b2213c09196f5290240b421288bd0e910bb60de814f049e213c724424f829e2e2ca5e87b318ce3c4c119824f21e248e4176884b0d564fc2176cac706fe48e409196c906563b6c1ea8e7b0e91093e3d994bd20c2319c7898233029e06f45638a4f074258ec9208b0d049e0e0c04996bd05da424423483cd07ea505c0918a190656109473d836898cf053c5638c6716ce041c0de96a70bba213ca2d8cd7109642fc2ca8de92379335eb13812298cf053c527951129792966661927a837b52f40de90f114b22a6e1d08a6e94b3053c83094bd171629645b3941b227e29bc56385e115aa297454e87b306e630a40838e7b1ade120494d85c694b34184a5e81bd21e2053c5278c9a837b213c8308439037a221c41a41bd829e17c498c414fa0c2335c0a781bd2d4e559c2ff8835075a221a0ded061037a20ec3db8cd7171e29640a781bd18ce0cd4a80884b217e18a458583ad21e2552c54d4c67a0c24fdc89f4a59829e0ebca5e83b3037b18040a7c7b719ae2e3c3df87c1218e44fc52c89a9134e26146618fc32352053c0de88530c6e3eecb4741bd8f6e335c5c794bd0eca3bec0de414f971e56b492d884b029d29663db8cd7171e431c89f8fb10f7e1f0452c96a72b5a179c06c936b06460de4b358c6707da0fac3bd968e98cf436c74881bf16e12966863913f1f621edc66b8b8f14b22a643e094bd21162c2c029838f18ce516c879870f041e2a2c43a812307da0fac0528b650cc2178493b884b1fe1319e63394bca117422c8788c172979431e7d89061211643c41d0883b0bae1edc66b8b8f0bea17ec5b296a72b5a2aec4d489a7130a330c20092711c212aee3308e470d221f9c55d92eea1171edc66b94bd0872221c6b190fb16c9335e42190bf19ae1edc32e955699af210c85f87b7297a418443e825d106a335c1d685d721165a9c8638c9b16c9431e2bc8669218d422e830887d297a20d42eb825d075a335c42190bf2116405c5b2857f218f211495a50bf96e61edc5b850618e4e52f282ccbc52d3141365048bf1178a15b2825cb45152a2b3452a954126b940b61ed8dc8a043124c3624a278f6e289a7bfc40705c60d426dbc421205935ce19089672526483a670d53510512f461aa822919c20d4a3bcc0df00162f422a8c4a90e6617ec27884ed0aa2561a371c8472ab51b567b2840d1eca08a41ab8f65045219343d385a90da9096e3bc8bca83ff188c9fe413f8986096c355871d251a1be40c6823303fe3ed46db8e7d0baa03f409f8117038a04b47bf8d731096560442186e29eff3e5cb844db79f6a1c7437c818d03fe36dc355928d0f661964b5f8f7f196e4cac7fd81c30bae17bc0968d73140621e4b6c95629ae731b46b98cc3079621141e688770912215a7dad11d0bee3ed212dc25b201f44742fb84c31f6b1aac38e81130b9a15849e3425b9baa2c7c12d8b25162a59cc57d8b152ada1c2c11e8ae328b2522c5048a0110322fc45e68d030dd20dbc32c84af01fa041c2ea8b189bab2c546b18b1904b62c9457d8b151d961eccab68ae322763754591425b87622c547da825a9f8304b40df4fb58e4e20ec2fa914684b72c7c1d88b151f6a2c642fa825a9f6b3ed40c78b1b162e2b8c58a906d0bba0b94593865b2cb53ed658f83b1162a17ec12dc83b0e72096c5914ecbaada21c25f9cbf317c9086612482189d932e4c85d8b8e869752f47308cf906953986a4f9541083e552c7658e6098ff0c8c20f90bf178128960919445156e31fc5124e798c5e22ca6ecc57f1e0936763ba93729aef18a466e4d4d86ee0e0c5714d3395da03645a84c2994323eec45845a78c4615fc829874f1d5110ce29589c5086514ae68f8cc30d82214c246852a8473213c20e96d5037a08e473c91dd0ed62b4454c810f2a6e35dc20f85a71f6a4d74af592828b4f213c20e96d5047239e43008d4d0e724fda11cc84f083a5b546a68d332096043ca9b8c291b3a19742d385fb0e7220ec1b9884b04720cac33e8e4c9b3b043c0de955a9a67213c20e96d5021e06f42c5818f0b4e1974aad4c29a0b2043c915445d8c5211723adc3a3263d107620e810f2a6e1d6c6a08a031986) (ReplayFast.packedGroup 6 0x1de40fbc59101a6266c3048427085207dcb964609aa2e345430481f69a9b330c1ed809910ae2e5c29091a91f36166449f8d21064a181493d862f1d9e29145428899116e22cc467891d275a2f0c7aa834707261de25e1ccc307b6215c3178b970a42166449f8325178635326dec2a52a2d0f0e1ed832507864bac16a82a49a9b2b1c4cd4cd596a618a45b64c3d8d322d825decaa114c22ef2609c731267d2f0e305909b03da4baa563c2b3277e431a4a5c3ab1fb10b8619a8d4d06f22b8204cc2e119862e5c3b2894b0e5a026410186d08133252c1ed80991a423d541b98a5a9297330c1ed8857172e14847e182e10fc6166449f832504721d0c4a58a5126162a1e21289e29297330c5cb82390e860f6c42b85211f86312c170809904e6166491d894b149a2d0445b8899123a233c543820f25722c12543c58b127e34841ed83251eaa0d1c1bc87789297330c5cb884704710b862cc893f1a42330c1ed8b9710ae1484170824d247638545638a5d189618e445b8899123a23ac7b8842506f2545c6099229054a1826040816685c30b84427809917462de44f38bc485c3213c04c82e112962adc30b962a85c3213c5d180999986026430482e119860f6c4278bc30d5a2a1a5e1ccc307b62e5c3b2818f1a422d4c38d86d104063d541b9937f1102211ca0b494986f2037a304c2731986213c19a83b919a90b86661884f09123b52139c93f19860c945e0841b1b961d94a8b8d15051218244a486ad0472439413982e116aa063c34c910f16a10b866618dcb0c3a3484170431d907616b41b98f9885c30f6c19285fb0b5a032c1ba834284e710e442787210fa2486c84b8847203a01c476c82e1063a09cc53784889293330c5e08325127e106c4f18dcb0a42166468a817f1a420dd461e88b71826545c48181ed275a0852304ccc31b9624fc20d8d1502fe2f042909517064a278c2cc8d2107b6252401580b1116e22cc6f38903123a23344728dc51b7a2f0c3048f550716037c6bb859102ce02040fb899a8c1307b430482149b7b2d646e38ac68c13372c0bf833507720954a81953b054a02043e081670c1236f26e2ccc31782372c290893f083634540bf832513c616641ed8d212a2e252401588b3119a22dc4818de70162032c30e858b1862037c1c58c1303da4eb410a90c70eea2a74b748b6692930d0c1a38389071600b40f68ac7116e2f0c4a445999b8a2ae48728abd1e062b6404f8cc30836372c30e91150196166288acc3119e62b026e2d0e5157a3c0c56c8d211b8a220488a8c1325722ab41078c331591371656a90e5157a3c0c56c8d2119862e5c3b2877515923714609820328ea1b426e2c37706f22ab46e28aa8a22b58bc1bc8aa89e0734841ed83251e06032c99a4fa59f4a2542887c60b133543ce392933e9e07439455e8cc307b6215c30e85ad1e06175c4138a0b135a41042f7866115813c0e1c98f03155143966618098a18f1ad48fb447988f2445283ec62f181138867108480a05b0f54604502386724e6a7cec72500f93dfe11a836c9e9717dc27484f1098601f2789ce7d1872071c08b4edd8bde4f7489085af1546014c0468073097641f276dd39f240939864118c4d989a1fe2688c6cf2d221eba676c4a90daa16c407987a719da21aa198c69f066223ea4a4c9030429096e10787130722252412d82ad253259424a4c8b71166252445695b507e1318607285ae98331dc463042c38586066c03944658476169444384651a2243ec60c94cc9a23119480b823b1fd229664248de888cb1194423814e90635b0476e445390622bbcb4e8b6084770e842d28a590dfe1c9c0c7845313f6122460c8d110e864fd47308a9d14ba2b545868b7d158e2dcc5c295b90bce15e434c95bb11ee269c4e2936b097208ec6688bde9cc3398469d8b789cc3063c4e1877517ce2c245b78a55159a2a5442990471426255c068c60f0eea214c50c898510de21cc4d187bf035a2eec4b680d10a22124c27d40d181a2168405890a69a23169452c8727031e114c2088c199e96398432e874713862dba229c3a110fa461422984071efe0d448488093275529661d08c6b18320e846358a58997721cc21281229833053c2328a468b4b0c0c2d283a11fba306465d8a46983332ec0a784648b4b3f048638cbb0b4a014c60c8d11148d30668638cbb1db62d745bb8b890af2306276dd0c7091232ec2d2814f1f623f741b98f9d1db63c2458d4edb829e207c4378871282a50640da842b0646398406c966b07da0fac2f3865d22ba2a345b88b6f20161da43848eb89cc319745b94e1b958e2d645b993c516cd30665888b93164e30645c74cbb86060d2c41bc733074258ec65d88370da21b3c11484a7093e095c789807299771ccc1d0963b197632bc25e84cd205a3bf21a5c12d10790c0e181814f08ca0d2a512caf51692386c5b3434b8606053c8638a2500a6408c688834b1cc25a8476d8b7286975a841a58b589cc35a843148e612a8534463998d109d233a445bb50238606053c81190e510e143ae7708b64a1cb4cf40c85023aaca0c0e512805306063a2452cc847204620f64248122890f4a445a643039092289486388370e661b3c24384a7031e014c091830313de43e493a8763203a153c27785f526ad121e0c7848710920c0c50787628607048c0c7828922e627bc87c83d50606)) (q (ReplayFast.packedGroup 6 0xf1c56e92d706ae2ae41e6840d081e112c4a88d07244620ac56486ff018d0f1e3048aa9073604c409988271406330c02b807900b201dc02a80752d1e0d5c1e68f7d1f361d941e382388c1304c43048ab9072e1eac4134609873e0d521e1d007104504c61c2860907862b0406583d9157204c407895a08263207c04e807900ee01d402c809f00aa015c5548ff51f065a3461c93a101fa282c68b81308c13207c05086090dfe1c4c3888ad515923fd498386d125160e7c3b2879b29462ae456e8cc715691826099860915ba0d5c1e6840715723e94225460980ae01e402c807700aa01d4b4788251406330c1ab83cd1c2a21547cd8ac90eca0f1e8678ad48267210456e8255078e2404099898d106e2b6430483d98bca17ac2ef8abd07b22aa2304c823141626b4aea86230c1120de05080a3074205cc41d8ad517a626ac78387f90eea20dc5644bd38bae410433085f5158126364c68bd315b1263609983c71202027404f881f0e261c4456a8ac90f124a2c95796ad08822b045548ff5073626345058d170abb041c09b4133878e2ae40998ad9072e1574564860b15aa1e249578ef515822af487687ab941a22945e1460b8142028c389860b14fe080c50486d11e0e1eaa2aecab902662b64388855c82672ae4420890115ba028403c807700ea016402a80a300ae05cc56a8bd302665a343ba87f913d2330c6ce80491a2b2ad4623c84b158904ce4208add12020f1c12a817302652f4e4208add12020f1c0b98ad504aa1c3c5648133ad8e2aa40298e89158217848458abd0c6604ccaea4bc3883e56aa563cc4d14fd2a1e661892e94c7212455a49498f121de453d490192022ac248cc75d0de9240612a8849156e2ad23bcc7d1108e1d8c29290a9212d182e389860b14fd1d36412860b988e44622aec3970142027c4128a0d114a107c22443d9a7ce2b021e3c3c70e4e0e1456c43c7878e1c9c56c43c787b2282466d83c687b3015c02c807500ee01e402a871d24465a321e3c71d0dfe0954b80911904060f1c37f8357079a212455a884710820cac5628add084a20948a88c08878f032c37f9119013a1c7412a970100ae016403a807700f20154b46809f07b20f341e388291406282c6368d1702722aa40788abd0aba1afc2cf85790c13211c562455d8dfe028405187231cc22b521e3c3c7108e2b144248ab5108210941958add104a454475b43d98dfe4464101871d04aa5c0402b805900ea01dc03c80552d1a0d441ec860907862b04ad080f11872157473e460981961bfc04e809f014620a45048a0b1e0e345c09c8aa9073e2ae43918f4d15a90f663918ad50eea210456e43c787862b044208add0eea4abc56a43c38bc6176c55e80f115510c16673830485532ddc7d68b6a83ef298c348417f873a343a05ac0eb110e5262040c1f71a42330c1ed885701020dec1ec408199862e5c1ed88570a4202d4159802d0b3224fc1928899116622dc4758901123a2adc12a8ac713360aa40bf8081001607b41e083c70852059a040c0b519862e5c15983db10ae14842cc802d116e24744598901113223ac49f8325042a3854a7480bf02ce02040d68dbc8553001403d8007042a312c70a957283ef330c04c8b9707b6215c29080b5005a166419290130c0a3f0c9d68ac7133602d40168cc3172e0f6c42b85210566166444c88eb013224fc19a83b91ee202fc0b3948f1dc505fe05a8cc3172e0acc1ed88570a4200b42cc8bc31cf102d62cc817f19860f6c42b8b970a423484192834700560f0c356818903ee4c2c05a893f133610943a6951683ef0c94661893f150d02d61e18d21064a0f6c1a38cc310ae06245cb876503ee3d5404c8599127e164405a86090552278c1e381ad0c16059c47488cd01be0e4c1c78b5b16ea2c3c7ce8d548c1302d42c881890c3a1484065802b1132233c06f839321a22d6a1e1cd21064a0f6c1a38cc310ae06240158f550786164405a894919860f6c42b8b970a42166449f83251192233c47288990552278c1e384290c16059a1e1cd21064a0f6c1a38cc310ae06245cb852100563d5404c859913360f0c1c980cd15422dfc94c95c687870c946618b9704721d0c69083db068e3d5404c8335078652ec5bf43c399860f6c42b8189172e14840158599127e0c9491d8dc3113222dc47588cf123a1de4a7486290c1107de0bf83db1a423d5404c837b172105fe04c8599127e348466183db064a2e5c42b8f9b23521d94290877503ee162c0bf862f07863d541a3802b113222dc467891d0ef20e4c1c78b7f05fa2c3a1e1c17f127e330c1ed8f9b2352215c5cb85210b3218bc01688b7123a0f0c3058903064a266c9d690c682ff0cd45e989191a2a330c5cb877507b6215c8d48f9b127e05fa48cc3b9066a330c04c8b970eca1dd40fb8b7f05fa51320fbccc30b32026448c8a6116b633d448a88e5152e35341ed8857172e24fc6908325275a37140fb8346923335346618b970eea46a41ed8f9b10ae24fc68a93ad02ff37140bf92eb078607b484a89189b8b00b46618b970eea0f6c42b852123523e6c2cc893f064a226445b8ac711d6240c48e899b042a0f0c05f81ed29d518266618a9707b6215c5cb893f064a1644069899b02ce06b43044d1599860f6c42b8b970a4246a47cd8599127e34841928f55068e0e4c0158189113222dc47588cf123a) (ReplayFast.packedGroup 6 0x17161fa95f88b33363468295aa8abb2b54225c7b90e0e313c5d9440f8262027404f855c878f19841dfc131077d0d3607e971084c304c42cc8c7a849f027c051865d0c46456c42b413186f60e1c1c08ab115522ae49f4806982622b641c2807500ee015c03c805500b201a4516813115b21c2c450807500ee015c03c805500b201a451680a1013a04c456c870b2b2d04ce50589ad2ba9021e04e809f157a15e430f85e7010d04c6034813115ba0b9412a8133159216942fd8deb21162b14115c65d082104ce03a807700ae01e402a805900d228b40988add05ca2b543dc870923a227ac4e38e7e826301d403b805700f2015402c8069145a04c456a870902662b0456a884f00ea01dc02b807900aa0164516822b158a063c4e18ba3159108ae050809f0146188c32d89ed0d261d943ba89a715921cccacf8889157904ce099890f045604c456a807500ee015c03c805500b201a451689c31fba2b22115c07500ee015c03c805500b201a4516813115aa1c24050809d06e6565a099c13115aa01d403b805700f2015402c8069145a1c2405080a3026504e61f2844a826727ac52f413182622ae40998ab1027201d403b805700f2015402c8069145a027404f962f27222aa41bb8ac1020e08f471041398bae134a099c131157201a41d0809f014658bc9c8928715522b042fd8661031e2444769413186fa2f0c03a807700ae01e402a805900d228b4050809d12a2243c0988705159204cc101823d04c104ce03a807700ae01e402a805900d228b482f8dfd2d1d04c6487807500ee015c03c805500b201a451680a1013a565a07ccdcb0c3a143c0c7848880d303e40348ad90262080c02b805900ea01dc03c80552d1a1c441c2874c80d304cc02b805900ea01dc03c805501f25a3409882032d1e04e4115870f15aa0b9456e8fc5049e0b9456e888102e62ae40348ab0849f3a4c6ab8ac1069a2af2115c05700f2016403b805500ea5a3c05080a3223224344878d1f13d6495c56e82e515aa053c3b387f282730dcc87b8383155103e607c8255026204e438e86f91fee1f54852413984aa04e456c82ed0b4904e656a871d070a182a07cc05700f2016403b805500ea04ccb4782550142028c2618ac101f22b5409c8abd0b4a2b64389926113d61edc3fb413981f21c7409984a91df65a4492281390a1e2b6207cc4c315821c74098825501f22b6406288330dea41e40fd86cd09965c2c11540f981f204e62618ac127aa175c2fe8aa90cc241041cd8d35036503e655e84c3158215dc2ed8131251612f425782030142027409c8ab10452088403980e7049e43b45048a0119b633fc13085c5046603f407c424f86e60e5c1a98405157103e625e90711d8603e4064413989862b042bb85db095e04c410180a1013a0e443048a091402336c67f82610b8a08cc83887b3137104c602b807900b201dc02a807502665a3c0988ab102722b641278add081e0f1c5644609872243f2207c391041e1c440218d4322310f1e02b807900b201dc02a807502665a3c09c8ad902622ac41c8824f15ba0f1c56a8719219e1b4c3b284a917722af21e3c0a101461c4c3b48ac6849f04c4558813915b20e4402b807900b201dc02a807502665a3c1e386ff081e2b5438e824e878f0f1c56a840f8722015c03c805900ee015403a919f2d1a083c388874c878f0e4402b807900b201dc02a807502665a3c389860b049f01e403b807500b2015402b968d239a350c8f2413982722b741728ad5026604c4558805700f2016403b805500ea5a3c1e389eb13764794564871b0da60b9412a84a90b4904e609981311562015c03c805900ee015403a968f027201a455c840f049e220487d424f8266015c03c805900ee015403a968f0142028c56a814f0fea27a46618599049e3452207c72702662ac402b807900b201dc02a80752d1e04e40348ab915820d3455e80a10146103cb468e2315aa053c3fa91d723c9103e560813300ae01e402c807700aa01d4b478139069a42c455e434d8bb218cc70195d480d30f941c48069089504e603c807700ea016402a876523063f12098c13302622b6409c835506ae0dcc1d083a7079a2ae4554844b081e254c56e8f0702e60f1c56a413982622b641a68aa90272175c207860907423c72304c13315ba05cc56a83c713e2229455c83951785103e0988ad902660b94422840f15aa2ad455c83c7072a27c445284172b55103e2038e9a827304c456c813302720f1c56a82e502e62b721e3c05700f2016403b805500ea5a3c3f1814f078d04e61a68aa90196027404f89eb11be0e0c09c43c78142028c3fa91d10eca1d9c37f86d115910d3609896c715b104c602b805900ea01dc03c80550f565a343888133081e2b741e381312d1e0d341e18a0d079a22941a880cb06e6182441b47ab881e2b741e380cb0262015c03c805900ee015403a81332d1e027404f87ab260e0dcc413860b14162b5468b8bfd027203b455447ab8142028c37f871915aa1da47304609813a027c1b9839f104e346c554440f8c120f1c065813100ae01e402c807700aa01d404e809f081e5a341a68a0b141a345c452813915521eac1a8839f106f2f0c55c47ab879a101c2258ab88c130dcc1cb8351080e2ae2207c0cb013a027c4138a0b1a2e04e455480ed0f4e103638e86d0878f04c43048aa90736))) (q (q (ReplayFast.packedGroup 6 0x330c03f8009000e00145118d3b153a0b9455286230c1a183c1a7892f10ae1e043bf817d00210d3e1a68a8d0afe00f402086690b92264c5f88d3b153a0b94552803f1a1a263c4ca8cc3144604e2098c34d151a15fc01f803d144601040988aa50cd217244c78993198626545f88d490dd21bac35087b902730154311892f10ae183430782b50a2a05f4985413182622a841728d01153904c61a68a8d0afe16d401e80412dfe2a1409881390bae04cc01f80411a9243145484131869a2a342bf8130869b0d3455085df008200f433085c7007e264c5f88d0d108e2a621a6c34d132e24ec01f803d06e206fa1a6c6610db2063c01e80410b8e1784538834d2c5e0eb44218a9d14b62a944e18a90869b340c540413382662a846808739153909ce33085c6849f2a4401d8dff14e904e64e5897f1e3104ce2ef86d9103e01f4546857f0dfe04c626491c8816b175c05185df1511028e38e84c31a7e139c2aa8ffa8143015467f91fd02124ef443989a306c6478a04fc0550b8235a44c786271a3e31b46909262813b2cac59d927b165d021e39e933e80f32dcc1728b7480ef077c7a08d7e80eb17846f640698c7640a202cc0550052454c027405780aa00a401d8bde80ab04c456c809d013e2b140c78087158201d403b805700f2015402c8a2d00d22ab437387b915aa4ae405a409f8142021c560809f014615fc3308ed28143021c560813115b202745548133031e2b143348abd01422b740348aad0146176477389a9130a35bc39f860100a23a2c1a790fe826704c456c8069155a0ebc0998ad50e76559a099c0a115ba01d403b805700f2015402c809d145a04c456c89c314b62b22050c0a110862b1205acd63157102860988ad905ca2b540438ac100ea01dc02b807900aa016404e8db51459021e04e813115b201a4556813306e60e941d78ab11552028456e80c3031e021c56240a180d22ab40988ad902660e945588323075e2aa41b980a115720f9409c8951129e22f466183431b8e032c55e8ca5186102860348aad026232b456c409d80d22ab40988ad9016a2b0404e8ab106022b543308cf31c6e2b442128a62813b02d45608069155a04c456c809d013e028455c83ab049e49f41d98aa90bae2f4c083837917ea26a2127c0b515822af41278ac5109635e455a424f816a2b040348aad02622b6439480a30cd21764773886f13521ecc6b78f931f59028605a8ac101422b740988ad9013e107c1ba93c9129e09cc55a8ce9188d06961ba8d08816b04c456c85f502622b640348aad016a321455c40b581422b740348aad02622b64394809f016a31a45588323083e0dd409c83e512a2069445e861d0c660c7455e40b588722b740988ad900d22ab42fc85f115522af405a9491156102860348aad02622b6439480a104ba2ae44228ab5083633cc6558ac0826701a4556813119562b62050c069155a04c456c80a1013e0dcc1d283af07562ac45548ab9083e0c8c22489511cf62b6c984929d158104c602b805900ea01dc03c805502665a341278703159a04c404e809f078e2b0426183d9157a179441383bf1416196468b85cd0baa17dc1a643d980ae016403a807700f20154099968d049e1c0c56683c71582130c37f8e7d0bde19648ab95b3077d093e02b805900ea01dc03c805502665a340988825140628046618bcd081e5a3c127884b108a2b149d28adc849f0f641198131049d103e098882514022f341ec82331092093e8328ab4826704cc56a807500ee015c03c805500b2093c2258a2c849f01a4556824f2ae22ac4098809d013e3bec55e840f155217a46ed80d91a35103e8078598849f04cc56a81310142028c3b2855d159a093c4138a091e0e1fd43d986ab0b31093e2ae8acd0bae093c554900f1582176c207455d8eca04cc56a81310142028c3838c4d1765093e0348aad0e6e175c2f490c5157904ce0998ab907b208cc0988069155a157420f89511cf6341c98490fd15622af411388271d7e56ca099c069155a1cc4127887f15ba04cc1e38abd27962b02127c60b15ba0f1c560824f0f3e04cc55e82618bde12a4551413382621794319813321f9093e0348aad0636182c56e86cd078e2b0439883d90a0a4cfc94a881519c6098465b90df158a0f3412742619b4e46fc3248aa904ae0fdc2f58ab104c22ad2366c069155a1cc43ce965e8c1701a455687310f364c5c6dc83d900d22ab418d8505267e338c98b8c790c92437c1e38da715810f661ec8acd00d22ab4843859995820f1e2ef83c6881f4f5455e43d987b201a4556840f0e7a2ae4098855d12a239ec68388250e062b240348aad083e37f44388ad10dba1e2498495768abb04c45e1440f95aa1c1c55c841f0b310f6609880a1014615741ec8ab5081e211456e440f82621c6c0348aad0c122aa4098809d013e282c68b89ad081e03f43058136881f01a455686091552027c051860b0d2a1a5c20786590c662b046b08abc8c130c6c30443d9813e028c3668add0e1e280c5058081135a2ac41ec8695084a19748f08ac5108e2b42387c6cd15ba1c3c56a81310e37182c413470f826201a455680a101461c1c5d98a03141202047838ab10ff21d943ba8ac90e6e492a366c07900ee01d402c805500ae2104841968e8b3304c42cc460b80d22ab418d85eb155218261d48d26889704c405080a30895) (ReplayFast.packedGroup 6 0x1ec53a8a8500222a8403a8a8921da0c745408045069f0dec53c431d80220c7203dca8500222a841e3807b140243f203dc01115420d3c540807b0e222a445428005152a33fc0d281f4869f01ec37f801115421c445488713153a0f1c12a8a85075a29c42f48827000a2a549458011154217a401d803d1402282c67f8d1703ea04d41a784c30d56032c53c86f90faa4294a4a43ad80f61bfc0088aa10e222a443898a9d075a29e41e389b3000a2a540088aa100f61c445488a85127225fc80781f580222a8454485db03e90f1e008838515410eb69459659088101ee0088aa1070a0044550807b10490d3e0088aa1007600f42f4894080f700ec01f8a0919b609945058d1714022f345428011154200f41b8848106de29e420f85e5040629f454083f5007600f41ab9233019604d453840758e56010626185f722ad004601e8011151201d467f80411eb22a12020c005152a29bc1b9807519fe2f340088a89007e00f402086611f66172203ac3ad1502001454a872700ea29e41d08cb514de0f1c542407580222a2433083ad1502001454a8727008201d454285d921fe265c49d807b069e097203dc055150a26040088a890aee1764a868661075a2694509807b1446010455286331d163c7c9ef8e4710ae1a4428b9374878f004454480410bb20eb454089a5110221f454e8aa50c663c7c37387e71c8d01d60088a890cc2001454a8727007e01040de807514e10eb60088d63151109ce01e804104e50e26393834da25e326a127c439110d069620f91a480671ecc3554011800a4d2c54a4005806600440028a89049e069454887052cde29d2127c005151200cc008824f0d32428c548424fab1a273448981a5069a093c1a6958d139a24ec019801119120d3e1b989b2869b00145448033002259bc53c958d139a29d40088005151200cc74c8a711276244c01f803b007a0e0c1b6836f04ca0cac10181231fb6107c54041a58066004400290a3151100ce0198aa080ff00ec01e85eb03b23e14413403380662a7403f837b07020e141c38a79150203e653a804514e100ce07c8a71070e00ca07cc03306f60e041c28a791502011453a4033807e01047ae8a9101f229d401985d70bca2a14098c72f218903e6020803f1eba2a4401e873102620dbc240841f01f229e2098c041007e3d74548893712762fc45068d0d104e2a642f287891aaa2a12019c70b002200fc01d80411052282466d8bf104ce00cc6868d490dd60bd454e8a9915221ecc3c4910481f30efc5404011807e00f40088aa1034a29e41a7834d07122a4401980f9139a24ec1c28a7518ba04c21c4c34d075a0d3c0d28a7900222a840028a89007e01046a48bf11412227c74385eb07110d361d6834f034a29e40088aa1000a2a2401f8041069a2a446a48bf1141237dc5298389950a4f9c538434d80222a841a78a9d075a069453c803f00760efc53a83c7069a080c11483d90712127c25384a900e611049e18f8306e630721c4c1a514f20d341108229069e0efc1d6801115420014544804114f63b7454c8a850d421f0c1c443d9834a29e41a7928b04ad0e262f28990869b0d3c0d28a7907120d321e3c72f15390d360d28a79075a0d441b9834c877f0e7462c8731044e0e221d6c34f034a29e40088aa10dfe1c1c3858703153a29d45488227073a31641c4c2570f3a3f3a1a7c1a514f20044550803f00822a041a78aa507023d7454883890e0e1c2c54e882114e90e26540801115420e041a6434f8022213c442434d80222a8401f803d104a28245008bf1179a48c4ac6433d883e4e0218ec381154106960088aa106f60692019c03f00821c1c01941a5834a28045e689b2834b010401f801115423d74099ca91104e209487e85d70dfe431454240f980222a8403fc03f00821c1c3dc90bd1765004601f8011152201fc07c8a9d1386351455289cd10fa24ec73b8a8081f301fc0088a9105ca22045408aa5007e010407c8d49139a24ec73b40f9807a1c1453a95eb14e2076420f81a480ff00445488005151200fc0208a7900fe2a744408a8101f21f0c54c81331a921c1468c8a74826700fc01e89cd12762124098c37114f903e671d886f024619744258a8c80ff004454889c30f722a9443e8845150238ec53e401180fe004436c813101f2220454e87b910de19745468ba3031d03e601f8041025a048c07c8d0d10922a6207cca7915022a9436c89c5198603e2098c07f14f2004453a803f00760104172887d153a2a043dc870907121bac5fd8e5e80ff01fc55282e510fa211454e8a8123ce29f203fc6d900fe2a340c7801714e204c4417932082630014544803f007a0104660837307422a0420f836f126e39ec5f889511a1a464441e8a9880ff01fc1d08f21150101fe0028fdd151100460028a890022346453c4011800a2a2474b8aa50db20044542818f151a18a403f93eb150101fe74b8aa5007a3b12008ce97154a1cd401e85f11982252c1b989b315020c8c762893307ca1874690831c801326cc53c4007a2c608947b2400582620d34546857f026600fc01e80410cd217244c7899318da330c5f88d0d1532001455087070e161c0c54e8a7515221e249258ef514f22a1400388411549001e2ed857f007a010431492b71e6a0cf442b4005808200fc1a68a8d0afe00f433485c913262fc4686898f132a)) (q (ReplayFast.packedGroup 6 0x209c50589ad1406330c683843903ea097c1958273063f0f341fa885716750c7608491fa84e7209c5018c6d17da097e02a8005104e28045e692bb25c2282c4d68a0314da259c62a8bbb12b2235c12f8a4916062dac5dc82730afa44d40868f7e84e731b42cd86b308f2147c24c425f80aa00144138a01179a4aec9708a0b135a29b44b38959140631b496d8e470aee365c728866108f64b34050849883eb2d3c5ae8f6d0cc20532008c843001300ec0048011103e2e6480b811f087207d443f88271dc6282c4d68873082a21144828b2f24f22caa0fac005103e2e6448890170912209c5018a011416341c4ca89ad10e6268c216814d16ee2dac5ae920b1882022c199817b11e5053600289a31ede399a004c03b008a00242018de5073e07d40a682bd1a1d002680b803b008a047c40f8009122203445cc81f5029a280c1fa831f132a10bc16f83cb108a0574244934d1092183c71b8b70829b405c1cf80d11406330c0a6884503eb034480b800500aa282c4d6881f17323b8c439886f13462cdc5978b2d165610b43df87b7113649ac4b98a20829b207c4418ee310e6105423583cd07ea0272004c5fd01e20024220413399e211a207cc3c1079205f40d540d181a22c0c53f8b6681a343b441280b596021c4c5ac408b8af2187c2f28c7c80770e1401d407f80aa001431485790eea411c4298a1312ae38dc068407b99e211b201dc04500222c042f2803a807b3b8c57e403b808a00441cf803b00f6022c01e8b111b4a032c05a8823140631b4421804500fd02d6002839f008a36940658b0700222c0451a86ff266604cc58191e9108601fc80b89811eda028201ec08b008a01ec01d801101f202d44c78a0310461bfc01e814d160900f60228b010c6600f20a6c045073e04cc581859506be33a2099c4c31b0e1be201ec045160e1c3458680f9007a214c5098c53000a2c0451a8b0323d2198c33080a0807b2c1c580841d0d721abc01e884b23d22bf41959520816b03e40228b071602047c66180b5026636444298b0d083a4abc42591e925ce2bf2099c633160103e60228b071602047c584889f140602d43198cc310a6211c20e40b580aa00145808a35160a51a46c8845c811700ec1cf835301c6032c022807b160e00ec0088b01073e207c1a8820301162c2425e80b5108e2c2c34d825f161a5c146d9884316062c447b08eb506b633ca05ac07f18da280c41186ff0319022e583889f0d321c0c5018d9918da01fc42188471ec101fe5808b0510f6418a03dc04500760044580839f103e0d441a982210452032c07680e308824a2c586807b140628246368bf100fe512c0458b091be602d403e8b051e6a211458840b5893e1b3cb4b9137161633ec755408b893e1c7425e8db909ce0534275407fa5162c3424f8bc520ee1ee45858b090f263bf203dd28b161a208c5d586ff161236e40a2814d276100ee022801107ea2bf4195803b007f095c022840716220fd457e8405079a00fc50c807b0f3e44dc8ed8b0c80f7341c41186ff094e3bf45848bab161a15cc89e845e807f49fc580403b808a101c5888257079a2c0401d8b0b007e208c5018cc324fd00fe58386ff0e1a4ccc58687d10ae61e3422f403d960e1c3499992af161900ee5838e150d360f0c50c870d266625ec5868c5323d100462fe80f11bca095c004c4a50b5d00160088aa100f62a040028009070a0e1c07c4009800a00441a78aa0800b0044550807b150200ec05a8a01179a04cc5448005007e17ac53893e7001100160fa8a91151200f4552807b150200445508005152a022c3ba92af153900fe02a803b000a2a540998a891cfa19640fa8a9109860044550803d154a02d45048cdb1406330c683807b007e288c4978a8d196e214c42a886f10e63dbc31b87b32d9e29d403f87110ace10949714133816a280467f80111542177c13940b5826629d40088aa1104e17ac05a8a7082670c740088aa10e2204ca18ec011104a2a8201ec03b000a2a5401e8efb007a1e6c3c88a9d153222740fac03b1512001454a871d279500f60088aa1007a07d41c28a7483eb004455081f514e20d3c01d807b15024f84a9c8843151229f476f8a8c83eb00441c38aa0807b0044550803d14f226cc49b89391276336c4bf8a0d00fe29d40fa917914e107d60028a95016a09cc0fa40b580222a840028a950bbe07d203fca9100222a8438891d4807b01fc53880b5007e00f41b6832b078d02d60088aa10bd6311203fc07b1502101c6f2803a80f701fc01d80111542001454a807b127628345d693a1152212a405a407f94ea0c74538801115420e0403f407b802201ec550431d800a2a546b181f580ea2a2201dc011154200ec5408a85063a29c42f48399104e28045e6807b807e00f419e403b80760eb4548403b83ea2a74542801115420c7453885e900f629d401f803b007a1c344118a0114162f3468b838706e226cc09a8a7d14f2032c2e241f5950a0044550831d14e217a471a8005152a0eb45488a85007e00f45018a0119862f3467f81f5255e2a647188aa506e20f1e4228a7c875b0f1c5008bcd07590f1e542801115420c7453885e91c690c7618e807b14ea2a140028a95140233fc03a81f4875b00f401f837114fa01ec53a83ad18ba00221d6c07b14ea0044550803f007a0dc41bd8a7d18ba29e218ec005152a) (q (ReplayFast.packedGroup 6 0x15445b406180aa01820e4c0551165070e02a8bdc82b301546f3415580aa2aba0a3c0051115050e02a8005116104f600280551b7d04ee02a8bee826755e437140ed908650ea051c055000a292458c8b03167e4c045b5408980aa001458e96ab14a22d0c5838c9d170101ee58f8b0920962e2201fd20310a500ee0888b4a80470cac59c401f9e122f145974009801217dc9f3803b008a0b7c044801f079a095c1fa850d00461ab425380a300f6007c12b8045007600249f382df01120fd4011928b05be00242fb804500764f9c044801f04ae0fd401184a701462e942f2803f0e2602763858b8480f7001424488251812280c5bb8a6516ba2cec5c4808b0af217941958ffd13363c0403d86a5015e40fa011c3cd0b6a047c0118133104a280c66180ed013904ce77585b726624ba462540ed879a12244128c09140628045bb8b5d17022f342bc8331016d008e6298489266620945018cc310ae02745bb8b5d17122e04195802280f720945018a0119862f3442b836d162208f45c440238af2409a00fc39f06a203b403882df001217dc022839f103e007c11684a7057212ec245928b0a4613a41a981470265007e00493e705be02242da803b008a0e7c08f8023044207f40fd801f234e055403d84af097e050c33d843103860f2a03dc6590bee174409d813d00f635d20aac5f709861744aa481130cf5007e0fe822101da01bc04480090bee16d401d8045023e173c6f785cd003e12bc26184bf0286006421783ca8267220c17140ed81da00242fb85d102aa002404481330bee044c33d9011027a469a0aac0ed067a0022076c009011204cc16f85f7007601141cf881f095e130c25d84bf01da05540f080730b9e04ec902821f06b1055640f85b5073e047c071963b0286173c0898019085e11b42348313110503b61cf867b0b96077c0e4815508da11a40768da9110504ce09981e100e6077c04482df001217dc022839f103e056444182510cb219ec43984bf082a0a6415e846a84a30ccc26184cf26361d020acc1df011200242da803b008a0e7c08f87230e5e0c640ac846b04a219ec00c8333085e12bc0a142518bee12fc1998299058a20420acc3190e4600ec00486ff104a28245f8808903be07842fb8045073e047c40284571002056419986590cf6156414c82bb0ec63b8c128933a85330d3c1ac42518796007c2e8415990021cbc39185b5095e12fc0a1801905360a6412882f282670b7c00485f7073e207c09984bb097e136c071815902b6044c076801900e60c3410f846908e60ba4402888282670b7c00485f70b9a0e7c32c807b80f633c4236880908d101ee40f888300f502261cf808906c6095c00485f7075a0f0c1e380190b9a196418e831302650f1e2fb86730b990f0e08986750ba50eb600485f70b6a00ec022839f023e207c25784c3097601f4071963b1096050a1b1c08905be207c00485f70b6a00ec022839f023e01c41b18883063a494c1fa85cd095e130c25d814301c601f4b1d40e381c648140aa4363909600246298573103e5c1400485f70b6a00ec022839f023e0d8c0aa83ad09ce12bc25d8edb02850eb62b9881f2e0a00ec022839f091a14cc25388472666260c1a9882506aa117c50182030f66347c362941086c715cc40f97050bee16d408f928b028612bc277813d0ba1050e02a8005266620945018a01179a050c1958bc51dc6109405b92e10a9a002c819414396662cc475e8afc816f0154002893f06562f1477184251e5e4aec970854d2066021405d80b7123a266c7b883c9054e453a044c81f001200ec022839f03c2077c044970510960d8c26184bb097e00641898143028e038cb1d9333104a28245f883ad0ae63d2c2998847101e44f499d43ad84ae01cc10f835082870e7c22781df001212fc00c8313103e5c1442581e10bee0e7c2b983ad0cb2173c0a18f4b0a4a14c4a4b43ad86a611846cf8f7286c75c142fb83630ae613bc0a185d086c70e7c12b83530bee0d3e09d85d0866717dc2e9813b06a502260ef800905be00ec1cf8089063a0cca19ec5f70b990cce2fb884b108e173c1aa85cd2be6481411084c3297a416218ec2df00124f9c32c884b281a130ca068fb51dc639a2044c81f0bee01141cf81470276447403e91030cb2022425784bb01c658ec999882514123b8c5f8884b0ad90b7e4218407001217dc9f3839f05be21fc378835308821e842b9886b0a620c74482844d25e607246f7431d8bee077c0a3813b09d2173c25f867a85bf0c7420380090bee01141cf881f1b4a0d440a3813b0666025c25f9467214a40442a9856109d21b2c16f4333863a0e7c6d2813b03be00242fb867b0b9d0c760228009080e17dc01d839f108a21041a98351063a0ccc0498def2756072423443338bee19ecaf985cd01c612bc261822126662094a5e904c863b025ca1b8d3085bf1bf43a042b981c60d4a139c2df057107d6b098b668023207c41392232815002600480111c2e100c6f2401180aa0014004803b008a0e7c08f8439103e2e640088827140628045058c6d179a26b442381f5296256b47b6827325762ebc18e8b5d113a198437386390c6e1f1c94988f32b4d0c7602a8005179a4aec7b68cff25b64ef42bb8d970d521a8444d8c5512d20c744494273a96233fc40f8b9904bf206c3308cf306c6170a0fac81f1732) (ReplayFast.packedGroup 6 0x6444a889a90d2e3bdc438423b81b208ec928859d16be206c6558373075659ac1f28b408477261450c823b1f02372c5a0423b82962db47468b7282972a640a58b4110fa22045bb8b730c7e2d44244823b0e5a252c1d58c5d0bae2c6c4a68cab15da2d7c80b925110de31b44d38aba8e5b2a640a58b410c7e22042d2423b82962d0439683a11fba2a640a58b410c7e220480b823b0e662acc113825710de3f440a7472d82461cb46bc8b5e8e5b052c5a093eb25b918fe54c814b168221f44408ba2829710e4526814b16ee2a945b981910c7e031458d888b10e208cc3d990708c7f2a945b9872d10f618fc582814b16ee2dbc54e913115512a9621c8a9902961f8c443487b90f60bb443d8aa515d92aa658d8439149a064411e888a954b2dbc21c819112ce2d7c2f8863f160a08f41ca8aa51cf6271c7ab836f024603f442485d116e212bc6864aa58c7e2c141ca814b16ee25448c891e11542048a43dc4391532052c4438aed16ee2d442449491163603ac5b7814b16ee18fc5828395006e048c39ac43903224784550463f82962ddc21c8a4d2bd62bb439a8b1b0716064419187d510f618fc6994735abd62bb439a814b16ee0e9463396cd18d631642eb8489202e0f340ec8eb0829710e454e8e9705ca052c1814aa190922dc254cca991682428c54ecd6316bd2a6640f8a9d16e601e43968c2d15322c6a54ecfdf0fc630cc2d24a99986641a48518b5109122bb45af901717c12a567e98b7092931c644a44a9187062f9207ac0f50b612a364508158951344ec73e8c390e461f4c6bd44f5851e0a3427a4a8592b60b7a540c87d207129ae2128a6a94fb309415d4a798cb24e3ca0d4a75944213ea538c96b02b129ae5f98bd8859b17ec1668d288297030c17285510296014a531c1ad0c1d001e39b864d0f4e001a038c07115bd297e04685ac8297052c2a84a3f9a3a21ac7b2831925e1288e20380f710d6192c0484a2192da0b7a1aac0f10746089c1aa46d789561b5a4f8c0630b612756079960d00e525fe4228b2e80071c1c00187ef8f7255bc43740038e0e1ee471b800313aa1c5468389e910461a143f740038e0e25fc62f81b5053625cc16f87b91fde5a8c0018a19138e341c6fa835d1049000e42a885303160a9c28986070386000c27c497f8d421ee47e98ce705aa25fc6654201829e080236bc79d0dad1b6e1bd83230f961f3450c8e7b1a0e209441391790cda1b7436d85df057612044bd88d701760432105c20b07d63d9a10dc21b02fd27b657785e316c127ae44f8a8293972e341bd8b2093731db400d49b3a6663ada4d5c23910a508061008b8c932f214c8d989938ee61dc40ac498d9b5621ba4bfd53d13d1185630a861108f618940e44195832a03bc1da925292e34064b088b0e92a7259c72c8ce91ade107caa08a4112a6158a4b3cd631681243e2bf81071ac617842ca8a41121d2556844893292a70c8c2bf8fa106f2047c2f0811512a64574502898f0d321ee46618995027105364d4814c92a715fc674899b12f610b44c789a7022a05324a0cba30b4924e617482ba9253405c65d4927924e2d52489cc3d16c5243e6b7856280ff01fc5bc4563933e2864307860d1dc6158a482c2e302b1240615c815891e73354044407b80f62de2050cb0913862c1a002c0050141027e002809e80ab01545de48df80aa4c2a45fc0552061096e02a800504b50cee002805506751176002805508b922de02a8c1883a7001402a81d2916b001402a8d729167001402a8c289163001402a93d689eb015400284f49157015400291ac91430154002951e913700148e9489980aa0014a73489380aa00149ae488b800a015474e487b80aa0014494483d800a0154980483b800a393a41bc00500aa53d2419c00500aa25c2417c055000a3612410c055147d205600292769023001402a91089013001402a8da2900b001402a8bd49003001402a8d5c8353015400281a88fe7001402a92808fab001402a8e0e886f001402a84368ac701542b1401b80aa006a109c05504251eae00280552e4d1e36002805522551d8e02a8cf48e9b01545354741800a38ba38dc05517b51c3e02a909c8dfb0154b2846fb800a0154b0146e3800a01544aa42cb800a0b2a366c055000a4122365c055000a3c32339c00500aa4512305c05525c5090e02a82428bab001402a88aa8b97001478845c9800a390a11bc00500aa08da2e2c055000a56722ccc055000a389a2b6c055000a37022aec055000a42ca2acc0052531154e002805527a5149600280552525148e00280552159145e02a800523dd13a602a91a0887b0154002843c89cf015497244db80aa4b52267c00500aa3c52264c0051ce5126602a8005178d123e0028055203d11ee002909a88bf00149884457800a0154567444f800a0154565444d800a22fa225c055236d103e02a8abe880b001489a4403800a42821ecc05521710f5e02a800520a10f1e00290a68787015400283d685f3001417c43ad800a0154855436380aa0014888435180aa0014827434f800a01548b3433d800a23ca199c00500aa123a198c00520150c76002918e861b001402a903285e7001437d42e9800a224a171c00517ad0b7e002805517750aee002805518a90ae602a800512cd0a6e002805511350a6600280551169021600280550109094602a8898843f))))) (q (q (q (ReplayFast.packedGroup 6 0x207c5498b990bae01b45479349001203c42d7861d167e123425484a516c2004c5b580771606515c0088a030406330ca51921e80ef01441d191870eb500465b08b3f07021c440088a031a3e330c3628cdd0c7e43ba009cb6101e216bc246801306ae51e41018b0328ae1c445018d1f0d8a2104877406d866a0c8c1bd830116c201b45818711041e0864877884926a101c610f892280db0974191837b06022d84140807716ce2ec45018d1f0e1a1234028811f00e216b40368b6312264a5c36281b70eea080c1198b6b1eca054c1d492f88503032c03840778e7a1234191837b06022d8408f807716c6244c38188251406347c362820300e216b419f861d036e08ccb8383171eca30245b541b786f61c0c4128a01179a28245f883230dd24fcc1b484811f7a152c0d890dd11ae0aea03bc5ad00db1874252806d00e63d940cc8b6b142a4c0c1d480fd1d8a2cfa036c72b00a20c8c1bd830116c201b403b82bd07522cfc0a98b67062e0a041628d47101e132c37b4153967e12341bd925f17622d945008a0d179a22940a9930301fa386431f4153967e0734447863e80ef1274191837b06022d84119824902a62d9c5d88a01179a01da0a9c24b04921cac02884c100323d040a981b701910866750882480e31274252848d06460dec1808b610aea0e545b1807116ce1c3492f8bb1076647fc5b28a03140201cc68f8d21179a4d1c10182190b520a0c119824900ef120407e81e500ee38b459f428380a20a0c1d48b3f079e18fe4248b2c843316b442080e516d609241ed9547165901c61ca8b6306460dec180857500a2127425283b300e601c42d6821901c901c6252832306f60ecc039839516c60c042ba849d00e21e8ca618b5f0c7e3c8459f44c1898215c4277463f808e15c498b40718c3a0c8c5b580712cd60f6c51543b381de16b430e864d03322dac50a966b07ca18fa1cac32306f60c042ba84a516c21c0c1ca83b300e603bc2d6864d03322dac50a96d30c7f0ea459f439586460dec1808b610e0612345b3925f104a2d945018d1f252e1dd41ca4575891a2d841bd881f0e7a1cac7578b6716c62d7c92f8bb316ca280c6618049072b21045b5425d86460dec1808b610b5e032c1ca80510b562a8c12e922509e2040429680730aea0ecc3818b63097a086463043b3862e01441bd8323104a280c5008d21179a0d141018ca705022cfc1198e76872b2c0c132c711041e31da12ec5af01960c8c1bd830116c2047c37f83950e7a1c8c5818b63122608f4107908920c230444868933138a23841328be5090236b402681b10a9609721cac6ff0b5e032c191837b06022d8440f8b67104a280c6618d21068a083c5818eaf16be01245b58eaf0e5621047d8430189522e842d78aa30c3a032c86287370e5e2c0c5b38a7f1406330c6908beb0f4e44dc8758b6a857b0a0c15e828484770f9c9dd8f7c82973ce45b7407984760ecc091812d06022dcc03c8aed074e32c203cc14b16da207c180807916ee2dcc0b98b6f0766048c11d8b05149a18fc5a08e712b6e35041ca80370cca199c31b86e38c72240231fc30116e6093c7118b5087670c045b9824f16a2388c40f830100f22ddc1d98b1b1682052c5b6823b160a29340c888928767207c180807916ee2d045b981730e6a2dba180c24f16a2052c5b687e306022ddc4e18b6f076617464438d56876708ec1d992dd02962db41808b7713862dbc3f1838916be212486c43b382962db41808b7713862dbc1278a9b16a10ebe3df82de8603093c5a8881f060221f44228123075e23c469243af847604b2180cb41083e3f4c84c424f849e211409184251082207c54a8078849f052c5b6858b04762c145bb8489049e2d7c48890170bb20ebc5b983010eea3a5458d8f1f1bf2447c4378be10a9620ec67243af849e2d7c80b858b16ee122411d8b05149a0ebc58d883d17c22d04b178aec875f093c80b8d0316820e2e39c8c2c849f2ddc2c5848902962db411d8b05149a093c5a0883d06fa2c6c18080eb16de1a6438295b91a8233e4add87cb0dc50c062c5823b08c9093e5bb814b16da4e445b989c3049d09d638290b51135093e1c48b6e847708ec1808729049e2d041728d6316be17d465584c30ba249b42e681c704ea19ec2b093a686032dbc40f823b00f21ee41278b41108a3fc2127c23b0756322a11dc24f091208ea12ec8ad0575093eb36824f2d9a2c6a127c24f16be0c041d58966849f08ec30e8a4d018617c46188b77019609745b7838b16e62204127425d949a0ecc1d5824f8faa2d0211dc23b16a259b412e8b1b04762d4412782e50e7622045bb8b4107ca372c50f88a505922bb40c88fd485930ebcab3424f84762d441278b77018621f4164424f84762d441278b4107560c02127c84f049d0e2e0a589c316d90c0640f88f11ab5097611d96cd16a108ee11d95eb15d908ee11d8b1b04ba2ddc1d2830107661d845a085f515390c0611d8b1b074a0c041c585b5202d0e2e11d8b1b04ba2ddc422812305ca30ec43e9512860332ac5af425d84762c6c65085f516be3d440a58b6d202e09745b7830116e61dd44ed885284bb08ec58d8ca10bea405c2c589111ea20e940a58b6d0d32270c47b8b73134e3e047428b408477179c39f823b16ee0e2c1d5825c87172d041c5881f04762ddc03c814b16da095452686fb03b2) (ReplayFast.packedGroup 6 0x1c9c85184c30d5632bc37c87fb0ddd04e69a587270db20304427858b0c6605c409c8fe908ca212c051808919d601e448885d900921dd450c9053238a3c7c86d923d0056034c2a141398db2213c2c58633103e03ac05180891fd217642bb884b00f20e3c50b8595095e262484b82391356414c8e290db1432034c91e85428183030409c850f049e212c03c865d14b2093c42580790cba1cfc31990c1063622042eb8d9f1ebd143eaf5850e827316a4127884b00f2197406081390e7e177463794cc8bbb19742fa887321825584aa086992d0a16be2bc86331e42449457345a98b16093c42580790af2030419a81390c66213c03a82a9255e3c847c094252cf9093e427858b02460b042d4865d049e4d2c0c745a98bea13948608fe889cb0aa4a0640c18b1603040c7884b02464d2c160c1711dc5030603c865d05823e0443780c11092197465d42c180f245d403c865d2bd61cfc3198c690bea3c84573890f167d04e62c5943d09ca1f8c7c081390b5203147908078818b0b040c780c5280516a67c0858b0c66207c5738b150bce03ac0c78d19122205c44a98b3e82731ab42c586330a1e0b0403c85790cba3c8457392c31482179c06c8981130a0c8c86d8957143259a443787450271143e19a863302e2143a272d43d109e18cc2728887214630ec0b894030a1f44b4a488aa689cb50f439f884f0872138c1d585d70bea05c42d484e50a1e3174a0644e58b16063c2728e1a8b5310e42c5884f0aea5554272850e8aeb316477884a704ad143e5718b191112263cb4e44e58c66139406c80db15d622243738fbb1346269c3df833d0d21139631984e515d615dc41d8e4489cb0c8c3198be106f244cc524966b13523dbc1f582ed934620520d4c88121d1027e1ef835080cf2c645b28b6716062d8c1708a6a802f005c0d48659177e508a00bd441013e005c0d480eb164e2d740338b8114ca58bc4408af921f62daca59942305da2c44259c5dd1dd21d32176cf81013d06a604f873905da2dac0d48b27185a59820d4c01716ba0bb4b5b8b6b031e1d1c24480790af2019c5c08b890d32027c19a84e516224e243828f530926143c5ae8a6515f24b2c06c9669130235a46068cff09664ac40d444e585da2dac04f8cf31f025b02176c2ed002e063c3a3848916ba01e42bc806717022e2434c809f09ca59a457c850f90e658bcb6044e586460bb62fa809f0e722c9c7a2913105d9027e00b809f0552063c9fa42a9871236c204fc09f1096135c5b5409f96d6005ca598b9316ba019c5c080790f2e027c39f84892d6e36d45c4838f055212bc705438f931e31b4728859d0926200204fc79721c6005c2328b2716ba139457c80d91622019c5c0807916d652cc5c98e830bba1e5c1c7809f095e1c9c7048e9089cb20c45c9807916d644bca2142f7864202964d182de802f029400b85fb1c460bda22ac52502b1041e2a082b92b4902960838455014a1ca430b40a588aa041c00b80a488ab115458884192d65135e6bc812288ab508c40f886f0402211c40f942310de08045b580790afe095400b8af90bc2508c4249406820f041c9fa4419875617ec6ad4107908e041ca6a4017abd62c442ff8067170211545c4823d083240e44408b931a8a27149fa801721122c9a20cc45508321ce4a9444558e4e106658885ff00ce2e040de95672d820dcc1d38b2708322dac22a934b17111156191895517c910660de966085db0bdc2f8818f10ed041e424884b020d0b063998c151e91041ea3e874710dd019e03385f509c60bdca2495eb00ce17d42718b4d025a2cec425841880cf135c03380c5164e0bb4a598b5d16d6508cb5c81072d6658bc57c940708aa2f82083cd8900cf0bb426b8b6b0b4a50f457c81070582019c4c78c6d19e6420462e884b09121862160caf916ba2dac5a696c105822c9c4468be310960f3c09142ed85da135e26b8601129a54a45a68f2116ee3d248e3879f1de9135e5b58af92d66508c27185fb031e2d7426b8be1164e3b049fa44e389a6252c4a044d78c3a143c24444d18e0227144f48d4b1f5e4654179910c85cf0b9c32f42bf857e11b21d9d55d01a106fe0398257033a0d4a0b8d0171096048c1d98171283641dca5c417182e20ecc04c9017031e212c0b981232c6e1a320b8c0991c46213c5d183b3283e405c0df941b1386507480b8171109e04b42328a9b01310e5648b82de8133026480b42c1844e1ca463482c109c61b4a164c0d301b6241204cc3952af2213c443884b0246134439d82c902e649cc04c89331cee2f1411987b324364f6c3c794b885930e54427888709a21cec42581232af2063c16484d724e602644a7866109c9135e26896cd031d134642581232af2106c1ca884f110e56540968173031e507400b8f5710e239ec4a888470f8654221cac4d7202e15d41ca84d124e620d40b985fb031d134626883351f811346abc901722ee048c20d85750e860e54b36818f0d1a30d49bf88710f664b3c2688f308aeb135c3a1814f22ee55ec09144d7a9720ece4239016872b405c32c91770e4e135a18bc70b101220a2180c38116910af61cf96e0850701ac19e4157adf238920a9c0e5240a055a077c0ef02a50a0673e84c30cea3dea132c64d1a3909761c882648023177c00841b78e7a15cc278415387522182036d64b1431004e07e954c8023)) (q (ReplayFast.packedGroup 6 0x3d638e90c50bfa17ec2eb93cb09521b4c1018d550eca03d43cd879f0f12070411081fd03f604641da92bd0542212c0cf96c30cee05ac1e5819703950a8609694ef04a5070607a871d279643142fd85fd095241ec6aa879f01e616c40318353076e064c9aa87890f365bdc0ca88690192213408d84311381065617582a081eb1c749e590c50bf6355407a87a709525bdc7b285b101e625c43d285fd0da6080c0ca8dd5108a3bcc0e0419581e60b0c42f819481eb1c7486285fd0bf612a4b7b86d31aaa03d4110855f2926220c07985b100c606641a984d927b24bb423783b68b5312a438e8d55028a5bb42a795888abf1c7425486d304425bdc6aa92452cba16c4b4b96ed011903d638e90c50bfa12a4b7b86d31aaa435c83d84d9248a597407a44d98e3a24646aa425396722c4c59d8b35165a2b9451e85a88383032ca26834500222fdc80d419f9fc21c742af81c120ce0bc420a87b30df212f42618a5b09521b4c1018d550eca43143ae85fd09b21f7c3cd89af0f3e1fec3ff8253050a1ba40cf89c910f1067e0cf92f100765acc6ea83231d8d1ba6b1d808d13e20d4a35ac18d0de61be411086ef292a14cc369468d873a490210ec21d0e3e3cb233ac7d1101d053668381bf0299197e18d8ed90121193650189951986188c497874b0171185e31686168aa30b942a8464b84e60f2a18ec9a914323dbc347885310ae0c7428d84e68c8f2e5471a8af88c7f1d0c350919d259e2e1a313cb5b0af227d230cd5852a5d185e4cf8a191905180660d847a8bff17fc3168629148a070a2ffca4d16a218ec0e145e7872e1c2c11e8825179e4e02014c029005a09a22f0c381083e4c5468145bf8cb616fa2eec085124516be19184788b5345e41c98a0314163df43738cc31f8e26b41f587c90f8e1edc00e85c88a8713cc313860c88130ea47df41bf941626b4a56407d8812218ca5e887f0f66021ca5e82e50812150c3d9886300fa16bc2d4839f037e379437845afa97a0b948b584090a861ecc431807d0c3a21fc325852d2c2a202c2f286ff1046280c63685a9073e0d4c065859d17ce15e43e18b708b5304b442295828a87218ca5e87b3080e31e41fd8f170a5a560ca32831b156d102620487c30a851026a5e840905ca45ac43f85af2a9e16a463c807310d61d943cd942713062aac8ec8b1e8b5352f443f85a88b5f52f443f87b30b5d150ea5e887f0f66150caa785af86360ea4af28c790f42021a2a1d4bd05ca45ac43f82550a8616a63d0886b080e0fec78b8ab72b05150e204887f18f201cc43587650f36509c4c18aab23b22c82269ca01179a280c8328235016d01f643f807d2e26191a266d55316111166229806d08b2063c4d8445988a61164231c1711a051166427873f106a221c41c837308a6142442493cb047231fa112c22522c5114e5a2845308c62cfc22c95eb099911660368b3d0bf6114c39c8463167e2d149e58b4315fe1c1422c44cd866a01b459e884f213e0ec42848849168e3e8c4258078803b18dc00e4463968a19847718123109228ea22ccab70246212457f8b45047a0ddc5a38c431e7219640b889cd0b9e24ec9b14453909e01b459e8ba325ed0d2e20f888a85db0c8490e82b885c32c8406c8af285970ba44b740218042481212fc20f121506a6191841f2c35059e017802b0b4104e672e859a8183123470240bd816205ec0b2407f82ce239c16f406d8b1604e40c780790cba3b8c03681a9018204e403f87e30b16063c03c865d0af218cc091825f1432284c50e8957135a21bc43989a32ac2183430795410a8e06b434c82df12f6239c05e816500ba05e4154c1070d25097e0d48633049d01b60d4858b0272063c03680c100fe1ce403c8633185a58bc0968123049e19744d1858b27fe15e450c8a1d130a35bc4d68d9b197a114c53686991f760b2c15d424f909226aa0d4c0c1027201fc39c858b031e01e4427864f049e138c44081a90bae19742bc863310de1ecc7af831908c61164945807304be1d9449790db1426032c4ab8ea70341097e795880a80db213c2fa806d09c6093e09c858b0143063c03c865d1fd21974424955a80db17d4060813900fe162c0c78079109e01b4050939111e502867a2807b9e422d0a036c0c1027217d403f858b031e01e403684d31e422d12036c0c1027201b42fa807f0b16063c03c865d0af218cc34c807b066a3d147908a4115ce2bfc2b185e72b722614034859d0596035c0e4407b8d32030409c807f0b16063c03c93910b5e45d2036c07f0e721f8c2c5818f00f2213cb17913100f623cc34c865d0af221ccab680a100da49ea050c69907ca0fac57f832306ee083c4cd889a80ff162c0c780790cba213c40f85a508ca3cec1278a4f014234ec52a807e849f213c191865d0af218ccb3882e10bce03646ee966922ba377c86d966b18da1ad415983ed134e0bb45be4139909e04e412793910551093e060884f0b1605c41278de908ca0d2a127c171049e04e439380c10b1618cc075962f025a4ffc091884b00f2133484b8239135650b450c89851ade496c437825f0b4d133625784cd0a1f212411c44cd9e3e50b2127c1390e4e0304427858b0b4a138c075939102e221bc3d986f30dea133483c41398e4e0304427858b0c6604e42d280eb049e05c40518fe90bb22224425898f00f221bc7d48a16849f) (ReplayFast.packedGroup 6 0xc7e00f807916ea00245768557140233fc5af90171fad0bae33191b302961eaa169c77305623df20f1c6370ee23ada0a5c77307ba3df200fc33301ea0bac3a1807916ea00245768387003e20ac1ce8a031a3e330c1df814b16ee101c43f82d303c632420a5c84f063d007e03c8b7500122bb41c3833301ea1d0c582814b16da38045018d1f1986007c5bb831f883a26ac246861d2242122200fc0f5160a01e45ba800915da0e1c0a58b6d1c0228045e68a0917e20bac199875b108a2cbc79c801f20ca2dbc3d982332e05052e582807916ea00245768387066603d43ad882b141228045f88bcd063e2ddc4228b2f184e052a18fc07916ea0ccc0048aed070e03d44158a0917e20bac582875b109e052c03c8b7500122bb41c380f5105628045e68a0319861cbc967803b0d6a1ecc3e986f9184e596494584890fb6007c173831f085e0f2a199c0f505d61d6c03c8b750dfe1cec1998b7701d2209c5018cc30aea2c14237871116a22db470892cf0eca1be4377818c8aeb0bac3a1875b0e760ccc5bb807916ea03a407a88271406330c1ce857513562a24244475f80f200245ba40f580f22dd42f580f486672114597913d1ace1cea175cb7306660bac3ab433396e60ccc83b897e86670cd421c8b770e8641dc199475b895e01e45ba84c300122dbc3ab8aed0bd60e1c670475796de01e45ba873b0e0e2dca39dc07916ea2dbc381870b05430a845b6473580f22dd407488268e032dc4292886e8abf0b742af46f381d201e43808b7488971bcc5b7807916ea2934420884916ee2cbc07487350e7620945018a091402330c5f88bcd23663ee4668907f0572112c5b9874b16da1e2461b84b116091d2e66187479cd6226239dc6f316de01e45ba846f0e062c144fc8b6c8e6b21045bb80e900f22dd44248b2f163602045018701904a209c37f87030bae43145b646f38de61bec38046f78dee1cb64248b2e8e031b643a1884110922ddc37b8b2e8df701e45ba8e7d00211bde195842501d201e45ba8a4d1dc605d441386670cca28045e692bb102215b2379c84925422cba20ec07916ea2db45b8841d1fcd089639b82248de3526c52f46e980f22dd43888703160a4e9c5b7401587ca222c19180148d0f3cbc95f80ff027517fe19192ba8b5328245f88dba8abf0b54289455b847a2dba2abc0e900f220945ba45138eaa1d5c35385130a8a29c427c4519a6fa0b7a217c42f1e8d13665af807916ea2bb42838fb31fad11be03c8b750e161c445b7803b16d9104e18d839d08d505a60b4819487871dfc0e1433380f22dd4074882514123c1c5018cc30fc629345b890bf0ed23e6c7708ccb249e062c15685190c150bae3f1807916ea3bac03c8b750e262c14161c39d0ae90a861df8b048517336452f4277a39e0ae43b140e980f203a45ba426d8d3234b444c4253808a01de2fe80772bc507f658d807906f62dd20e0ccc90575067e145832d06d106661d187371c3d065e0c3860a83031cdc862416b879e0c941dc807916ea0e3421c92a51c7639c467e807f088e111403588a1119205ac5018d21127e0d0c1e1948903ae07648be416b80f22dd41dc8439254a38ec1e7838d1ce233f403f844702d6209a03fc3cf064a25444a788bd127e0d0c1e0948905ae06bc058817b00fd05ae3438e71165d055e52682b302b201e45ba86bf0b16209c5018c6d08063e342cd415196de280c6908cc30646054469e807916ea28045e68323257619b45018cc3152e31b42c58a4d02ae090466882df0bfe442c1994157949a01e45ba8a01179a0c8c95d866d1406330c54b8c6d090233442c582b905be0a640ac85ff11b23bfc429910b0a3e3c8c086415180f217945ba411980f22dd408c92fd1431046631d8cdd165e009455040f580122bb2074c37b070e0e0458d8aed00122d02070c8271402310477f890080df0ea4070815080c72d745ad8de3167900ee38e8d55279603d44fc803b226e01bc07490d100c610540cb406380de1c746aa80f5007644dc03187890f2212a486285fb27961b4c441811880df1c746aa803b0f1212a4b76875f00dd04664fc80e921a206640cb819f109227ba01dc0f513f212a4778871d218a17f42fd85d727961b4c10196f71aaa1d940b5924521a2032c82e803b023203a4b4b80c7139206040ca83cd03822e540ab8b26838321bc10096f91ef906560ca83ca83031c7486284a901ea3bc4b7b8d5502d6491486889f9023203a4b4b93cb0bfa41744e48cf0823300ec38e90c50bfa12a407a8ef11aaa5bdc0b5924521a241744fc96ed030201bc0318f690ab65ad41e5403b8076105407a84a91de227e438e8d552dee05ac92290d1218a17f482e93cb264a01bc0749697139221ca037c0f50e3a12a436984bd0b5209bc37b403b81ea1c746aa84a92dee05ac92290d113f200ec037965d01d2210c08c96ec80771c7486285fd095203d47788d552dee05ac92290d120ba17ec2eb93cb0da61d94b4b80c7082600ea0cfc46d04ee11ba01dc203109a2724441861b04a63f947ff8e71086a00ec136846c832f191481d416b8e3a355407a879f00c612a43cd89af13f25bdc0ca88ef02d6065c0cf84bd01d24344322884c833f03d438e84a90da635549678d8f0ffa3be20cbc84b02325bb40748169019207141e5416b9d864d3a08cc5570a15018e0cd806321a1))) (q (q (ReplayFast.packedGroup 6 0x3a45bb8013168201e45ba816b1636106c41381bf1ce233cc80b83d916da107457693e109a62c1220ec07916ea004c5a08e71202e196471d8a0d114a106c52681d91c5211241e883d31142056488b908c87b3004c5a0816b16361b5489343a380262d0420d887300262d0403c8b7505a60f4c1e8861d0836293432c90170cce199433f8683104e280c5068d1f114a38ec22482d111420b7c0ac83d90a4214745a8912716da4a5c84642d388364c5473840e980262d0420d807916ea03a4134c3d503fb4c4c43941eb8bd6373c72641e98bde45820abc5fd22c1041640b86b722d9038e14a80f8815b047c03c8b7516a217940098b41149a03a47c690fd07ce0fa45018c6d1986214c3bf81c9119a02b42cd95e70b4502b658d811f01d201e45ba8ecd00262d0487e8a031986214c0568b0507460f9c52683e90efe01844bc81c9119a056450589ad18da2dcc42785e5091a124c0fb80510e7a073408281e9001603748d585f701c612ec27641059986214c3bf84030d66201463e40ad80262d041f38a4d07d21dfc0308979039222b403c8b7501d243f450589ad1412336c2f28711015a081c0ab40ad83ee01342218268814b03c4a3c4083ade2125a032c32905d1007e427807916ea004c5a08b5109120192009c01f163601e45ba80e9015a2dbc00982d3104e28045e685ff00f207ac5bb8b7501d202b45b7801305a6209c5018cc3003e2c6c0fe8fc3149a2dc400e919300c225e405281c3141626b41f780830cce04121f7c10f0cca0b7a0fec01f163607ac5bb807916ea03a40568b6f00260b4c4138a0301021cb20d1c66726de21ba052c1eb16ee01e45ba80e9015a2dbc00982d3104e280c66191b5015a2dbc052866703d62ddc00f8b1b00f22dd4074801305a6209c5018cc323524b247e18a4d03861462052cfbb00f207ac5bb8b7501d202b45b7801305a6209c4d1801f1636280c66191a91f86282c4d68a4d014a0cc40e186370d1d029696480a4802719dc0098659015a415c5b7410f9406330c0a1886e8027007c58d81eb16ee043c2ab8a0301022cbc6618b6d0026068c32c8a4d26b248ec7e1815910921c02087cb6d0026025432c807903d62ddc0568b6f003e2c6c5ba8a4d0dfe1c447758b05008e2bb48bc8d070cee21bc95788b316e1004e32c807903d62ddc07480ad16de007c58d8b750cee19ec29c84c70ac207f45b683ef0dfe1c443748eeb160a08cc84b810f00ea2ee45768b5122f2307c0098a0087df07ac5bb801f163629342ab887310de280c16e8cc324764d647e1836b83860cce7dd82de83fb19ec2b080ad16de025c9a741f3866222fc34a41eb83d63b8c4bf41eb83fa02b45b78659202e39f480b884116e22d4403c8b75003e2c6c0568b6f0cb20b4c4138a01179a280c6908c6d0cca199c526832325760b7c15d88d703d6205c35486a72a1a0eb417980d3294e0ac41a141eb92da007c58d832316a21c5469086650cce198432c8a4d0f16266c2bd840503d6047c086836b090221b40f941eb96a202b45b7801f16362bb47bc890b01fa07ac240431f8986309a169c07916ea179437d8b50815b02b45bb884505a50bae37286eb0d4612d2169c2d316e202b44208b7685a7420c59741fd803e07f20a8ca7d08fd02b603c8b75003e2c6c526815116a20b4c1758a031412330c5f88fc319a202b45b6923b1f762262056c15116a20b4c0568b730e5e12a453d912116e2405c7d042eb80f22dd439a855700221c0c8938b6c85a718740a88b51015a2dcc00f8b1b1f761bcc03c8b75149a280c5048cc317e23f0c429885719a21d941f58ef511322db20a8c07916ea03a487e86d9003e054458d40af87d61df445340ad80f22dd400f8b1b01d22ecc5018c6d198602b45a8884f091202bc2f289d9141626b45048bf10e0e29346518dcd2352070c0ac82a105a63ebc20142d398da266c2ce86a50d460b22150c7bb0ce502be8118856815b1ee4056825500f22dd400f8b1b01d22ecc5048f071406330c3838439015e0af48d48fc305410af62b4891a85432934521871a815f01e45ba87070fe21d943ba82fd16d902b6582807916ea007c58d80e9176628045e68a0917e2280c6908707149a0c8c5ec823d1846082c1b4836d16e22db40d8844b0f723ebc56186a30b66154c3b2877b03920ba405680af09462faa116c0ff0a4503d615a894512ea0fbc02e818303ed007e15e8b6f003e2dc44248b2f1f76334485780f516e5085e1fa835706a60e7411640f5857a2dbc10b8b7700f22dd407480f5104e28045e68a0917e2280c6618a4d236612c43a582a0857b007c5b886d9042e2ddc07a86f6842f426400fc01f042e1d5c3af850700f22dd400880e9104e280467f8bcd0dfe2d7c80b8cf30dce258c11984d8842f01e45ba801f00222d7c3a183350872293410b8b6d1046280c5008d1f19862f3467f831f16ee03a44d58e1524ae0b4c0f184890c720f3410182bd0c16141c1958baf06da07ac1754217842e2ddc18fc01f16be35e44bf42178d5a01e45ba801f00222d7c19a8a4d01d2155c5018a091402330c5e68cff03c60c7c12a8c5d165e0cac8d9814b175e087c481821705d61aa422d8291122207e4120936916dd0bae8d9814b02b20cac3a082ea863f01e45ba80e90aae28045e6801f160a0024283831f103624441b6803b0ab5) (ReplayFast.packedGroup 6 0x5c41bb42cd908e0f62099c3a7026632c44438d28826702244f7817307de02241d381731d3204cc44382cd031e0ec20e7c6150c4218420b9c1cf02e60b94b63951088671d5427a875287e7210c00941cf86322cfc0b981cf1a050f6604483b1a19a004a1c5c01700da0224091948527f105ceb63838b02e654421c5c01700da0c645a78d5702e6221a1bbc08919750c6604484d682e70b940b9801682670b942fa8ed081d702248ac40c3810224ca044c13301d6211400b806d063202247118b00811304cc0758845002e01b404480c31c462d521b7c8b30dcd030e1b7837701d6211400b806d02660c8c04480c3109208f41c5884b122250e44cd89332c5e22421c5c1331c4603aa18cc36f066a0c64061838b1096004c1d89579167a110c21943b187161194025438b8bf60e2c00b88490632030c1ca808909c10e561d589bc87170dbc18c80890832114a1b7c0eb05ca005c03681330716388c58b413381860c64044813300260c640448b4510923e8c5a341498292424218cc3f301860b942318016837b0e5414940c38112212418c83b128520ec404480c308962d12061c0c3109203ac04483d92a9e0ec40de831905ca005c11c89830f8608f43828b472a9614ac1be893306de231caab43d9876206f4424831901d60b9400b8239018602244c1845919f22d1c1ec8afe88b30ec4044942a876303ac4408e9301d703ac05140c3863221240618fab002603ae4248cd68187030c04483b1109217c47c088031e2e3b2a061c3b10186005c2f8808901d63e0422c40eb863221240a78fab01d50ec6232804b08dd0c6690381bd9096004c0448849108a005c03680edac2a3c22044c849011212ec11c801705ca053c42180eb9e12004a044c0eb00760224051c84b002502260de84d305ca005c26c885314321c8404484390631022626380ed01d621241d88dd501123304191849301450c6642484d305ca005c26c8853143a26b439087e30cba3c247dd89a30f6613cc4408f3d0bae3c2c7af85650632202c3d8850d020d13ce26384d305ca005c784865d037a136439080ed01d621241d88dd5168e330419185a7014506f642484c709a60b9400b84d90c0a1c8407680eb037a49947908b150cba3c2419187b30b4e44ec05144d989a60b94311801689a7212426988432696291a269d34b002e05c452c44c781d62a6c422801701d605cc2e8441d967e045457340ed81d65b340758c172696212c25d80eb24fa03b400b841d046602643948f90883b212400b8013047224bc04c841c892735bc249441d943239ec6158873083a0c8cab644bb807603aa076c0eb01862124172814f01d9124e2bf811512f61a6c57940eb81d611960368845002d03ae075846e87e721240a78cf881d707c4075434d90de562c4dd88b283e343ec3938881069903ae025884916ae212c0098911169e03ac58b832308ca0b94b178017204a4ffc57481f11cb20fcc4da898e88cb012c0758b170646212c4888b0110922d5c5ac8eed0b4a2d4a075c84501d61192237cb3d0897212c79080128887187c59e4433abd644b220ece2d06da5a6c59f40a98a6a02a21f9c57f2c46170a1f7c2e528a10f66382843287a300ac0168348871b037c1a341d382462ce205bc4f709e62412056c38d258101e60e19344803f1a3c2e0853d03a5004e03c8b7500262d040568b1b016e2ddc1e8801f1bc50f4603c8b7500262d040568b1b016e2ddc1f285e0803f01e45ba85eb15da00440568b1b016e2ddc00f801316820f941c68dcb181211bc582807507a21b6c5b743d387ca0e346f188271efa18e431b8d070ee615740e193b508420fba1e8c01322e10f1628f870e874702ec186419181fa3de205bc0b712fd05d611d82b9074605ae7b790cb02b102b6009819100262d049da80ad15da02dc439887119fa05d40b58b7682eb004c5a081d900f22dd41cc85eb149a209c9898175141628341f389ad114a112416883a38b8a0ade9dc82b682d7004c5a081d900f22dd41cc85eb066a213c4138a0b141a26b44528449088e2284156894512ea0fcc02e818b0fda1a5a056c0b7165e211405641198232232405980dd030e4a3a059c0b32271046646982b921ba0b6c1b740e98bca31f49cd857d061902b603c8b7500262d041c08191066a29345bb816b16a212242f28d7d177205d408c81bf272602b442b83e71a0633f4074416b80f22dd40098b4103222ddc7248381016e2cbc52680f127c64f7430e8531245e528c0528203160a11bc2ab88731812280c50483e71986336c16785c5003a2a82074c8370b8a539446f40ad96ee12240568856816f01e45ba801316820e040748b7700262d0403c8b7502d62c6c05b85e50bd6177c5a88aed04a6578c58286d516da134c9d040b78746004c5a0807916ea03a45bb841b104e280c5008a0b141a06fc5e689ad114a38ec67980b707a2002a151c41b08be110c47381c305460f121e8c7b300262d0420d8a4d03b238a4224869707a20f4c17a82d10aca0cc45b9879b0e5e203a05bc07916ea004c5a083d9104e39c471d8a0d114a282c4d683a3037e280c5a8841b149a2db405b81d91c52112434b83d107a60b44450833102b2247c24a93b9060e1c442c940b780f22dd40098b41104e280420d8cf31c762f341d181bf1406002e67e832b016e002c18643d98746)) (q (ReplayFast.packedGroup 6 0x106635684d708323b8a3dec6351ad91e8e3d183f28f770ec43dad1e106311ec6679838a8f4b17f468547a3898e327a3d0ca8907151e5e5b38b650ed22daa3cac3b10ed20e9a3c7cb6b072a32e45ae423f896a25944b482f3047e0a6a3b1d16f11a11d861ba84530bca4f2c58b457586ea17942ba464d8afe280c3268771150d0df61c0837d082d1d261c581d30a0e15fc80a455186ee0e2c2bf86690712187c3a49521095e30bc2a846fd967e191c59e8577260912ce19586fc871f19a41c7430b8aee12ca182c30506150006193800083e3206c0f8474b8cc24e5232ac6270e95000e3b480028c0b181432a46518c0a2132327c6050ca1142e302864e82df1814285401382de004a320c6410025191632280128c87190c00945018a02004a3afc7e305c91bf640d882e871f15fc1c744b38cc212ca014c0290df90006000882086cb30341b245ff86f617fa18bc385062d1d6e98788aa8eaf18a446246cba6b21b2a3a5d6ef235d197e39e865e813f0f7404f437f86fe4d9a140c28120e91cfe2f495048e772a0c18147398e4621a239ad32906ed1cce3b58bb68e5b5c8c1bb4729aad20e52393ce6903a51c868d183188e035b6c1ca46fba06a0c0a37bc38929d910061c484008de71cc43da45438af2150a164c02b059108be39b822e808f1cac0234141873a0502374c02f0fe5084e01682128dcb51ac1ca40ef8bfa03ba260c72309811b6e2f7883e8d6f1f4c75946b58e6e1ef20a2c71d02891aa679983948d4f27b418146a599020fba180c301074d1a563ca96ac8cfb3e7c1d345b78b6e0dda33dd4a9072919deb7583748ce74d6c1c54647ae4a0f6231fd72103a5189eb6b83948c432a7c1ba461bac0e0ec230ad4bb0605180ea8e83768bf74cc41ca45f998a20c0a2faca1107dd17c65d283768ba32e9c1ba411182220f622d9d019082d16966cb83ee8b27186c00945759dea2c5a2b4cef5095217f4551879e8ac30c647d083b08627203c40583130741156e41288270e064f3c54f455793d6209c1c38af0802f005c8b54553802e191a2a8c0170c7d14f600b862680c7005c031453b802e272a29ac0172df514c600b89708a57005c8fc4519802e503a284c0171319008e00b802280ab005c02a4507802e467227ac0171dc913ce00b8ff489cb005c7c144e3802e5cc226cc0171fc5135e00b96d489a7005c4df44c7802e558a25dc01728e5124e00b940a8913005c7cb446f802e51c2232c01711e9118e00b94b488b3005ca264453802e2a3a225c0171525106600b8daa876f005c1db4417802e2c3a1f7c01714c10f6600b8b4a876b005c30143b1802e2e321d5c01707690e9e00b8b90874b005c44143a1802e22121cac01717290e2e00b8b688713005c5cc4377802e2d6a1bac01716490d0e00b8af68633005c5c34303802e2dfa172c01717390b3668182c18cba053a15fc017281e340a0f8c60d0c2606bc79b41a98c462c9a0c7c017172a2cec5c08d5f162105ce3818e8e82e3059430840a181424f8a099c01727065b8c5a54123847224ba075ccc31355035e2468cde818b0a6c4f240ab802e2e545b580112846364c2e040a58bd2166c2ce80d70fe502869ee8531014a3afc9f0922f245902662fe90c481131c0c0ab8b1c80db2ca45898b3b1bc6074a033c2bf08e1005e03380990112048c03680170b4a3b0409640178112048c04c83ab24b23f74160801680db019c03680a10762026404481232d5e49a409640a180da063c044892880db026404481230bea01b48608f45025901b604c81f10bea0224091806d072a02ac096406d802e01b44fd40678632019c04c80eb0742330437f8e23018a17ec0558ba327ce59c400b80a10112048c195842502662e145bc8b090eea0e0c64a8cc30a5601244c1814f908e004a099c0890246109462f80890246109419580991c46031407583a119821bfc2fd80ab17464f9cb3880a1161a2df411e8a91126e2fc46a484e5095e29e2075c0a101d503161c4809880cf026404480c50bf6026471181330156019a099c09909c640f2033c0892bae0264091884115020e5403340c594de0eac1d091588143106404cc099014255e41bb409982e2022409184170266028404c80c512a2466ca288cf31cae2baa062c17106ea022409183cf082e028418c83770cba19940628aeb029e3f52062c3770cce199418c80890246105c73d817106ea031477983cf117a0d0c059811f061a38ea0b8c0c50142500a0a7c07f1c7502860628089024604b405080990e7e4c8a050c0a1011224b204cc0890246031409682e5002e01b40448123018a053c58b8b3d0102106c4a7853b1ce202642fc81a8829f022417280170a120e9a099c0eb018b04cc062814f0e6605cc1d296cd18763164113818f10ce05c2062c14f066a0b341729207018a0e2a166c053029e0b342a88302859b2e8c181414f859a05cc044812313060f645a28b7915e253dc1bf83ef1612053c1728017047248420a7cb83029e2e147928e5287df0224091832b074a5b34655818f17ce3c145b143d987b20b340b980890246063c42196cd213e0dcc4f783b1065619f48f095088717005c1c5806d2ce905c60448123002e12240368b3d07aa337450f88a502e232ac6358739145d05c6036808902462cf466e8a1d135a2ba40ec93ff02e21a421d8c017074f) (q (ReplayFast.packedGroup 6 0xb1cb0281ca8137014439b809a806314b43b285310a6a0dcc01883a706ea0c8c1bc83430e6e026429787910f4e14ec10081e1081621944158051012e01d425f85f70632047450a84ef20220bd47c785650a9e1fd42c9853d13d1102e0f0840b012e0254979846c8a5f1cdc02886b5074a14e43d787a30a5e14cc51b4539a26e078416088731dc610540e983f908d912de21284738146074a018c6f302ee14b4a93838706f65be429c87650a6a10e429880ef0c0617940188791164e18cc7088a19143a341c4d6882326fa3eec2e8833d00ea49cc3484031adf214d4379853101de180c2f281e10a5a549c1bd87650a765974205847305ea00c458f8075096d1bce296952706f65be429885350f4e44dc593853b00062c7c38f80510d6a08bc6c580728813102c204452d8f3e1e743c4853b0a621cc429a831b012e14b4b7c837b0de6360c08e46f38a6a07841b98b190bbb33cc6bc841516260fdc234452d86e60dd41bc834303c20c3c3d88d830f690c3e20a842508d20fdc0e942af8cce199443687f7055e339c2ee8304850b1974311814c847f1ee438385e51d0e26449828d3b141215ec2bb857d0a92199c5f8823e82031c1cb7c85f70a62014429a83730d6a1cdc117922700e613c408084af0a5a0064893830f0c060a1488d8e86804337c4010447386e614c429a96f900a21cdcb9e952708e604741d280750f2219cc44e853a8aab182439e831b05de04743e9804689d71cf418d80970ae2441c08e40a780a25d3c24690ff095e13acb2980950aaa029a367c52b06f60e1c33b825315de4cb457a45df8afe177c50289a30cc64cbc8a48a7c8b6728247838a030e2a347c2c587b710e238dc32c81b51cfa507c34d87670d82289c602853f112a0b5454245298e121c1c20b4391866a0e442d94411807610642948519082114a63678529000e434425487370da6080c5d480cb00761064284844b298a209c5018d21068a0c94208917729dd1b3e01d84190a121cdc2548ba90de61b3c58f8b2324e634ea367c6cf07262bc46808af48f0f5be41ba837906851bce20c87a28a5300ec20c85090de61e1c868905d0e6e12a417e8d110a522724208478788321e8c3cb803b08321e8c30e80110f0e209a3cbc6f30a125be23c3c78729e61e5a3d1c3b110560e9a3c3ca031986214ca6346f38e6e12a45d446cf87160e4c57545098e6e026220cc7372795103621582b8846f02c42d0416986a60d5c11383b6816f10641818765107a05a41ba80b70442103205bc0b70f2a08042848394818f123477e40b7883202dc1d8883906ee20f43798765060609ac06387190d9e12343c38519046d1e1e38c86f58986063211bc38b0aee394411b89808de718cc30f83f3072909ae272900f071105a60b481d304d61e54422839484d720f420c83b1016e20e4063816903a609ac24dc65d014509ae20b826b20ae0c0a135c7e306ee0e2c28c83890aee126c11b8981134a2494a86826b0f621a3c8aa880884d71f8c1f787650c3a18cc1ca87870fe627fc1ec423791f61d144374169956e031e1358795072a1e8c20c883d0eca09ac3ca8395074e0ec40638fd280df078403740c7860608dc38f86cf1b2a105438f849f018e102c212816903a509ae20c8303107a09ac3b286f5082a1c7c21281d30d9e4a2c24f83f70de51bd63d891a5060509ae41e841906061d94ab883750e3e0fbc1ec884d10be1bd4119826b0696467c1ca484d8eca1064181883d109a217e3d9883e909b1c7c40786cf09964b3a425c017178a074a213c427053601544b9964c908f15e4051483d907a1b540e9483988320c0c41c81d3007620f600b8bc490731064181803b0da91bce38c82370de636540b446d587621b54051481f847a583a0dec2d503791b567d183188947128c36742378e3e22ea05bc419060608dc05b83b1107a00ec18c4237903e0d0c05b86d506ee08dc1ba812d07b2524440a8394846f02dc11b87950f460e5211bc4190606207c27283770daa02dc1ec834303b2206c3b28847045208dc38c86cf091a20e41ca83a10c665a0c2cd85651a6d20e64228022846f0ec418c91e106321064181881f09ca0ddc05b83d910360ec41f787650836074c4228395107208da423c419060602dc1d88765219e211a11bc7730ee218cc2cd8c6d130a269c50c8a6d046e478236ac6d5083202dc18183b10eca55c4423c83d0631207e40f80b708320c0c8078843802e20fe2638870907b131c8f0481f871602dc6b183d89013268c083449b8a36148428f849a8f0f01844ee8786816f008c422832306ea106418180b7073e4c341ca928b0f291b561918374816f1064181832306ea20f405b86d5072a1e543b28ef4816f008c05183b108320c0c21c802306460dd462e8417107a207c42283950f2a0e5431187710ee60c8c1ba832f065a0cac40d83ef0eca197418e89c710123edc0bb80b709ce18344fe885690131bfc38c8808907b106419180230872206c18183ef0eca0ddc2728845072a1e5431980a30cba0c744c2859b107312347fc4835802e3c22418c65d063920beaef9376905722741c548218a323e8240fc5d71742139226bce37074d106635684d70832205642281d2902319647bc48099e720c62402ccfd05bd200e3e38cce90034ed43fec52510e11fce43f95908fdb162c3edcc5309c9) (ReplayFast.packedGroup 6 0x1e1c420884503a60fcc212883500ea1ec2162c5f700a238cc16342c19a760c62148cd7903a50a3663181d2851318d431883f104a2251a13ec47b23e60ba210ad37d10de113443840e58f820eba053d37d1f760ebc4374095a6fa3eec43787bf0679008629a85310f0e00c4010804706f601d404a8b1324e60a3443740958a620dec0108787084a01d46798b18808f011c04a84ea8113028c589402186f60084a938b1f011214ec00180a7164d02261bd80212a4e2c7c8578849162500861bd8b1f00420f3401887870a6214d41b9831b01121bfc381861500a2155435a811d2e7a203c0f0857300e502261bd8b1f01ca14ec78b80891bee09f4301408994122fc4044943e81cb0dec01087870a6a1f8c018811f08721d0c07286150aea085459388231406282c66189ad19a23eeca6f82870ad2180a143c29b13ba0ae43198e11056a03d43c191b3043b0cf49dc40e586f6008429a87e3147210e407286030bca37dc10a8a031412282c5938cc325a62fc44d686331c2250bc6688fbb0f020ae40ac83df01e903961bd87870a6a047c21c821d1082208c5938285029d02261ae887080430dec51c8021050e0224072861505122c7c8a08f170f9a1f2c10e884110462c9c5018cc325a6215442b8fbb0f021b8a144c287004214c41bd87870a6a01442fe8075163235e45898289051b212489f40e5850e14c41bd80e50e621c7c8a040e580420a1c1bd80e500764502072c787004200c425185311b2a039404482870f660dec29a837306362034407887f0aca087459388231406282c66189ad10ae18742d8909309562c649398f870bb9022614387b3004214c41bd80310f0e1bfc14684a31b2a0394044803b163d0a3637f837b00621e1c29885350c2a19dc381831b101e2c7c2b8804685131304023428786f62f14437849b162509f6411821d8a6214d418d878700221cf430480ef18a635ac653811d03f6024c0f2d20501ca0792053c53100621e1c29a80a710fe02fe2aa8086814f0deca9388410a76211405f402186f6029c5938021043a210489f421d86f6029c5938bc5108a2c4a0bcd3bd1eda0b7a053c53106f60084a9386030f0e14d41b985e50c66364442b8615143226146b78d0710461bfc2e88075163249cc0538e8a8043180c298837b00621e1c08f853508720dcc18d80210bca0854593863310ae286450e8d07135a208c53686ff02f22c4c10e8469039a1a5c2b28555101d0876298853500621e1c217843109d505e642b8a131f7628744d6893d084a0cac5e28f7107821ecc16b880f05721594476869702f2076a10ac845042900861bd853500422c9c1fd82159626109404bc8730cba0fca010c60306f617942988535063600c43c383730c66215c50c8a1d1a0e26b441186ff020249cc6298555023a021c04b8461004104064378e550d1d00c63c385310a6a0dcc01881010636066a0f9c42b085a0d3a0d7c31b1a3a21fc204419b80a21cf49cb82c5050d040608083a706ea00c430a87650a6214d41b9819b035e07cc29d82010f5a141c10a8c5b00a21d9410e83770bfa190c3d285ab00e6123418a82c51fce0a1c13e89b70e5608cc6068d45063108761f785770afa15ec1c5807506321fbc2688d1f0e2a38fc3618a2704120b2c69c42158646266c47d88f9247e27a44db89d70fe238dc5e286c30fba1d545138ce7041220ca0f9c53100620404420819a839735e41c541af820213d20cdc46f00ea0e2c3d4815b9af2051642481d28203047c01886150eca14d421c853106f6549c51c8101164e3cec03a8b19002249cc9968d9110e6280c5008a0b0c7218dc1af842b085a347c6618cff135a07cc2e188550562205c5e5410180620deca9388410a76450c298837b147200c430a8fd31c6e0d6c1ae92730cba01d42fb8b1f1a8a08fc4e286031a3e190c9098e06817f41dc589406f8af237dc2f2861f1ba500c629880bf06f604040ad8789228214d4b7c913700620dcc38f80512e9e0874ac48019028a3d04037415b820214c405f837b2df200c429a913f008e3c5a080c0bf2df214c4080860302b615a4208415b8202180c05f96f90a6214d40779136820302fc1bd96f90a6a0dcc08087890f2644dc3c881e110e210542128b1307ee0e94236410190e214c439b80bf06f614c42128b130b165be4018853506e6066ca93815b0ce6008403a81df03c2040458f419b80a20c6c3cf8047023a07841fc973c82b702fc29d889d2a4d00862fb8051058e12fc0ad80190042066cb9e40bf80621ab4298853506e60dd4191837906860b0418d879b0f3e1e743c4839503c20c3c29d817706860fbc3b28255039610bc0e983db172e4f444a18873143206bc1468291051e21c467e88bd05720b7c3a888c911fa25ec10a8405017e0e320e5c1e106361d94234847107f21fec43981d30cb214644a181cb051221c400c92c5002d0b061ba8379068614d41d382c103c244dc29d82011e1241dc2394347885e11aa160c40b074a0e541d38375064600c429a83731f760d1c23682c1084a074c1fc913704023c2425b43478eca10542178fd310e621c467e81d3076219743e0829905be0f6c5cb93d1128644dc475891714320a940bb88bd21aa0d1a160cfd310e60b041d8440b8f2214ec20583a6897f044c163440ba0ee2052163c5f71afd072e0ef8f0f0226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c32780fb1d8643840c98649019102fe42280be817b19a430f90ed037e280c50089a3017a239c0bc40bf87e602fc07b8c63165903de37a81bb004203dc05f801107e61e1c77988410afe19a47f9869b133631ea07bc8410606141c3188135063202fc1c583770aee1bd404b83ef10fe14641c484130f6643cc0d780f706860dd447f874c8c631bd404b8841017e0e2c43f884507e6074c3348425026a0c643928a2300420ebc6478748882702fc1c583f30cd221141d7413590820ec441080bf812e1bd443f81bb026a1e6c42080bf0c62021a0ddc09710fe101c1ce8413192206ec0229090826b1bd409a8265812e21fc35e4135812e1bd409a83f310fe2104318831b0bde021c1328d1d0b5a4bd420a8c9e826b025c37a887f026a1af60d780be826b04d41f942f1864603646368d211b920d1490b82b10d7a100c8648158810f025c18d873d10fe354c63c80870fc221ac95482f12e1d04d642084e50c6204d407686310af2260c12a80210f22153c3c98aef2d5647aa3c9c70300b22bc23c8c0210af2260c4148a03133621147794135908204d2318c6f50e4a025c18d887f0986354c63c859f1d86204cb6794348b3f192486f8f78826b0dd41bb850706860c8c8f5405981b20c8c4be881d2cd231d468b8c870c6218d42cf890b0422113c02c80ff02691e1e6318b308f070f1c0e180cd04220d122c9c5e50b251a3e536868f0d22041c02e833c8edf00cc78443bb87763f4a018c32b0d3241fc982878b0af600c23b3c00b17891a9e591802100222d9c78488270afe280c50086a7179a3db462086d90bfe03123a8c75115f51c7e2f28a030cba187c7dd871e8ec72ec45018715161638dc513925f259219746034751a2822b0c58f472b95de04545b0461589ca00844138a0b135a280c4ca872b0cba187c71b89a30a861852396c82716b22cac857819116a91cae2728021104e280c30f865d037e11dc38fc0bd10de239c0724709a9de41aa0c8cee30cb2064237ac8410de70fcc42286e08dc717ac57a46cf8d9e208a370c65d28f51b7e39582808d93506c9d146a796462e142a4c323204d14060da854906c106c65b3866916b214046748cb923ea0b742a581b101891a0e58b85771631042e2bc8fca82130c8c085870d25b64df4a95869d05763094174918102123a8a082c2c9068a1ac4082448f8c3e15e42cd8b430702022c5b0865b022a123c66680390ec519de3818b448ce7187c23bc65d0af2280c5008a0b037e31b44ca84cf135a00e42cd860d1346487423b8a748ad713ec5e4856a8caf0e046954499904e28048b295610af2126430f81bf099d190e6be8a0d114a199433384db0c8518063e89070875b180434c8703104e28245f88a031a3e34b4a95865305760eb403282112041194e34c8703104e280c668952b260a101416f46438cca199c14c808511b2248c22481d90d06437463e462b967a2d54396841f0702280c5008a0d179a2294595957f1dc63d5c6bc907f1f72153400582b90c5500e63188038817b15e463680bc8c570764312c91f0891083634d876f041902f64ca859d017a482a30ac68f037e041a301c9a3116a25d443787c7141626b48bd420d841a1b0a1b0c4db06c106465008bcd03223cba300c8dd2a19025604a8690800b15dc7b680048bbb00bc015802d268e28e22e6c6a5147116962d28a48889b358c5a744338b9a535c226889d08651136a0d844d166d173687894dc8b870ca437495cd0d89164e10785790d3620a45da8a03064e0ca468f8c6d0fba1b142c986e8872f0e5c90a45938af218aca71456dac2a55fa1b2cbcd0ada0bfc67e83211a8259dc1b482bb04821b8436f86dd0c020d922b6cbcd06424aec2b6457193de280ca3682ff0af25744ac1454fa0b62c7229ec373004249041be453b96ae1a6c5a9453986321ee441f452fa4722c3432b8b848a5b2d3c8398b2a889311249db84468a0328145b344f9ad4e33e227ac3811e4d13ae2bb8004821719c408591f4818b03143e744d18c564e1225fcb4316f63d0c5be4065864e019225bc20926c9123e0eb86250b7d11f69578b1e801b003423e848e895744fc765449dadb25164353870d2011107622588271cb61072238cae5022a2cb2230cda10d91102e44a87588813102c2048b3e812f21144f78096889b39c487a44339c7a2cb2218ca25166d102e334956488132d947a18b6687f7140404643f78a320e04abc437d86fa55741ec43f1836a4e320aac3ef0576055461284b50dd90f061bb85790e8602dc1f788f912f621e44eb899f08521d54219862b02790ebe79481d2871b1274b76437b8e6257da1bcc71d0de90d7e6b885cc86bb08e418183b10ca638421adc06f07290c563ac87550f8e13e20add361011904ee3148e4a806304ec15d837111ae0432010c5310a6a056c01080310f0e011c163883c861f3c245e28472858f2124162c1d318c6053a0efc1df097d056e01082c70f0e14c40ad8201058a11bc03a82cb8dce0e2a162c02102b6080405b853b058e0e541d387870a6210443018e370a320dd419183ef00ea0c640a8c6a11f1618cc3338665143221c475484db138e10ac0a88d0c82b7056c01087870a620b1403a8518858b0e9c18c87b9178a0512160c46d07f20b120adc021074e1e1c298815b00ea0b020adc02102b60e2a163c0210a62) (ReplayFast.packedGroup 6 0x2d74522807d16aa021e3818825140628245008cc317e22f3491d8fc319a2058a03ec007071213942eb8b5d148a01d495784c316022d5c7378711069900a6003800516ba2d4c58b8a450fc6209c6838135000e2d7458b88271406330c7e19359148a48ec0e18921039222b40ac80811656282466d8d211a3e10e40258b012ad61c448e1804d2e6a156436285af02f1001600387e303f200145288b81286243f42f28a031416378c6368cc313b226b442b89ab10a60fac3a188df1dfe147c9dc81bf14da2d842d192af01b22de4a6f833c800b179403e8827140634846618c6d03f20014014923b02be538408281610e06444c5a24029800e209c5018d2118da29945c48b4d1a824ed41d6400580fa209c5018cc303f200149fd8239104e280c63692af0b4a330c54b923b1a0e03dc5004005800e01f44138a0b1a2e280c6908c6d03f229945a683230052001412a80750baa2be203ec1f900fa17943f180070872209c5018a0b18da330c69089ad010e48ec54b815f29c204140b08703273a2ee49ac81bf14da4ab403c80d9117e1a5a0b0c161104d057e00388271406330c54b923b18da206440d8327065206bc3748703273a166a043c007104e282c4d68a0917e2280c6908d1f14ca2e2438186992a563aec191865313364b44333806b037e100c865863502b101f62f2800703f2209c5018c6d198634841c294e1010e086491d81051336057c95789ab2b5a164403e4105902e1a7c082415f800e330c96d899b296215e40a789aa810f001c21c8385010e209c5018d2129c2282c4d68a01179a07e400292af00ea5bbc57c9689133648042ff92bf04120844202819105be0a245364005800e209c5009423000a2daa043c82714063484a7081f90052021c95782391771021e41382e1104e280c661923b1a4231b4a95815f010e041634e8069020900a6003882714063484a708a0919b631b42fd8b11271254ac12e8341216a3a04a4e94a701b61a74815855900520ab41644385864607e2170c7110e962c0a0fcc007164e28e458e8bb90c6643f42f281bf04721e045018a091416330c5f889ad10ae29b40fc83e90876226423e8b1883f3001c5938633141626b42f28a6d1406330c42b8a0917e22c743c08239037e28e43f1874b16324abc2a78b1f1d76226415c91b301e9066e18d83a9033506ee193881b00ba2a5c31e80db037607e2132c57d08061ba40ac85a3130e564a10cc3ed0c7a036cb3541bb87da18f40dd859c83f3353c2cc41bb931626146438a1906921afc42d41af9a3e31b4661952b133648ec54b85c283270fb4604818923fd05e6030815912c20b8c24b84b682df1a6469681638cda22620b0ca032a56057e4118a03198648ec68f88e32b260564201930506521ba4aed9364812f025c411413d91f626dc49285970d8d04d619d8b3c81f7209c5008cff0cc6038207bc0f706762cfa07bccff179a15dc77f93bd0cc6070c2ff82de812f1174501407d8646330c690878b1336009490b857b120901be8228f6b277a20da003c84100de01f404b800719da21fc379400787e6001c1d885070cba135c04b806f080e01f4422802303a6379407b83730686109432e8dd9071631cc01e40bf8e0a00f65448318800f01f404b806f080e001c37a884501ee37941b9865d007a19747718ae5017e17ac2da80fa817f2cb478487b32276560a03ec84107e6211437080bf108a008c0e9865d00fa10941d8813500de001c3cd919f10b2088424683790aa104d642080bf0a0e0ec418180bf06ee001c20b83ef07e6211430f85790cba008c0e983af12f623e43e487c7133e150c0af813d0c1a183c27b816302c2015422b823503f103ee59884711cb6380205fc09700de02f4422884107e6001c05f8c6315f902fe1c2865d193e3b8c7f99619147a03b205ec00909c901be0378007108a116203ec0bf076101be37a806f0a061bd4037879b108a0fcc420800700fa13941c48575201e02f203ec845000e3cfc42283f310820084003865d156e3fcc2e680ed165501be003806f108a01f42eb8f3f01f62adc59840fb908a3bcc4208021000e2adc59a8afd290e1a6c388821880fb0fcc4228787000e3cfc42283f310823bcc0108007012e10e4427865d156e3fcc2e6882715fa521c34d8a0314161c44a028d991a4226b403e406f80de0fca043d1e9041e5272037c06f0022021c1dc884101f501be37a806f0fb601bc37a8007025a4abc07dc021104e1bd43f180fb0ce62d5a07dc021104e280c69085cd000e025c21c884f01da2c5c5a98b010a760c8cab589b9155503b632e882710de1f1c4d18a03132a187c2bc808b241618340df845b016213dc49c406f8dea1f8c0108007109e4ccc037874301da17945228b1716a62c044938b55064604b4b868aab2ad608f421e825d14123d9c28f8cdb0ace061c38740ed800e4ccc01088291406347c64b8a0b135a348437a806f0e861f8c04b8439109e1974339812d162e2d4c493956b0d864d94191807dade2006a037c0072666025c32e8f0900de03b426694271e2e01f42c982e080df3c24037961481ef025c203887f1bca401451f40bf8632005c35083c0817b2adcac18f08810f0044003812d16262cb459583910179001e04b86f5017e1e6c3988d9510fe210418d850518260fcc0dd8d5304ca31e40b7886b010e)) (q (ReplayFast.packedGroup 6 0x248c18481c903861dac5008bcd1412336c10782631ece19b411a885105be11ec33584ce8173001c4128a031a3e34842ee8a01179a10e436c9389064619b4096801b0cba1db428f852119ee133a044c0070bf614ac38886af04721dfc51a92af002202e458140598312062c1a4404d800e1b64002858b164e28e458e804d04aa02243f180f700b210e40a784aa80b33b343ba8bb11406330c42a818b26fa28247838d1f0e1a18dc7dd813d00b20ac44ad8f7481ef3b343ba8bb11406330c42a818b26fa2824783870d26be18b407b81c3027a0c8402c40f79d9a18b45d88a0126fa2f345048f071406265468f87750e1a0ac415692571c821fc440b88190d3a4b8402c82bb12da0f1c48484fb23da0da41b6886d208502260268005011203dc58a8d031bf6500a07bc00716462c9c023813502be001c591804715c610e459386d90c4218dc31c88271efa280c5008d1f0e2a33fc7dd80f70e864abc58c927320061b9c4d1854b018903de58e8a39000a162c590914301ee14944ac815905620a9c20586c681ef2f143aa82a70c150226591800501122c5442e91ba8113001c0268b270112011c07b815f90a628646838621104d04f64128a01179a280c68f81c30c16241c195842520ca4aec0cf82448113001c026831b08721c9458e8a39164e00143b282390efe19d42b281a90cba022435786df08a62c6405cc0b9104d02264128c09141626b477186930306139a026c007163a2c9c002858b15f61c449118a091e0e01343ba8ecd01123d343408d028113001c5938ecd15f6488c5018cc30eea21540c58a3926fa347c388863725923eec09682bb0c1625741588f74809b01340968088826b001c5938109829e08e2026cb1d15f61c4436c8109009a2c52084c007163a2bec3888b27021206a475b4109800e10e458e8afb2446282c4d6871114722c9c3bf80f7181204b4273865d1f76060c082c9a3055103de00381a8815f2ec45018cc3009101360038825276a282c4d68a0319862c9c0d4865d1e12327c9d28c091346031421f915e800b001c002804d08de0084003804d06ee0e541818005074e0dd405783d9292213fc1a1841700ea0afa057c007009a0c0c1ca8005074e1dd41bb863310a628744d68a19117a26141ba83ef087202bc29583231f764df410c809500ea0d0c27280d9121629b41088362812b001c1ca83770c6614641c4815f012902be003804d06060e5400283a70eea0ddc319885314363c1c50c898513760dd41f7807d06463eec9be821900b2070c3ad863b092a15f406985a080fb0fac108924680b30b7c072854123e101360038005009a27ec0038005009a0b9402c8b8128622c745be8b790bca37dc05788e31406330c6e6800716fa282c4d68b811406330c4298a5103860a844b28a0917e259940df8c5f25925a3416c82ea80b3001402680590042041417285e501ed0166002804d004201f2026c021000e01345ae8b53162e00145ac8a451d9a2ec431b8639140628046618bcd24764b240e185ff06650136002804d163a00840038b81286217945be90fd1406330c4ec91a91b9a4b240df937d2d190136010800700b2001408285e501ee209c295870d14060134a9f8cc3010201d45cd8615014501660108007000a189c08286e5140654ac6908c6d0bca2e4c53292c902120c8c7dd937d05be1014815950d13361e0c02c4109800a17940268105800e2c9ca988b2280fb001c17288251406347c64b8a0917e2430c5c493f310e25bf443786990a0101660038a650c4e2e4c57c8825064601d45018a09140223ec5889389156e347c6908cdb24861ddc12e94a701b6096a026c005104e280c6908cc318da1b6402680f724761c3403e972916cd01360038a0318da16945008b9316d64ef408440058042013400283d9059a210c0028375000e0f641ca83770c66372c50c898514660d0c1ec8c53057d0136003800506ea0ddc02684e507120c8c21c83950c660c0c3f187ed06321a6402c84170e7a0c6c6538203058e02dc4d5813d1432163445e834480b31a64adc820f04e901360038105063210e41ca863306ea0c0c1f787e3009a105c39e831b00b20d0c2aa819b00a218241d4811d194e203c9cb82471c72080c92485652bea35440e681d30d2e212407589a680b3001c1ca832304320c0c34c863307de036402c966b0afa15ec1f5813505e224cc4d392bf14da136c1b4842b00aa0d8c6389216826b001c1ca8633064659ac1f583db04320c0c34c83ef2b76537c09a826502b21d0c10492170482245412c892a809b1a6431995b9041e1c14add8161043242d40e481c3121a269c4e288ad124225dc9518a6d238607dc16f81d10099058640d8327065206ec3748f52820b001c36c83950c660dd418183ef0fc6041420b83230432011c1a180d902be4abc05b8507135604d47548a190e2e15f42bd88bd139e485c171415f800e0e54319851917c20e2a023c19b008d04d600383950c660c0c05b83b10a0e0d743998ea90afa113a082c00708720e543198303041e0c8c10c8d5907d6041495789ab143222f4629825f068504160038323072a18cc1f78519071615dc185883b0d6640ac4d381f310e503de4138a0318da3484661923b00fa347c2ee816080fb20640824029800e3eec532942309d62daa002c021000a2c5c5a98029000e) (ReplayFast.packedGroup 6 0xa6c15d89dd00ca266c968847b0412574c60540ad800e1a643818a65064e082490b80ad0682302c36281870789048e176815901cb0fa483e4083979a12c200dc01b009a001404180e50246053c0bc8b7b02c238da0bcc0070fc6516c12a94c90e1a3b345d886371406282431c8d1f19863c1c3ec91a9043e070c49183050ff21a0405341238106053c09141618cb239f4a0f4123800e013400d80e509b220945018cc32352347c3f180050b16516c4d587d91f8618dc0e4895d024616cc5bd4123904a280c68f8763041e3dd2072c0070106006c5c08bb11406347c38a814f000e2e043f18b8f0caa3b245138e371fa60b542a2917f036a2882041c01b009a1b64002808301ca02bc52886df16c23c2400887c10f7e209c5018a010a2e265467f800c81cb13644128a03198627848d48049104a282c4d68a0300b229440e186230cba3c2454380e50fce56fa041c00700361f8c5c08bb11e124d7c5018a010f6655143e0899519fe2e3c04180070db224c45b58d790019020e00395a2801b327c32e857f001a4f9203fc2150fed01663bd862d1d6d011e5e6842515a621ca00dc047003600140268059000e2e4c5a483e50dbe00442f08de280b3006c02c804d000a01fc5448011104e280c04080a32c6501fe00d8005000e2a24b59405f800e2d345328b3b29960c941e78e3b1ce233f403f95d9077a111c16888a1123e0c1c02d805f0556230c1514047800e006c02c804d0db2011c5288b811686020c5e081059432287c45e88a5002b107c00a4083800e04245c0404780b2011c0519502808f001402c804d0db2162c02381091512020a023c00700b204b40518b3a80370164026800500362df454480071702294421c86d916c2507c00886e7104e04245018a011416341c7be8cc3179a33fc7b689ad06de3dbc1f5885319e617fc062863703e6152c92a401b803601640268047020a05840bc8123104d05e6501808101462cda0b0ca5d0872506c0088b67104e1b9c5018a011416341c6618cff135a3dbc91d935910e6268c0ac8f6d03e60ae42a59002820b00145448011104e280c661923b26b200444138a0319860204084885507da17340ac8a0b135a280467f8bcd08723eec2ff834f05721994437854b24aa028c5964047800e006c0028b931512011a06fc42520ca33f40cf81c0808f001c39280112846209c5008bcd19fe21bc3d98047000e2dac57c87292536400a058c2090379006e003800500b201342c5801b17022df458381091512001c5c08a5116c2507c00886e7104e3df45018a0114160fac1f68cc31a4233fc4d68853134618dc058815904a21d042c188cf1cca037c2e48d2f0a9604842e340b199fe198c620968c8037001c02c804d003614ac5c98b0d104a280c68f958b029e2e2a00dc01b01132a24002401b80b2013436c80050b16006c08480838022209c5018cc310aa214c0c5923b141626b45008cff1a3e02243888a351606020c9ac81591eee02c436388170d3a4cba058c2090d620cdc3a0899a811300444138a0319862154429818b2476348468f85dd01122c0c10792d9016102264138a0319862154429818b2476282c4d68a0119fe2f3468f808308c21b041048337102e1a749ac86630f55020e0c5851d039219844ae8ccd0105006e0038011104e280467f8a031a4204b402c804d0db24e245b5942310de268c00d8701102e1a6c3318c410189006e0038a650872053c5c7876d0646006a02cc059020a2df439286d9000a0a04003865d170229445b08089002219344134105820a209437f8827000a0a04008412380ea1b8a082c007020a016402680051406282c6838cc3135a05840bc8725074224bc09187650fa2202c2b28a89031f0044785417994ba058e5a492390ab905860828a03198601640028161274a1b7c3534161800a2a2418d87251e12004464f886d0203282c4d68a03198624bc31187650201057e67f857f0cd22814620866313460312082c007000a2e4c082815f104e19ec62986a882bf001c5a68b93027a2dac62992af1cfa50243548b8f0cb2180a09ec007090d04160038b9300b2041441380470d5104160038b9300b2280467f8104801b00342ef4135940215fc3348b9f099d04160038005008e2be408a8a8916d5016602c8135000e2df40828b80826b001c5be8b810db208e43a192af0113001c5b086690afe2e040088623104e06fc2678a0080b3016404480f7020a14aa05cc321017104164978f0914321ecc68388272276004207bc6231d6d02260038059009a17ec58893890e02118440b88190d361234044825c816307244ae8f748113032c00385fb104a28045e686d9000a197433688a3099d0166026808900b208e4058852b0e221abc57f8a35255e2c0c2bf86cc81631b644128a031a0e347c69085dd067620945008bcd15fe17fc07b4059800e02240268a650bf64e245a68825031e280c5058a0d0772347c6908995135a229419080b1027a04d40eb80590cba041209ec007169a5b0499c40b180ba147c29085150d8a4d1c40b869f0d3a3fac30988e901620ba209ac00706422994387815901731494a6c88b48113013421c8089104a280c5008a0b1a3e330c6908bcd135a177405c87810efe27842ff81c30cda0b7c2a0866b0c4629b434985eb117d03de3c088251406330c4f0877f043e))) (q (q (ReplayFast.packedGroup 6 0x616003839482f7001c5a64171800e2c9a0b7c00715f105860038b5c82a7001c5c9411d800e2e22080c00716d503560038b80819b001c3d4407d800e2c4203cc0071675010e36c883d000e1a643f185b506ea0e542c587430086053c32e8079150e24bc78489a714321f2c3e68873137601f436186c10412040406680d48203001c1ca892f1426255c1f785110922414c0e78587035a015206ac3ef06d501e600386990fc616d41ca83ef0efe01e450c8a1d138e26b46968ebb017603367dd82b91332001c32e83950c46041c785869303aa17b205dc0ad066501e600383950efe1e0431183b90fc60fbc7e18857015a094447581c90cba1a6405d89a7138a34b475d887300f2069c16f40bb92ba1a6468f80bb1ffa266c24b866f08f502ee4ca8d211a3e07c419c8337112a4d1a021c0070d320dd41ca83ef03a60c9404083db138a34b475d8fb90576021416f88cd123a010c05d885509c621d450c8a13054a25ec49e92eb02f657a205dc3db064a1e040568fc30c72284cb358d59127a05ecae74043800e0e541ba81d307b60fbc02180ad10aa138c43a8a19019a08444dd875a815b1e041e1404387b60c9431c80d52cd500060008b1d00362de40218b7d05ca279c0038c5f17022ecc43781b51406330c8d48a0917e23c1c5288cd10dce3f0c15e968d0157072416c8087984a0baa038c007125e2e02028c82510de3adc501860728ed010e00380011702010ca2f800716862e04a7895608087001c0008b8100362c74021801116c2209c3738a03284e02044248b308087001c0008b810036001402186ff26660c6c02485f9104e0144032c65d02010146000801b000a010c37f9333009217e44138b1d029e014202ec22d06d901460038b8116f233445018cc31f861c54528942716f626ac11c886f10e200748c986670abe5a32024c5ef06360142021c007087200045c087e300362de458e8a51104a280c5058cc3135a3f0c66880431e121974311892f03fe3e8c3e688df0a363c2c34985eb0505010e00380011702209458e8a030102028c5984001800e006c00082e51e7620945018cc300862e245c280810092028cb4c4043800e000400d82e5104a28245f88ebb0d3234b45018f3b008629dc43796fd0cce0a6c4b48323299d010e1728825140228245f88a031a3e325c5e68cc324763f0c0b74001800e006c000804317122c7c5a283e52a8207f2021c0010036001438188251406347c64b80070e0620945048bf11406330c68f869900862c9c58a8179276a016e3cc826c8087001c3818825140228245f88ebb0d3234b467f8a031a42347c3f18087169a4ed416f805b00862dac03894db0b02160c05682f280b71c0c4128a0917e23aec34c8d2d276a0ae448f82df133a0aec50688a51406348468f805b00ba0f8c0eb87e9041e3a7c65f83410f0a019423a8c6480871c0c4128a0917e23aec34c8d2d276a0b7c4658a0d114a280c6908d1f0b16010c1f0821125a237446078329229a4eea021c703104a28245f88ebb0d3234b49da82df1406347c0e19599222e16d43818825140228245f886991a5a2f34501958f1036107c43883a31891000605580010176010a086c77f01df18dc75b40bb8e0620945018d1f0036325c04340578c7219742c286110ad61a4a021c0010e06006c4128a031a3e325c66180ab008646cc31c824f1625010e3818699104a280c68f8cc302f228245f887031f7609b2000c0ab0fc6006c002858b163e05840008a030ab62094b8683a90dfe0c6c6938d6b03be03bc65381fb03c90006002858b00361f8c58f8161198648ec52a93591f86047469081c900861bfc999831b000202040518b328003197423d800122f217ac08040438b6a10e43f1882514022f342ff8cc3247629549ac8fc30386277c68f88170086068c3b58ad70486495a021ccc3247629549ac8fc304a2265404081c313be05644728057216e347c4838921039223340218245104a282c4d68a01179a235440d8817145a0db405d810d0b1217ac23c8a6d1a5e1b04090885123fd015e32e8f09274a161c31189a30f9e151c9b781708087209450589ad1412336c40d8817041e010c8e18aab04ba3d9c16781a300ae2144af485eb14d90476002858b00361f8c58f8161030a1bfc999831b0bde066c501855b00a30ea43048d6b00a204741238152833706142f78cc31a420c8c4cd86af0d62214c1a2861d22d1061652a87e3104a280c5008cc301024d647e1923b1666070c4ef80a30cba4e9431181a3099d058652a941d00222d8c4138a031402282c6838d1f198634844d68f6f26b248ec4d181c902b225740b08817103616043a0820900020d042e4849714da2144363416199fe198c5fc40ab800e1f8c00d8b27171202ac0c280a30e0620945018a0917e23aec34c8d2d1f463eec0b04185800e2e2438188251406347c69080ab10364b445048bf114023aec34c8d2d179a24fc59d8fb905320214475891d2102419479791e1193e038e12080e282c316140b040ab800e2e2438188250a92280a038c6991336370c194800714ca2dac00880ab0cc6103a035c703104a28245f88ebb14064b4c34c8d1f198605e450688a5030a01ac211939300e211220c2c7030d3234b475d826d010a0fa44918185181105e63c0885505621b0a0b0c0071a42347c34c870314ca) (ReplayFast.packedGroup 6 0x2d541f2841f0696178443886dd181107e612a8241049a209c5018cc3036e43340fc80e2849b17942b6424184aa1d0c12085e51a5618fc3b08161290a0f949898fe88483209c5018cc3036e038c33981f9ae2e017a071c16101022caa021c03d01c60e244138043009610e400286ad0fc607e4104874b01be2c620fcc389104e1f8c3a186730145038e021803d009616d400287310bca209c5018a0914022fc45e680e3035205c408e8cd11092069c3508fa123c2199c19192bb06c2266c14d8d0d0af625a425a40e38bca0c6c03280a281bf280c6618e110c66215c15a85e5141626b453681bf18da334c4ec81f901121794669863311be147c9dc94df0b46036419e40b3965601e43a58b2c808710e401e80b3008628e458b8171163e2c4c59090fd0c6617945dc8a031a0e0c740a58771198619948d9835123c1010e0218241023a069c0e891e080872cac0f880790c7e28f45998b3521fa06fc3508a031412043c6368cc317e21994021885723c23ddc15c902305b2599c4cd40b386360014398803d0f1202cc58b8171163e2c4c2ba90fd0c6601945018a01037e330c49f8bcd19a241fc0428299123a23ac07140b38e861f8c06f824102c217940594241a31602045aa8a030612209206fc7430fc62cac31f80b3a1fa19cc0a7403d807a0014059812d03a641bc36a40b38632106405940439f86007402140899406330c7e1808881670e2ca6d83b10f120bf201ec03d000a02cc00888271406330c008906f09c2082412084a90e5e037a120ca55163e0f4c5c140df81be536c58c8a4907a5037e5908d81178102ce01e800520de12a439785ef03d2037c55192092abe173a01ec0b3007a04b40028225048221241044241800a00f4059801109521cbc53d82410b9a2c7c58c8afb1e2e0c5a120c00509521cbc53d803d025a10e40598011104e08945008bcd1406330c35280a31e120a14aa781f90646207cb0b4225a9de21bc837958284233ce40d340b381660012107c5a9104907e67e18b830113464c00e808881671cbc9e5403d800a02cc0fc80b30022209c5058d171a0e00f40028731095215a453d948d09c20cec104c11d046a3e840d340b3807a066c0598004836f2c540b88b132a320b4ca8d40b38e6212a42f7912704c21e7c112916300e606dc13c9624807b001401e80b303f32c64373906f1e2d038e58f817116263bcca55842520ca3cbc3a189e301c5079e12082948287052c0f181c2807b001401e811d016608d47d0906f034d02ce059800481bf17cc551967a807b001401e80b30e620c6c051801100ca209a059c731279500f618d803c8087464c0ac403d86461cc42548a7b007a004435288271406341c0408b3506de2cb201ec5690e6217bc8938261007a1e7c1ed822515ca01cc2f5917900ca190201ed1611742032c30e966a800b00140008303007a010c1ec82bf10ba0f62021c3d9057e0f649da831919a21a640c284bb06ea162c2da80b300862f0450c89bb01be0ec400b8fa323c22ffc4e88421180e0b7c36389170422082414940df86ea0f642da80b30289010e2da80b30086074a059d3b5030a0fbc19280811c76106c7388933129e15348cb843701660c3201ec001000a061401e851907160dd477181d30086212428383b106060fbc2c589a310de1f1c06f8a19143626ec45e89d706463db44bd85a701620aec14d80850b02160c4648973123a0ba410492170d8e0d0469c83eb07da1d64af4924d03cd037e28c886f030a0e2c77181d306ea21241d883ef1eda050a044c08902b1012649780a28087212405b403d8002001401e81f900861b7c295404380020614181803d074e1dd41ba83ef000a012420b820f10ea0fac1f68043076208048f28d1f13d23eec17c404380860512024c6df03f1010e0c283a7049a02045458a19126626ec0c289c30eea3ee48e780de807b000400283030086012401e40b18a4a383415c40899f76050c43788710cca1032024c6ff06ea06142c586d90d321c1420b8049011202dc1d8801706163c241dc827d1432286c4dd89d72d4630046688fa123c2301c33386c7042202c213ec18507de48ec9ac8fc3038633447d091e10cce10ac16f408986861a641ba818507de1d0c044830b0772053c4978f09150e28643e587cd0dba24cc45e832325c20db415d82df01fe09f448b820911820d04153829686170dd40c281d3061302044998bc501771b748324089830a0fbc35d814f0176286445e8a4b011102ee0c283ef1f86022632e8cd1134602ea021c00106060014021808906310c1e4ab8a63099d001e003835a860b001c32842f1800e1812176c0070a150b8e003878e85c3001c18942d1800e1aa2036c00700d90b3e003855280c7001c03142c9800e5512163c00721850ab600396708557001ca1942a9800e5022151c0072d650a8600396c08513001c97b4283800e5bba13ac0070e69099600388ae84c7001c393425f800e40f212ec0070e41096e003862684b3001cb2e4247800e27ea122c0072b59090e00384d2846b001ca114215800e54fa0ffc00728f907f600386e483f3001c23741f1800e53ea0f2c00728b5077e00386f683af001c23241d1800e42020e7c007273907060038400837b001ca6541bb800e51120d7c0070bf506a60038a64834f001c5c741a3800e0e920cdc0070741)) (q (ReplayFast.packedGroup 6 0x1c2c191823d29162824105842d0856336c5f881268137007410a941b02990266010800104aa047c00e843903e6026c0d482c702e204740a9870718be2094191842d085621bc50487370cca3c1c5f8809905be0abc7d7804b0d021a14885823f0d460bca04dc439023e07cc1dc801d0042000412a821d147245042e88b1f16461b9c4378825041e317c58c8a03141231b46618f07057a0abc2b286810136214c6f085f70302123427381870b462c5a03fc1c30e3601fa10ec439023e07cc010820f0b9a209c5018a0b198626b47e1824b00963844319821d0ef606fc8d4937d069d092e01085090001087601086331bc20fac4138a0b135a29b40df8a03198638447e185cd00021ab400e8b850112537c10e88de841f00042eb85e50302012a0f9c01d041e07cc121c1d104230aac08e420f803a2c7c59190af162507ce779801d004207e401e85cd104e2ccc59b8a031412282c38387b918be330c78389ad03260af48d481f283f3007401080010bae17940c095150c7d076e31492fb10a506dea5b8b30803b008400e41ad998646cc7dc826c833b1cbc2f781e90952449c0ce84f10ae60bc209fc65b0c9904f609e8100826b2d3c9488b3c825b22f46838345104e0dd2082c6a11406330c38a88530ea6181c7d040e38a3e0f9c46f40db8eca3ada069c70b15c1022e4128eb7181228241ef8bf120fe22da040cb2d2b062812032c24b0621018e5808b570e16083a02fcb2916660e5c57e403d810231ea00ec005007a0074045865d00be0f6482b82be80bf022c00e806306ee15e432e81850c460dd401e800500be01941d880b701a638447849053064e0ca450987c70f9213dc02a895710e606b4905405f803a018c1bb808b06ea00f402f83231092034e2bc865d030a0ec405b8f0902761d3c829405f8af219740c2862306ea1b643f181d308c6327c6598a1310de0c1c3a2805e811700741ba83ef030a00f436c80050d5a018c1bb863301160f640828dca81170074031803d011604b4239408b830a0ddc319814f016e028c02fc31b06ea0614002871903a6138c6a880d90406329c1a1401d803a00f400287e300be018c32e80e302e205ec0b090fd0bca022c30f8a03141606fc06d80d3132a26b49058e2b14da059447382f681c71b643b786230022209c0df8a0300da330c5438dcb026a2c6202fc03d00be007400280e3027e0a8a071c03d00c6010c4138a03003a038a0aac74b167d017e01e801d00c605540b887e304aa028c02f41558086209c50180e38146330ca8d81b70c66038a0a5c99326a6056200ec7e3003a06a40a5806302c2179430f882701da11da0a5c01d007a018c02188270296028c03c414b832205166bc8100821f00ec002401d887200f436c80050fc6018c00e80df0ede0e2206fc06d104d0076051801c80871f6c1c4401d80c600740968005007a3cfc31f8a3d104e0194021406d8c46282c4d68d171a0e1974142886f134606fc536812b018a043c18e4065929228a4869401d807a018c002826b104e0c6c38c8065029e028c4138a03198601b458991b3003901b65018d21187e010a031c005007600f200ec8271406330c2e6804316262c847dc8bc50296007422a4043940602040448b34807b00f4021812d00c60dd41bb81850c66074c20b831900da05141d880b7002e1a8470888711432286c4c289c713ae452cb518cd129b63e8416a866702aa0c8c873406d86ee176419181850c66105c18c8cd11f7621241d880b7002e1eec3508e1108563aa450c857b0afa271c0aa40638fc60014356803d0086037c031812d00da0a84121406d8bca18cc126806c80c72c5c0b08a4516aa2cf40318b0107ca0e5c3858a03141a302466188a50c7218dc33f868b27f63e849dd88de824f300c13040df807a010c09385e5104e28245f880df0376047403e870b1092084206fc03d0086049c2f28827140631b46838439000a1ab43f186331772334c0ed80df09360c7206fca03198618cc42b82b50bca31b466986ad0fc63f0c0fc84390d5a037a133cdbb15c1076e2f288271406330c319885717720ad450589ad14da06fc6368cd314122fc466d812d15fa5564589870b1b763f0c46f851f2772166c2d1881701b20cfc951833c824f10e43f18b1702c229145aa8b010e1620945018a091402282c6618cdb179a26b47e18cd105265084a6f866d0416120415c81590b9623b431b82671d6e4ee409381da85273344580870b02c210e42f5942129be19b410582618572172c78d4043807a010c130427d87b20b34421426186ee098442486d484c30614319831906ea001439881d308c60c941ed8d511432286cb35820313ae034c7dc8cd119de0ec400b86a11f464784873842683f31f8c3a188df0a3e211c2cd40438fc6001401e8731008607e4356824100c6093408e87e302f609f412a826084fb358c0804261904e28040bd8d4102e206a45e685b5054221cc19183690c8620b2126c827141626b45018cc318da001435687e30c662ee466981bf10ae29b415a824d163e2c549c38d41106e0ae446f88c90a3e4ee42cd85a303b2579a126ca03198618cc6368cd31092022497f4063904e28344528a031a42330c58b8161148a2d5459e806327f63f0c66883e507a635049da86370572237c464823b0566076476b42418bca34ac58b8161148a) (q (ReplayFast.packedGroup 6 0x2d6421d8b66812b006c29a88251406330c043809907ca34841e88a0d114a0ef404a4099803a2d642648b66810f006c088407f803614d4000803b0043007400d80210a720e9a010c01b0a6a026c0438021014e095412088270b9a341c04c833b00fe2d12043c01b003a0a841084021803a006c04d80a7010e58e401040a7803a006c29a809b0a5e01745018cc31a4246a468994cd1f86199c9be80ee8137006c00e906c8133006c00e816280ff317c69d81b5104e280c66191a91f8601fc04ad4e501fd021e00d853508320002010c01d16ce006c29a8011104e280c66191a914922cfc7e194e5276a03ba00dc021003a006c1d3837507de061421c80c306ee026428c8323014e08640438ead0129026600e801b0136116420b818501860ddc3198099000a0e9c1ba83ef06464df410c8033201e0d0c27280d902060fac42487951c2221bc50c86670cca2614096914b040a1e32081c0d90c66215cb358a19103626149ef409b8132001400d830f003a026c1ba40c3821e026204dc1850f6608049ed88490466074c06190648133006c00e83a706321ee4165801d0036026422c83a706321ee40d18375030a026c1a1810306ee18cc06c8323075659ac43883cd082a11b42358f890c95040e04d801d0036026422c83a706321ee40d1800506ea0eac1918871082a006c1ba8185003a07a425480cb20ba448430e966b079a0f2c139846a813716d400e801b013211641d383190a52105c3dc800506ea0fbc0c2937d10e210b40818377047a1ee4668809b0576021c6128a19138e0baa081c01d00360e9c18c852900360dd4191801d074e0fbc0c281e9231a032c30e966b07da0fac1988eb910921e5204cc01b003a0e9c18c87b90596095400d809906ee040c1a184e5003606141ba8633003a0364191966b07d608641d383190f720fbc08b8dcd10de21c450c86670cca10ac4c289c7025a0a6c9ef914b028e25a423f84db0dd9045e0e1809a82070ea400d8099003a0e9c18c87b90346001435a8bc503a6040c286807310e2078420a82c08207006c0c283ef06ea00741d38005063202641bb83230f722f140e986b50e6e08641d48633034621bc438809b082a070c160877d07d607840a88d5900e608bc1d8820313a5026e7dd937d19a20b7a04cc4190009019e2148a56807b2d9c17d8af4803700f4010801b00ce00740a981710132040411a8f6d25924df415d8c2502021b6401d816105c64604b94409980ce00f404d82d1059e28045e68a0318da05bc010801b02e20c8c01d809902c206ec92e80a2813700f4010812680cf00840338011007a10e400d882701362c643a5803b162d026e033803d013600444138a0b1a2e523400d803b140233fc5e68a031986007408189348137019c01e8439023e00444138a031a42344c00d803b14022f345018cc30022040c04d40678042019a081d37d0cda03fa033c137007a006c081801d03461c7435584c30f661be4438886f05de105432c83ab06f2019c7bc81b9022d04de01e8127a01e006a081c021007a007400d8103164601d43108827140628046368cc3179a4b249be801d1f762b8c3108b23147200ec04c8b1710360cb41978e110f7a1df43c64103807a006c0818827007609aa081c03d003628045e68323013103fe8d48fc301df4b2416f91b50385026684386ab04661ecc1b6886f01fa2042044d35f00b22402043d1a91b9a2a5c0e1405d94fe2ecc584404f8ce2423a01ec01d013200f40d48171023a0b440b7815317560e4c5008bcd0646013c03e823d0902040c07f8bab140228245f88d3b19a216e4291404f807a0264168816f0872095400e811d02a62eac5058d1714122fc4783817107261c1c16382ab1a7610b42158cd1055e198415d8689115a3094027808905d500f601e80992df200740438a390ba22c7c5718b2315f6387469d8751047a28043338665102e20645e6805c810f00f404c8439024e5be404380ef0bd645e429487b91a76317c2e68a0314120c8c33386650856330c783819305be46a415e81c2824f5be400e8b8514ba2c3457a86e30e16513c191820b141228045058d0719b62fc44d6823d179a0db407f810329161c2c601842b0a460ae42e585b9231205aa01ec25501325be400e8439007a45042e88b1f0c422b8c59186e710de209462f842d085619945048a0b05720aec7838bf11a2e22a461282af009e0bac344808986ce04da01ec25501325be421c803d041e17344138a0319863f0c04491a9259201fc9be8fbb236a28b203fc82714123c1c38387b918be0af4215807e8113007404c96f9041e209c2e6808910922e2a01ec01d04aa07cc0fc91790b9a00f45018a0916662cdc6618f070e0e1ee4a6f8fc323520af403f40ab9952165481b85be813302640558171072201f400e811d289e28245f88153064628045e6823d06da03f429482c710de1bac32c8235095e518a055c099023e10e4043c01d015645042e88b1f16462bec373886f1c3a317c11e86670cca282421582bb17e2021a055c531024e03bc3dc86e7015503be58483230e264df40c9820b1f764b24516877b01dd02ae298801d0a52513c3dc8c5f14062824505886f19863c1c5f889ad0cce19947e191a9057a05342e680ab069d053633286670f721a146eb82af057608f404341278a6200745c28b0d289e) (ReplayFast.packedGroup 6 0x27e00080850dfe006c00586ad0fc60efc00493cb017a209c5018a01141631b46618bcd1a2e26b406d948d23623cbc07e80b31f722ee4319885714da027c012851f056e2bcc09085a2813f0f740ac88df013e1ff2059c0010f1229ec94586d1093e02cc11080e700260322042c0c3010a2094062801a81b72d54b0c83fc818b00045058d171a0e16d421c80bd018a04ac01040c580ce0312061c001010a20945058d170036030c05e872d01b252340a78a03198652f413288b12af903660048000814f209483f8a03198646cc05340c594022f3450184250ecd030e0008085003602f43f188251416345c5008bcd1406330c004948d01864e2c8d98fb90cca0cac5e292bb05be050c06240c380020214005801b017a20945058d1700125234397907f251602cc0bb80a79f72334416f88e7122e050c05340b3800259640394085815a54b4000800b010a0efc029c053033900860028020815b00dc00540a794022f34501893f19863cbc0d5832b084a41941e489e303cd006e00580a70036029c41280ad087202ca056cb3329de34ec1128b36814f0004599870b0e0e2bf41df8b368037209400d80051656282c4d68a03198631b451e8b33087218fc0f88bb91bc206fc15a80a7166e373430581870b3a4e6c40b823e814f00145998cd108721f8c07a94df0571006e0058005003620946838a3d0872008401b408580020e7c2f98bd0806f0004254912703d202544ea861d01b5006e00085eb27ce2b92005c00b003600dc03c817b046a39c201bc01b001600dc5bc947f18be02142498826810b51fc5288b311686280c506805b1986229404284508137317c412902d1406283402d8cc3114a02169b991e100af4ce429088de806f006c005805714aa2ccc5a294f916c60f540429333006e2d542ed90ed11b63df4506805b015a229422f8444806f00041298036810b0f54169902c80af1c0c412869914122fc45018d1f198605e464b81ad00ad016e20d939280af006c38188250d3228245f88a031a3e330c0bc8c9700162cb45948f6b00b5006e005801b023a01e406a81010d321c0c02b407f8bc63bbca854057865620945018a010b76266a00dc0010016006c5988b61014e00760d98bcf2a15006e21c800b00ae53f40058011104e280c6618e6b14122fc438185f5035900560028b610cd229440088623104e341c18e400b801601fc4f7801516862cc41ea8b432626558200ac00b00fe27bc00d801d002a29545a28b5501362d5452a85e501090056005807f003a1c0c4128a031412347c6618bf1192e005200ec9ef166628f45948703003a2094adb85e7140628249c98bf125be09b2005c5b50015029e0048aee810f001493d81971e6901fe00080050872006c05e8827140628045058cc3179a26b403f8b7916622944a088b53286241fc7dd88b119a20cac8328f2f0f86215c14384db045901fe4138a0b135a28045e68a031986006c03f8a5516662d540428e6b0c6646cc7dd810d14da0cac043407f904e28245f88a031986347c00d86990e0617d40bc81ad00fd026e1ea8825205a280c50693930c76330c4528e6b1ce238ec1de8a8d088902164138a0b135a280c6618c6d141a1c0c5998b551cd62ee431991b31f7229b49ac81c302b21ae435d86af05be1b2c2cd88711036100c16b82db117101fe0028825141626b45048bf11406330ca928b33165607c4598863f0fc650bc7088cd1181203d40df82b8803716d4005801b00fe4cccb868a031a3e325c5008bcd14122fc40428b7909622c1a042ccc31cd602149c5810d23663ee419592bb0cca2402042ccc3002901fe00093332e1a280c68f8c97141626b45048bf12a4a2ccc57e8b310fc6537c4af810d1f76334444c82b90c7225d460483cd07d2060c5948de515ca17ac0fb400b8352047403c80d503a21c0c34c832b29be20945018a01127e2f3464f887119fa47847dc90651e5e021414c800b0d0e247447585eb08f203e415293648037095400d801d00fe0004129809b0e0600da04dc1eb15dd00de1ea8af105a600da03fc3d5087227bc412902d140628349c98d1f1986229464b9373088a111c99c85210386117a00dc0570036318c04c401b80022d145a1801b14821c0c9f1832b0c3a01fc1ef8c088133000404880958c824882043d2bb145901fe4128a03198639ac5008bcd14122fc4970826c80af0014a928b33147a2cc43f186990e0620940868a031412282c6838d1f198626545f889ad02f234b47dd88990c7230244d58f4f030605f40a7865d00ae158a026c0050bf200863118830803b54945998a3d16621f8c035401b968a29045a18b2915ce1c0c5298a031412330c5f880159cd606b2002c3350003006c00083750912007400083a700360f641ba83ef030a008436c84c7000a0c8c3ea855d0d5a22f473d8015129e330c5e08dcb2352539467e92e10ef606244804001803614d4000801d1646006c58a817114720084026803b162e01fc58c868321da176c501937b19864e1ca7280fa80ff0004010801b009a1aacab68c8c800301fc00d82a300fe006c0bd841f004214d48d2800080ff026c03f8087003614d404c8095014e253c20f88710fd627da053c095013601fc04c808719862f043f28cf8812b026c03f809481370084043801b0a6a06940004089a9ca022204cc087003a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c05940158002004c3b2803f0016006c0a780cd04b20b0c00484e5104e3df450183cd1986214c00e8379002900764178000802b07c4a69801d253d004e01f800b01b2005409084e5104e280c5058c6d1986345ca468013013615e431489ab018e166a04dc1031655004e0008121002a036401f800b01361c741618efd0da2129c24f8229044201cc073801301920de408d8093214a10d204dc03f013613940624123935651bc1319431042a54cc1dd90ba82430054182801b802a002c01d823901b200fc21c812100361b24386962b16610486000803b0bde3c4c04a86f101221874087c52b1d6d005606c814f002a13944138a0b1a2e5234087410d940233fc28b810c822f28045e68a031986002c6138b2b1cea46f2089cd070041043e4138d070872008200ac14f01b200fc21c800b00760054059c52b0165043657282fb165902ce01f88251406330c500800b0076006c0db85ef008d00560a780d90872002c01d803f0dbe006c364870d0029026e27288271416345ca4680b304c5006e4128a0b1a2e280467f8a031986347c00886c9291a043475b88550316026c57294ef165a2cc49ac8fd7102e006a04dc8251416345c008948d253e01fc04d410d9cea1dd4b1541038a2e2d6207fc0bb01dd03eeb2c800081df209c5018c6d1986166ca5740e193422caa037c0bb1eb63df40c58827140631b40538a010e2a330c037937307ba2cfc59e804f0aee03844d187c9051e144a037cb2916562cb40378b308177110c314852c815b209c045ccc5125d00fe000800b0e46022c4f780ad017600444138a03141a31b466188a5014e00fcb19876501f655c442c9659251603bc246807303be07040bb8cfd07aa264c1de80b081f700444138a03198600fc3b29633141a22944f7819b001640bc3e8880d05ea3fa48069578817702b4045800b255e02ec07cca0f0d55036e39184c31b065a542fb81131926174a05dc00b205e28646838043104d02b604580ad001600ecb1989ef0022209c5018cc31fd2327cabc810926e502b6005808b256639f2045c00100161c8c05d8009017a209c5018a011416330c5e68cff1a2e523406d808b253e02b416180ef003a0caca698b65178a4afc292899681df1c8c3e8894921a61e2453d82e7053e36bc26582e081b7000405d800b017a1c8c26192af018a1aac1618d8325161be4b4a818d04ae1bbc3fd87ff0b3d03164138a031986002c4d5819103e102ee000800b0e4600ec0048a890022209c5008a0b179a33fc68b948d011602ce94f80ad803a026e008882714022f345018cc316c2088c7358fb926b246cc21292bb03862012045cae529de2cb44378e5920061ecc257972f0b79020e63680a716b207d422e4081904a3314a374067904a209c37f93cb0021017e00080f102ad01762bc813880b7297404b8b5880af2bcc09f8aea8037001459881790c15002e00d8057023a06f4155800100ae006c00581d71a4607fc17f4057803602b4000809b003602b400d89ef00ba002c02f806701020f5402b805b104a022c509927b28d9015e000806707aa1f8c35687431a46015c1cb8b01065649ec1b28a1281030004005801b00ba27bc02f8067017609546918b350d4215c4059406780022ca4195948b23c22bfc6918b4680bf000400d89ef00ba002c033805f20de016c41288270dfe022c2eb8a1326e633743b2861d0946548c52f405f80ce0174005808300be1cc49e5808080cf000400d89ef00162ca4195948b15fe1cc41aa8ae7003a4f2c59f405b8836280c506805b198622949b98cdd243a4784033907f26721484b47405f80ba006c51e9583166a017c57e8a09020a1c2c5f887730ee21f14091405788360f545018a0d00b6330c452927b26e6337452280568177017400d8a3d1656017c57e86290af2280c683870b18123adc63683e707d248741908d4102460a6430b851f11d608dc0b24083a0de002a02ec0010106006c00589ef21f202ec52a8b33170a097427485d700ba06040cc80c396aa17a457840bb8002020c04dc01b13de43e400586ad18be2cdc52e809b0e162c340cc81eb15e902ce0008b2916562bf4736819915c9022e5e682ff28aa1b7427a95828107006c04180ad0166022c38580bb16022bfc57e83d50bca18cc6f040bb8002006c0cd800b033213944138a031402330c01f82ff0eca00043d98d230e620decac1880b09ba011a045c01b010602b44128a0113de47845e6808b01b617943198485029e3d6a045c001003602b400586ad1a46066404540b3a10a1f0c0a794d6811720945018cc3007e282c68b8a0917e21394a4680bb01662d1c59e8633011502ee5948b35165635049c388b68167106c04d40838036020c056cb33168a53e413440838016006c04190850f8641bca6b4083801602b437f93ca8037006c121801b00f2002c0598001023a0efc03e870b03fa020c50040b3800204741df807d02da069c042d4471de9009e0008227004d006e00d8c630109029e2d28a44810b021400d80a70022209c5008bcd178a02eca7e40a78002021441294fd0022282c68b801b00125234053409f8a6e0fec2d84085813e021437f801b00164f2c00080c5017a209a04fc0850dfe006c005809f279600042f880bd21fa18cc5018a0b1bc206fc6368cc3135a0f346698a6d156609dc04ec09d1619) (ReplayFast.packedGroup 6 0x3408681110a1e02b2088cc530021043631180d92aba26cc00fc0bb22c9003606c955d00120ee400f86d918a6004464f882714062804505899519fe26b4784818f10da0b742a0800d2949007e06c955d023e0024999970d140628045058d1f198633fc4d68c97021a004464f8f0905ba21b4a52892f2ac2188c142857f208a007a086c00101e2424c30e824e8207001434d8853031600241dc930f1fce56640bc8061043e182c4b9891d083e340c67c917f033e225a009c0130203026c07fc0d901fb0a8464f40c98172052a009c09b0002036403b87e3002603242bc807b0e06034403a80110cba03bc11c80ad150e414c30d898f09ee177ca5240ef90920022068c7030bca2d14077865d07021d0c24c40138c46047c06885e50af2004a07cc827198a26aa077c0c5135628646838bad0cee2d0a064c00101b201dc59e80c900dd034600080d900ee095459e8a4516a60e040358b55019301d422640c5a8621c0c0e7403f807e297205ecc6d1986021a04dc0a30011022e32b800a80df2d543818b5280273c0401780968017022c411400980160024aae800b0012004c099404585120e641564013800227cc04d800b0012004c037804501670c043869398808b002c00480c501a227bc00983010df6208c43987751406282468f8cc31e0e00fc29f838104622cfc0228b3c8137094c000406f80ea002c00489ef00260e0487c40658e0e4eba027cb0107362ba2022c04f04ed0026004800b01b24002019cfcd104500260008033058600040378011002610e4005800900f2528403280450cf218cc3a58d9116cd0196000800b001201e40378011002610e4367809b029e51ec005806529dd026e1c3828480df000401980130872002c00480790dbe02f433c806f1406053c6618715024500ce009800b0052006400087370d1900661c382ac80270064009800b2aba04cc03a83f71fd10066000800b00660004009809b0192002c1b98009013e0ed405987d1003102ce0058079008a18cc4d58a191ade1c24032c387253d0066392801900ca12f484b406580020c6c3928ed904ae02cc7fb921b09aa09bc407835901ce3f2200cc00106361c9476c825701364fbc03296e50982120c00c807303ba324407784bd203a12b440384f081df13b427788070ef1027e00080b306361c940478091000215cc252880f0f663c24320809e8193000400580c9006503863e9856f101d032601480131512000400584c306e602cc18d872501c21adc06481c51f4e06e49a190870282299c9f6826f28c103867bc865910de1ecc89d40c99d86281a059c001049209fa018c07d073605ba009c0010016004caae813313de00c4059819900160e045948b4516861c0c34c832b0df903161c08646816702cc00040318b6a002c06887e3018a032401840d1870205ea064c001001604cc0cc955c8063002c32b862b0702002c1c38b2914822d145a18703113e18cc4398a03140206fc3328bcd00610316000800b016704cc03b955c81532bbc1cc8b42814301dc000407f81420002009c0130016036403cc38702dd01161c38ae88053011400040138002002c01980010052004c00583bf0012155c5018a0917e20e1c7dc8cc323662bc45188aef19a21d1a021c72f1f2900a60008013001600a4019c009200100a600080bd0bae000418d873d012215cc054913d101d004e118800b802600a40a98079001600cc03f81d10086469409e407f802600a40a981d11fa6053c0d3404380020b0c004807d02de13cc167871300fe28040808bcd063d00ce009802902a603545d88a01179a01e40058bc520ca1ecc1199101028900a60098029001601e46bc8bc500660402014c013016601e4005816101aa010c4138a01032200a205dc5790bca197430f8827173e11da059c01300f2002c77186591cfa08d2037ca0318da01bc65e811280bb1d9402e409b80021c64346406f948a026a01fcc570fb1004e037803f002602cc219406f801601bc00980f88167002c037803b007e004c0a780b3021603140688a0318da330c05380bb0136214c3b28efd091a03bc3238d7701c10316000814f001601bc01d80b30216004c77889f3091a13cc07f40b3829e002c037871d0076004c26186ab0df21ecc05983790dde1d940568d2b1c7618fa059c0010d561d74ab8406f807e004c0598239019203f40668a03198657fca3780c500dd03f6000803f002602cc06480fd04a614ac37d88250102280c1e68f5b1a3e587470940fd893a280c5008cc3179a51bc17f9483086103260598239007e004c0648bb9266d03260598013007e002c063d4c11cf902ce06380c9007e02cc066c827104a07d42db8bb10bb62d82059c03f0192031c0098a03198602ccaff40c9818e002c01f84c3029e045c41388250bae139437f9156818f0004009803f029e031c06480f10bfa094c29588251406330caff861d0b59032600989ef007e12748ef8ce914920432063c00b002627bc26185ef1cfa30e41af80fd038e1bfc08887d7104a44045008233179a4e02062c64726e60382059c6332c8100763ba82148037057c5b340158eea1caa009c001007e002c0098765002a006c01d800909e6007200dc001002a004c3b2803f0012006c272801d904e280c5058cc31a2e214ca4686290135006e0008009002a004c01f84390016)) (q (ReplayFast.packedGroup 6 0x62c0228051005e18b45a98b57005a2c02028c00b01de011400284e5047200cc4118a03198626ac5008bcd0e2a347c12294312002040a022c00509ca0194004400b81de08e40058a89000500b6106814c803b002408680050e4a060c04881650636023c070842f00ee065200cca890021000e00c809b01de08e400180612682007200cc09b01de260c11c8003000a011402f861900a2016c41489b31efa36645018a090c5a18bc1f3802d17e2056400c80b91705017e022805e80c30014027806316a9016e00180050c32016c5a1405f81de000c0028439200220a45048bf12826016e4148a031a3e325c66189830472000c00483b9136600cc0bc959903160532022c0ef130608e400180052002175c00280a70bf100d600280c2803b0014800970c80330c841364003803209540028035003a08e44c1805b0fc601840228003051220940408eb71c820fa41f38a03140218ec0ab8d1f198607bc2c788fa80b700744c18239006a006412a80050266516475b8a031a3e31b46618c9710aa50a403580750316163c03481791b32017c982401d806a00140418045104a280c68f8c97141626b45048bf1198600641238e111986001415682470bd23fb4a66841f003a4e1c333866510e2076402d87e70d2d020e3a180350032095400287e3013604cca2c8a031a3e31b46618c9700ea18a42bc927b10a60ad4035845d005e3cd48949387019e147c46f80a5065a1aca035c075000a56c42f48aef00d62bc203ac00515d22cf45a9808316a901960258439013600be4118a03198618a40178852806b03bc11c8019000a00d44298a191a0e13944114035801218cc025402f8af218a400483b9104612147808a03056a00bc28f80bc80330064032800b813600440054019806a03bc00c8a7300072df45bc800316f500660778983006a01940028009012205fc10180190116025201ac065000a00d40778075013901464c1800516f6509c0548050814f3adc412861d1406035c2d5409d930600d42da80650b16095400294590266280c75b8d1f192e50a466188550316347c36181792b32055c12890b703de266a03ac13301ed00d603280050012060c048817f040601d44c1809b011652846cc86c30bae2fa40cd8a1b0069022e4128a031a3e330c3618070811305940c84083873201aa03bcf89024501d60048145021a036c0c180910322056c25084de80cb03bc11c40058136001407f406196aa000c5ab405f83de055a02dcb7d170a1e0444c403f80ca0272006c3210111001606c805f0136001402d8011001a022c05686ff0a79003602f809b00b6042c00880050c4600fc06c800d023e1d940b5955d0766280c6368cc3132a020c05388570ed21dec3be80610269016e01f900f000b026c02f80d9001a01d40088005011602cc0564005801a017c04d862300ea004413a803f0db2036400483b903ca1d0c00280b3019a1c7c0d84005801a017c04d862300ea004413a80d9023e37dc02d8a031402282c6c88c6d19fe26b400240758136188c01f80ab00ea0364006955d021d007600e943080bf017c04d80d900ee5574006852b104a280c661892f01570024006819e80ff19043228141020201ca030c11f18fa061c03081c912e623343ab80dc807f00fc03f80d9001a02ac1d981a52c620552055c199001a036401f807f048e097c21d8fec807f017c00480d9001a01fc03b80112aba209c50080a3141626b467f8a03132a330c68f82e5007e003400483b90c46097c4978ca90156215c32d857f02fa23ac15a860d0a2a094203fc07f01b25574074809b0c4600241dc8119104e02b40d28de1140615e415a8c6d0b3a166c0b38c9f030e147c20f814c834b003406c8b5916aa4f0462f411981b20034695841f10e21794534407f833201fa074c05f00ff01fc00682e50b6a03641238fed0c66179441181bf140628045058a0d18da2f344d688a514da047c1c0841f10e20464074407f801a002403f819f90920792002c005091d000661b800082b7056c000416982d200020a4c1490001067669180008233001408c419b851600020ccc9f30001065e32f800083271bc40004191842e000207ac00501e9063e002831c831300142b14183843600020c0d3c3000105fe0bf800082ef1a540004171a9260002073c0e700010236046800082db3edc000408f811e00020b5d57100010246048800082cb119c00041638e7200020abc005042505469f38000829b00143054147a75200020a2c29d0001050ea9c80008283528c000413f8882000209ec00509cd04e69178000826f492c000412d98ba0002093cef10001048e6b2800081e703cc000412186ae000208dc3590001045e1a9800081bb001406e411187fe0002086c3f500010406114800081e3089c00040db873a000205dc39f000101de00080d900ed01fe00080f101b201fc849955d0c3a26ca045c92f1432341c0458824801b0034080401f96021c2c5aa400d8002002406c800d014627ccaae805f0fc6047c00f8011104e280c63680a708ba459200fc001003e00344f980d900be02ec59e8b010e16107c06d8b548177000400480d9001a028c4f9955d0fc602ec5dc401f8002003402f800901b2028c31189f32aba1f8c00f8eb6801b002405180d9001a03f2009cb010e222d4a006c0d900261f8c004809b2aba) (ReplayFast.packedGroup 6 0x1c001800900160474383870b02a601f4096819d0029002e0038003001a00fc078800b0be200142728633001e209c6f08bb914060f343b28c6d02420304013400d801a002c00386ad000600143f1801b0c32007c64c809b0af218a4016802f104e31f46f08a0300560fa46368cc3004900be001801f000a00d42f480d2805b000c37f8005001205dc3c4928b008604e403983b70301006e002800b09ca001c0ce80f1001a000c37f96d9140631b4661945d0036215c1e6812101821b4a00dc00d001618cca2e400d800e002c0778003001204b400f800d087200141dc84e5104e18cc5018a0b005a31b46618d170256215c42982b5013644a428f80868017001c001800b003600bc208803e805f002c00d800700061bfc00280090002186464c93cb095200440338a0b1a2e523401780330c4619747318056805f03cc3cf816c8037001c00186ff000a002402781708017001c00186ff000a002421c812d2796004405180ef2002019c505802d1a2e04ac08940078036000c005800700de1d7c04d80d100f5006e002800b000e002400184e500de031421c80a30af2155c5018d0718da330c0b39129125e1ae4026400b80060354381811c800f03bc00380030016280c66194290e0629545c18b452ab636dc9ac90450b89002e00180052db205cc39d400780064ccc17286ff001205940c1809101de06442b9808d0db60824004800326660b940b28183000a02442b986ff0322023436d801101de155c5018cc304720122001c0070006001403c816f02c217a40d480091092069c076809a8007000c01d800700160b1c784809a8017001c001809b010a002a003c0070006003e0068005026500360048005025a4002003c003000a003c27980ef0136011400d8005104a282c68b948d001a001a00dc0450036026c0778005104a282c68b8003001e13cca468a03198631b435687e3005e0394012c053004a2d5a017c02f167900360728005104a282c68b948d1406330c0068b8b00a702e40a589931d49006e04d80ef000a20945058d170006003c279948d0872011402d8007803601644128a091e0e280c66180090772001c7cd8ee10f6e062c029401b80362d62003c8251406330c002800907722e2c5798b5700b249ec00391bc80b7003c00184390136001427986d9104a1f8c0364053a6f20532003c0070279003600288251416345ca4680e526f60032028c1551679013e08880f302d10116007803b0005003e00780ef0456026a012c62924f646f407191288037001433e804e801f006c00780ef0fc6002405188251406330c63680030d5a18a42bc927b237a059c15a802f270e00942f491290a3e011446f4025800a2bc40128af2805f0014ad8804e804b1f0c012401b805e006c0078825141a2294683801109c2014c0288b83283a200c6db81e3276a07647b7823b145901464128053000a282c68b8011291a283445289ad1406330c683805080a700145788af329b62baa017c01b001e517401780050012000c000805280a3350466881d9276a05d2000c0f10e62000436b879f01e60502012ca0917e2350445b81048037003c0028003033a1e2400483b70e5e4a2c021817702720604039400f800a000c004812d001e2094077802d0bd2282c68b948d0c663adc6048633001217a421c87e3141626b45018cc3077206fc536805117060094058813d12ea006a028c633141626b453681bf001210e43f183b929be0ae407a404f800a20945058d17291a280c6618c6d00120ee4314857924f6025c75b91290e7e00de28f813c801f000c0048439104a282c68b8005001e523408980a2806701fc2d8402f806e000a007c009025a175c007813100c100b65048bf1000a2bc41338af2801f001483784e4800f15e42f484d08007000c07781a7000a05bc00781610bd206a40fe8a0b135a026c003865d01da187c097401b83aa07da007c00f0006026c0048f09059221240d3400f8006026c07e809b001e000c0778283034e001400e807d0062000c06a800502de06a41688f091c02197464f8803140628045058d1f132a26b425c820d0f9210b415d83d70966081c23d88fa802b05ec0ff8cf8801f026c00180ef001707fc7844003800a002c00184e51046280c661800f01de26ac04d8629009e2d4c0578b58801f0954002800309ca208c5018cc30016005407789ab001e110c31484f8801f001400184e51046280c66189ab001651bc68f8715001d00560048003000a139403240038006026c0778239000a400407b4003813603bc00580030812036c001809b01de08e400880151046280c661814700e1000e077800b0006002400d800b01de031c001401b821a036c0c1809102fe045c04684a1098a122c13d827109fa149c21787df033611a40498148802b002c00186d9000a00444118a031402330c67f801b002a24ba005c005005a03bc11c800b09ca208c0198a031a3e330c3ec89ab031600bc31684430c520f9c5ab804581720562017c02d000a00bc30c80ef0472002c27280331046280c66189ab1a3e28045e68715048a040ca18402f81de001400584e51046280c66189ab047200cc68f871504aa003e0c582390fb20914a1892570d360ac4acc815902ae25ac00781ed062900b60028009077210e400584e51046280c68f8cc301de08e44d580330fb2))) (q (q (ReplayFast.packedGroup 5 0x82006c9850041002e000828d000d00260008560800f028c000831906061f8c0e98023000e0ddc00484170e0a002a004c00106ee00a41a184e5001600040018633084a0c0c7dc8cd110e21f3436e829b057225e40048a19143a261473d89ad20ca0dc409281290b4612540fb40098002000c18193590011002e0018001000a0c0c34c95bb29be10947dc8cd110e60ae414d8969001228644e3897b09b611fc6a440098002000c0028303236239ac0ac40078002008c0e98319000e105c004834302a2072a004c0010006001418194df084a2a4443889330f96347c661895f26b246cc7dc8900800f00040e980990395001600083ee80070614000c009000a000c37f80070002002c0a9825b0e2613cc03e8137025a03c4093800f0a664e0c0a0848d02c2032c4138a0318da3084051400b800a00040b7800b02f6003404d800f1ec60582006c00b000e000400181af05420954002816f02f60e643f182a905460b449578827034e283445288011b6e1892005c0010352001c00280090136002c279812d006200ec0b0884901da069a005c09b00021f8c002816f0352000c0d7800b070e058427282cf01da19ca000c00700061bfc0028001002213cc009800d0c32209c5018c6d1986026c314805d10a5003600280010022001c8008439002613cc00483b9104e280c5058c6d1986345ca46809b0c5249ec0068f34802700540098001016a000a00ac01500061bfc008800701f64a2c03980090272000400283b702c6060200ac4390136001400090010fc6001c00884f30029004e00780118002000c0088013000a03bc11c90011771004600080030a56001c544809b0002001400c861901de004431180f88033000400184d90a56001400380090872400400c801b014500060008009000e05ac00284f3025a5b645018cc30eca0122007c03b000d00060008003001e16dc00284e501de002433c8a03198626ac31480a2801f03bc0008003000a003c04d801d093a280467f84bf0e1a00f200ec00700061bfc140400f8006001c37f8009021a060c06d817f0122022404681a3097a0e349f684fd04f20d1a006c8532252061c01b400180120034096800702d61d9400284f32db2280c661885301e21e740a080030dfe2ff40938001093e039c82a801e801b003c00e809b001a08e400284e502665b6407c8f7d140618a4221862f07ce330c52280c916ad003604d801d000e4abc006401f800a1394b6c94d31ac6014200ec00901b6003c025810d000a139404d80ef0472436c06581168037001c00ac6d901bd003e04d800b000e2a24006c0050266327c20f841c8017001c0cb801c800f) (ReplayFast.packedGroup 4 0x1f8c12a84c7107e04cc05887c90c49004e00082be8023314c003400d8002000c002800906ee18cc21c800d06861394007838b0a325a746b7818e801f000400384c30e46028c91a81d2801b00040028003000e1c8c00483770c6610e408f80bb005201041c58519071215dc0c7883b1ade39142e080cb095e002c086811b0df207ec0c6400b80020a42004c00700760004003800907b2358c3d040098002000c0028009068610e4006838b0896003c051800a801b0014001800100160c0c42483b1016e141c051865d125e3c2450c8a130f8e1f244dd89571f7621cc15d84b312f611ec0068417040e02fc92b400d8dbe001a005c0010016074c63181cb000200241a184170706074c2128023000e053c00185ef1e26064c64a861d01d5002e001800103a600241a1800b07b204cc1bf9211029e02da005c00701b6027a004c00100120f6479080a3000200241ec81d31c56000c000800b00120df41ec81d3083604249b98873142614642f9804680170284004c0010286074c21287b11512001e000827d0002002c41a8007001600240008003000a10e41bb86290e5e4a2c0bb8a7b027e1234272800d225100260048f090017028c005400980020024003400b8002053c4254009a0de005a003c00104fa001c32e80091092002a007c1151ade)) (q (ReplayFast.packedGroup 3 0x1c005871901f602dc4a486011092120a006c00b000e0024135400b8002002c1ec8f210019002e0008003002200241c485190716002c21c8377001a18a42bc83030fc633a41c78a8707e210acb4e89a70d1d00460018001001600241bb800d0c5215e400392af0762141c09d865d1e120cbc19690470f921f1c27b8fbb00a9002e21c80010006001405b83030efe1e043b5800906ee00343148579000e1b643f1865d03122614957838b0712002c0af83b91426021a006c0030002001c004800d07b20b341bb8633135628744d680130fda00441a181d91d0a19949b58a1f114a0ec400a8417237211ca00ac00107b2) (q (ReplayFast.packedGroup 2 0x44ea001c001000a000c00483770c6610e4003800b0e321f8c006838b0a320e242bb8889031e263c4d389851346198c7238039020d0036000800300120ddc319800700161c64007857905da1974006801121b638440ed8a87019628640ae89a7130a1a4489481cd091a216453d879f060a0fe40d040118002) (ReplayFast.packedGroup 1 0x3800300020804784800108e6001483b800700020ec2003c84900020b12002c00300020e9a001c001000e000c1ec801310be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3858,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,(R u100 Z2269 100)⟩,⟨⟨(R u7 Z295 7),Z3308,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3953,Z1000,Z1000⟩,(R u1 Z1656 1),(R u48 Z2437 48)⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,⟨Z1178,Z4037,Z1178,Z1178⟩,Z1883,Z2648⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1382 27),Z4151,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u57 Z2078 57),Z2771⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3881,Z880,Z880⟩,(R u63 Z1543 63),(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3973,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,⟨Z1213,Z4058,Z1213,Z1213⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,Z1414,(R Z2142 u58 58),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 (R u121 Z3136 121) 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z3913,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1593,Z2360⟩,⟨⟨Z391,Z3386,Z391,Z391⟩,⟨(R u70 Z1099 70),Z3995,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),(R Z2562 u58 58)⟩,⟨⟨Z557,Z3593,Z557,Z557⟩,⟨(R Z1291 u58 58),Z4093,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2695⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),(R Z2191 u59 59),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 Z3187 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3933,Z972,Z972⟩,Z1629,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z448,Z3437,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1839 100),Z2613⟩,⟨⟨Z596,Z3641,Z596,Z596⟩,⟨(R u27 Z1333 27),Z4125,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1492,(R u48 Z2230 48),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2903,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3862,Z854,Z854⟩,Z1522,Z2280⟩,⟨⟨(R u71 Z302 71),(R (R Z3315 u112 112) u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,(R u65 Z1679 65),(R u48 Z2444 48)⟩,⟨⟨(R u27 Z490 27),Z3501,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1187,Z4042,Z1187,Z1187⟩,(R Z1901 u69 69),Z2654⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4156,Z1386,Z1386⟩,Z2086,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3076 u58 58) u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3898,Z889,Z889⟩,(R u63 Z1550 63),Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3979,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1733 100),(R u57 Z2506 57)⟩,⟨⟨Z533,Z3566,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4077,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,Z2161,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3149 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3919,Z928,Z928⟩,(R Z1612 u64 64),Z2365⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3412,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4001,Z1105,Z1105⟩,Z1798,(R Z2567 u58 58)⟩,⟨⟨Z566,Z3603,Z566,Z566⟩,⟨(R Z1295 u58 58),Z4098,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3200,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3939,Z977,Z977⟩,Z1634,(R u63 Z2394 63)⟩,⟨⟨Z454,Z3445,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1847 100),(R Z2618 u59 59)⟩,⟨⟨Z607,Z3651,Z607,Z607⟩,⟨(R (R u27 Z1344 27) u59 59),Z4129,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u48 Z2025 48),Z2755⟩,⟨⟨Z792,Z3827,Z792,Z792⟩,Z1497,Z2239,Z2865⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3868,Z863,Z863⟩,Z1531,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3965,Z1022,Z1022⟩,Z1699,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z504,Z3512,Z504,Z504⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R u70 Z667 70),Z3719,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4162,Z1390,Z1390⟩,Z2124,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3097,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3903,Z897,Z897⟩,Z1563,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3983,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2545⟩,⟨⟨Z548,Z3572,Z548,Z548⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨(R u7 Z703 7),Z3764,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u91 91),(R (R Z2168 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3178,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z948 u91 91),Z3925,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1618,(R Z2377 u112 112)⟩,⟨⟨Z428,Z3420,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4005,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1830 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z574,Z3616,Z574,Z574⟩,⟨(R (R Z1317 u89 89) u122 122),Z4114,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2713⟩,⟨⟨(R u48 Z746 48),Z3801,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1483,(R (R Z2220 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3943,Z981,Z981⟩,Z1638,(R u63 Z2401 63)⟩,⟨⟨Z463,Z3471,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1851 100),Z2639⟩,⟨⟨Z619,Z3668,Z619,Z619⟩,⟨(R (R u27 Z1348 27) u59 59),Z4135,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u100 Z2043 100),Z2761⟩,⟨⟨(R u1 Z802 1),Z3832,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,Z2252,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3876,Z872,Z872⟩,Z1536,(R u125 Z2310 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3969,Z1032,Z1032⟩,(R Z1716 u36 36),(R u57 Z2490 57)⟩,⟨⟨(R Z524 u91 91),Z3521,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1204,Z4053,Z1204,Z1204⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨(R u70 Z674 70),Z3725,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,Z2135,Z2788⟩⟩,⟨⟨⟨Z88,(R (R Z3101 u122 122) u123 123),Z88,Z88⟩,⟨(R u27 Z903 27),Z3907,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1587,(R u48 Z2345 48)⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z3989,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1773 100),Z2553⟩,⟨⟨Z553,Z3578,Z553,Z553⟩,⟨Z1275,Z4087,Z1275,Z1275⟩,Z1958,(R u100 Z2690 100)⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2181,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3182 u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3929,Z954,Z954⟩,Z1624,Z2382⟩,⟨⟨Z437,Z3427,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1834 100),Z2594⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨(R u48 Z758 48),Z3811,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1487,(R u48 Z2224 48),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z3947,Z989,Z989⟩,(R u1 Z1649 1),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z472,Z3483,Z472,Z472⟩,⟨Z1170,Z4030,Z1170,Z1170⟩,(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1378 27),Z4147,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u57 Z2070 57),Z2766⟩,⟨⟨Z814,Z3839,Z814,Z814⟩,Z1510,Z2259,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2893,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3859,Z845,Z845⟩,Z1518,(R Z2272 u112 112)⟩,⟨⟨(R u7 Z296 7),(R (R Z3311 u112 112) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3954,Z1001,Z1001⟩,(R u1 Z1659 1),(R u48 Z2439 48)⟩,⟨⟨(R u27 Z480 27),Z3495,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1884,Z2649⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1383 27),Z4153,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2080 57),Z2776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3895,Z882,Z882⟩,(R u63 Z1544 63),(R u48 Z2332 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3974,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨Z529,Z3550,Z529,Z529⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4059,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),(R u100 Z2679 100)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1415,(R Z2143 u58 58),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),Z3914,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1601,Z2361⟩,⟨⟨(R u65 Z396 65),Z3388,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1780 100),(R Z2563 u58 58)⟩,⟨⟨Z558,Z3596,Z558,Z558⟩,⟨(R Z1292 u58 58),Z4095,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),(R Z2193 u59 59),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 Z3192 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3934,Z973,Z973⟩,Z1630,(R u48 Z2389 48)⟩,⟨⟨Z450,Z3439,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1840 100),(R Z2615 u59 59)⟩,⟨⟨Z599,Z3642,Z599,Z599⟩,⟨(R u27 Z1334 27),Z4126,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2005,(R Z2749 u113 113)⟩,⟨⟨(R Z787 u112 112),Z3824,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1493,Z2233,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3863,Z856,Z856⟩,Z1523,Z2283⟩,⟨⟨(R u71 Z303 71),Z3317,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1005,Z3960,Z1005,Z1005⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2448 48)⟩,⟨⟨(R u27 Z493 27),Z3508,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1189,Z4043,Z1189,Z1189⟩,(R Z1902 u69 69),Z2656⟩,⟨⟨(R u6 Z653 6),Z3715,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4158,Z1387,Z1387⟩,Z2117,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3078 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3900,Z892,Z892⟩,(R u63 (R u27 Z1552 27) 63),Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3980,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2511⟩,⟨⟨Z537,Z3568,Z537,Z537⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4079,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1944 70),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z697 7),Z3761,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R (R Z2164 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3150 121) 125),Z141,Z141⟩,⟨Z931,Z3920,Z931,Z931⟩,(R Z1613 u64 64),Z2372⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨Z1110,Z4002,Z1110,Z1110⟩,(R u100 Z1826 100),Z2583⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,⟨Z1306,Z4099,Z1306,Z1306⟩,(R u7 Z1977 7),Z2706⟩,⟨⟨Z735,Z3791,Z735,Z735⟩,(R Z1475 u89 89),Z2214,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3210 u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z3940,Z978,Z978⟩,Z1635,(R u63 Z2396 63)⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1848 100),(R Z2619 u59 59)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨(R (R u27 Z1345 27) u59 59),Z4130,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R Z2034 u36 36),Z2758⟩,⟨⟨(R u1 Z795 1),Z3828,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R u48 Z2242 48),Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3873,Z866,Z866⟩,Z1532,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3966,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z507,Z3515,Z507,Z507⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,(R u6 Z1914 6),Z2665⟩,⟨⟨(R u70 Z668 70),Z3721,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4163,Z1391,Z1391⟩,Z2126,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3098,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3904,Z898,Z898⟩,(R (R Z1582 u91 91) u127 127),(R u48 Z2341 48)⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,Z2547⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z704 7),Z3767,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u91 91),(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨Z188,(R (R (R Z3179 u58 58) u61 61) u64 64),Z188,Z188⟩,⟨(R Z950 u91 91),Z3926,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1619,(R Z2378 u112 112)⟩,⟨⟨Z431,Z3422,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4006,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1831 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3617,Z575,Z575⟩,⟨(R (R Z1318 u89 89) u122 122),Z4116,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1993 71),(R Z2721 u61 61)⟩,⟨⟨(R u48 Z749 48),Z3803,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1484,(R Z2221 u123 123),Z2838⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3944,Z982,Z982⟩,Z1639,Z2419⟩,⟨⟨Z466,Z3472,Z466,Z466⟩,⟨Z1158,Z4027,Z1158,Z1158⟩,Z1860,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,(R u100 Z2049 100),Z2762⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,Z2253,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3877,Z873,Z873⟩,(R u63 Z1538 63),(R Z2324 u105 105)⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R u100 Z1720 100),(R u57 Z2493 57)⟩,⟨⟨(R Z525 u91 91),Z3522,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1207,Z4054,Z1207,Z1207⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R Z2138 u58 58),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3908,Z905,Z905⟩,Z1588,Z2346⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z3990,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1774 100),Z2554⟩,⟨⟨Z554,Z3579,Z554,Z554⟩,⟨Z1277,Z4088,Z1277,Z1277⟩,(R u7 Z1962 7),Z2691⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,Z2183,Z2812⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3183 u58 58) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3930,Z957,Z957⟩,Z1626,(R u48 Z2383 48)⟩,⟨⟨Z440,Z3432,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1835 100),Z2595⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,⟨(R u27 Z1323 27),Z4120,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨Z760,Z3816,Z760,Z760⟩,Z1488,Z2226,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3301,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,Z3948,Z990,Z990⟩,(R u1 Z1650 1),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z473,Z3486,Z473,Z473⟩,⟨Z1172,Z4032,Z1172,Z1172⟩,(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3697,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1379 27),Z4148,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2072 57),Z2767⟩,⟨⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R u100 Z2263 100),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2896,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z3860,Z847,Z847⟩,Z1519,Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3313 u112 112) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,(R u65 Z1670 65),(R u48 Z2440 48)⟩,⟨⟨Z481,Z3498,Z481,Z481⟩,⟨Z1184,Z4039,Z1184,Z1184⟩,Z1892,Z2651⟩,⟨⟨(R u6 Z648 6),Z3710,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1384 27),Z4154,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u57 Z2081 57),Z2777⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3896,Z884,Z884⟩,(R u63 (R u27 Z1547 27) 63),(R u48 Z2333 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1730 100),(R u57 Z2503 57)⟩,⟨⟨Z530,Z3563,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2154,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3138 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3917,Z921,Z921⟩,(R Z1609 u64 64),Z2362⟩,⟨⟨(R u65 Z399 65),Z3390,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z3997,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z560,Z3598,Z560,Z560⟩,⟨(R Z1293 u58 58),Z4096,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),Z2701⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u61 61),(R Z2194 u59 59),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3935,Z975,Z975⟩,Z1631,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z451,Z3441,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1841 100),(R Z2616 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1336 27),Z4127,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2011,Z2753⟩,⟨⟨(R Z789 u112 112),Z3825,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1494,(R u48 Z2235 48),Z2860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3864,Z858,Z858⟩,Z1525,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3961,Z1013,Z1013⟩,Z1693,(R u48 Z2450 48)⟩,⟨⟨Z496,Z3509,Z496,Z496⟩,⟨Z1191,Z4044,Z1191,Z1191⟩,Z1905,Z2658⟩,⟨⟨(R u70 Z661 70),Z3716,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,Z4159,Z1388,Z1388⟩,Z2121,Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3095,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3901,Z894,Z894⟩,(R u63 (R u27 Z1553 27) 63),Z2337⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u6 Z1071 6),Z3981,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2541⟩,⟨⟨Z538,Z3569,Z538,Z538⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4080,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨(R u7 Z700 7),Z3762,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R (R Z2166 u105 105) u122 122),Z2802⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R u125 Z3155 125) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1614,Z2374⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4003,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1827 100),Z2586⟩,⟨⟨Z568,Z3614,Z568,Z568⟩,⟨Z1307,Z4100,Z1307,Z1307⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,Z1481,(R (R Z2217 u105 105) u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 Z3231 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3941,Z979,Z979⟩,Z1636,(R u63 Z2398 63)⟩,⟨⟨Z459,Z3469,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4023,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1849 100),(R Z2620 u59 59)⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,⟨(R (R u27 Z1346 27) u59 59),Z4133,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u100 Z2038 100),Z2759⟩,⟨⟨(R u1 Z798 1),Z3829,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R Z2247 u36 36),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3874,Z868,Z868⟩,Z1534,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3967,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨Z1200,Z4050,Z1200,Z1200⟩,(R u6 Z1915 6),(R Z2670 u36 36)⟩,⟨⟨(R u70 Z670 70),Z3722,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4165,Z1392,Z1392⟩,Z2130,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z3905,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1583 u91 91) u127 127),(R u48 Z2342 48)⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1768 u36 36),Z2548⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,⟨Z1269,Z4085,Z1269,Z1269⟩,(R u70 Z1951 70),Z2688⟩,⟨⟨(R u7 Z706 7),Z3773,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),Z2170,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3927,Z951,Z951⟩,Z1620,(R Z2379 u112 112)⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4007,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1832 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z576,Z3619,Z576,Z576⟩,⟨(R (R Z1319 u89 89) u122 122),Z4117,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1994 71),(R Z2722 u61 61)⟩,⟨⟨(R u48 Z752 48),Z3805,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1485,(R (R Z2222 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z3945,Z985,Z985⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨Z468,Z3479,Z468,Z468⟩,⟨Z1163,Z4028,Z1163,Z1163⟩,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1376 27),Z4137,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R Z2061 u112 112),Z2764⟩,⟨⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R u100 Z2257 100),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3878,Z875,Z875⟩,(R u27 Z1540 27),Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3971,Z1039,Z1039⟩,(R u100 Z1721 100),(R u57 Z2496 57)⟩,⟨⟨(R Z526 u91 91),Z3524,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1210,Z4056,Z1210,Z1210⟩,(R u6 Z1923 6),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z677 70),Z3735,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1412,(R Z2140 u58 58),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z3911,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1589,Z2348⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3993,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1775 100),Z2557⟩,⟨⟨Z555,Z3589,Z555,Z555⟩,⟨Z1281,Z4091,Z1281,Z1281⟩,(R u7 Z1965 7),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2185,Z2813⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3184 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z3931,Z958,Z958⟩,Z1627,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z442,Z3433,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1836 100),Z2601⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,⟨(R u27 Z1327 27),Z4121,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z2002 71),(R u125 Z2728 125)⟩,⟨⟨Z768,Z3817,Z768,Z768⟩,Z1490,Z2227,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3303,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z3951,Z998,Z998⟩,(R u1 Z1653 1),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨Z1174,Z4034,Z1174,Z1174⟩,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3701,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1380 27),Z4149,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u57 Z2074 57),Z2768⟩,⟨⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R u100 Z2264 100),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2899,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3861,Z849,Z849⟩,Z1520,Z2278⟩,⟨⟨(R u71 Z301 71),(R (R Z3314 u112 112) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,(R u65 Z1673 65),(R u48 Z2442 48)⟩,⟨⟨(R u27 Z484 27),Z3500,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1186,Z4041,Z1186,Z1186⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1385 27),Z4155,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u57 Z2083 57),Z2779⟩⟩,⟨⟨⟨Z35,(R (R (R Z3075 u58 58) u59 59) u64 64),Z35,Z35⟩,⟨Z886,Z3897,Z886,Z886⟩,(R u63 Z1549 63),Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3976,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1731 100),(R u57 Z2505 57)⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2158,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3148 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3918,Z925,Z925⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨(R u65 Z405 65),Z3410,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3998,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R Z2566 u58 58)⟩,⟨⟨Z564,Z3602,Z564,Z564⟩,⟨(R Z1294 u58 58),Z4097,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),Z2703⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R Z2195 u59 59),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3199,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3936,Z976,Z976⟩,Z1633,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z453,Z3443,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4019,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1846 100),Z2617⟩,⟨⟨(R Z602 u5 5),Z3645,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1339 27),Z4128,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u48 Z2019 48),Z2754⟩,⟨⟨(R Z791 u112 112),Z3826,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1496,(R u48 Z2236 48),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3866,Z860,Z860⟩,Z1526,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3962,Z1019,Z1019⟩,Z1698,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,(R u6 Z1909 6),Z2660⟩,⟨⟨(R u70 Z664 70),Z3718,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4160,Z1389,Z1389⟩,Z2122,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3902,Z896,Z896⟩,Z1562,Z2339⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3982,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2542⟩,⟨⟨Z539,Z3570,Z539,Z539⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4081,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1947 70),(R u100 Z2685 100)⟩,⟨⟨(R u7 Z701 7),Z3763,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3158,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z945 u91 91),Z3922,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1617,(R Z2376 u112 112)⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4004,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1828 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,(R u71 Z1988 71),Z2712⟩,⟨⟨Z745,Z3793,Z745,Z745⟩,Z1482,(R (R Z2219 u105 105) u123 123),Z2829⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3942,Z980,Z980⟩,Z1637,(R u63 Z2399 63)⟩,⟨⟨Z460,Z3470,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1850 100),Z2627⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,⟨(R (R u27 Z1347 27) u59 59),Z4134,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2040,Z2760⟩,⟨⟨(R u1 Z800 1),Z3830,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,(R u100 Z2251 100),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,Z3875,Z871,Z871⟩,(R u27 Z1535 27),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z313 71),Z3326,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z3968,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1715 u36 36),(R (R u48 Z2461 48) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3519,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1202,Z4052,Z1202,Z1202⟩,(R u6 Z1918 6),(R Z2672 u36 36)⟩,⟨⟨(R u70 Z673 70),Z3724,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,Z2132,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3906,Z902,Z902⟩,(R (R Z1586 u91 91) u127 127),(R u48 Z2343 48)⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1084,Z3988,Z1084,Z1084⟩,(R Z1769 u36 36),Z2551⟩,⟨⟨Z552,Z3577,Z552,Z552⟩,⟨Z1274,Z4086,Z1274,Z1274⟩,Z1952,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),Z2171,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3928,Z952,Z952⟩,Z1623,(R Z2381 u112 112)⟩,⟨⟨Z434,Z3425,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4008,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1833 100),(R Z2593 u122 122)⟩,⟨⟨Z577,Z3620,Z577,Z577⟩,⟨(R (R Z1320 u89 89) u122 122),Z4118,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1997 71),(R Z2724 u61 61)⟩,⟨⟨(R u48 Z755 48),Z3806,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1486,Z2223,Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z3946,Z988,Z988⟩,(R u1 Z1647 1),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z469,Z3481,Z469,Z469⟩,⟨Z1168,Z4029,Z1168,Z1168⟩,Z1869,(R Z2643 u113 113)⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨(R u27 Z1377 27),Z4138,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2067 57),Z2765⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R u100 Z2258 100),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3879,Z876,Z876⟩,(R u63 (R u27 Z1541 27) 63),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1722 100),(R u57 Z2497 57)⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1212,Z4057,Z1212,Z1212⟩,(R u6 Z1924 6),Z2677⟩,⟨⟨(R u70 Z679 70),Z3737,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,(R Z2141 u58 58),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3912,Z911,Z911⟩,Z1590,Z2354⟩,⟨⟨(R u1 Z386 1),Z3385,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3994,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1777 100),Z2560⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,⟨Z1286,Z4092,Z1286,Z1286⟩,(R u7 Z1967 7),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,Z2188,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 Z3186 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3932,Z963,Z963⟩,Z1628,(R u48 Z2387 48)⟩,⟨⟨Z443,Z3434,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4012,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1837 100),Z2607⟩,⟨⟨Z590,Z3639,Z590,Z590⟩,⟨(R u27 Z1328 27),Z4123,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨Z771,Z3820,Z771,Z771⟩,Z1491,(R u48 Z2229 48),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3305,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3952,Z999,Z999⟩,(R u1 Z1655 1),(R u48 Z2436 48)⟩,⟨⟨(R u27 Z477 27),Z3489,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1176,Z4035,Z1176,Z1176⟩,Z1880,Z2647⟩,⟨⟨(R u6 Z642 6),Z3703,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1381 27),Z4150,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2265,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
