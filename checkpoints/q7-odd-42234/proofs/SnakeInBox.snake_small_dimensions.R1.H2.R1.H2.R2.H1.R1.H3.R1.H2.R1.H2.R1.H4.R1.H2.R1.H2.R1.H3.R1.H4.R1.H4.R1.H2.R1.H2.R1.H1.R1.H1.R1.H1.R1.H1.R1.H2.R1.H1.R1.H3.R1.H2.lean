import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136904835899593) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 3473717) (lf 1335331) (lf 1335331)) (node (lf 855787295844221098) (lf 109963242962996) (lf 855787295844221098) (lf 855787295844221098)) (lf 14027432137)) (node (node (lf 647199) (lf 140203907735783) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 3211615) (lf 1384489) (lf 1384489)) (node (lf 1144019871287689374) (lf 131956025983066) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 9076770979996205891734)) (node (node (lf 7822122132367603810436) (lf 16712130793) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 10201636888) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 121510733455517)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 2080775) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 8634112179769926238370))) (node (node (node (lf 73733) (lf 130307900334251) (lf 73733) (lf 73733)) (node (lf 12013887651) (lf 3162431) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 125356808634426) (lf 35738221977629) (lf 35738221977629)) (lf 14698586323)) (node (node (lf 401425) (lf 9372026984762097385646) (lf 401425) (lf 401425)) (node (lf 97318121808009) (lf 3457383) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575585) (lf 16644915320) (lf 12953575585) (lf 12953575585)) (lf 136903762026697)) (node (node (lf 118208171532435) (lf 1711436585126035516) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 14630821978) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 1576312102153994270)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571348) (lf 14362001425) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 130307766132901))) (node (node (node (lf 1630343) (lf 68727060930605) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 3227975) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 138551351017536) (lf 139100906021037) (lf 139100906021037)) (lf 1531270608053633044)) (node (node (lf 12013707411) (lf 132507057856689) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 3359091) (lf 102815948431523) (lf 102815948431523)) (lf 14161584323) (lf 12765570287405265141786)) (node (node (lf 101715094462613) (lf 17114833137) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 1187847) (lf 97318524526761) (lf 97318524526761)) (lf 40136939708425) (lf 140202699579551)) (node (node (lf 4228112411) (lf 3522847) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 2080785) (lf 136902151184565) (lf 136902151184565)) (lf 8707854109071898132676) (lf 1612349146650951718))) (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 56627600613411) (lf 3473749) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356244527) (lf 15705210964) (lf 35738356244527) (lf 35738356244527)) (lf 990910679573102740)) (node (node (lf 46732801155093) (lf 1859763) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 3375485) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 1810525)) (node (node (lf 32437673631771) (lf 1144052860462170304) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 14362001415) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 1859683)) (node (node (lf 1318945) (lf 3408169) (lf 1318945) (lf 1318945)) (node (lf 94902964506261946789871642) (lf 98967321215016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14966972619) (lf 9076843046387410583718)))) (node (node (node (node (lf 9518817198302440767492) (lf 136905372803241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3408183) (lf 6644080675) (lf 6644080675)) (node (lf 855786745484361882) (lf 125356405981236) (lf 855786745484361882) (lf 855786745484361882)) (lf 1728595)) (node (node (lf 1433745) (lf 140203907735727) (lf 1433745) (lf 1433745)) (node (lf 1333088032240467976) (lf 3514795) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 35738356260913) (lf 126459138850916) (lf 35738356260913) (lf 35738356260913)) (lf 119311441764553)) (node (node (lf 1237015) (lf 136905775456441) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 12080685108) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 16980353237)) (node (node (lf 981886983952621714) (lf 3293449) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1387141674136125460) (lf 11274616849) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 129207314784459) (lf 55531981545509))) (node (node (node (lf 1122437) (lf 131407411765419) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 3375425) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810925) (lf 136351925076026) (lf 68723570810925) (lf 68723570810925)) (lf 14430134467)) (node (node (lf 1450129) (lf 62129856716849) (lf 1450129) (lf 1450129)) (node (lf 128105521225897) (lf 3342701) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953526449) (lf 138554572243056) (lf 12953526449) (lf 12953526449)) (lf 14564270233)) (node (node (lf 963857191810515078) (lf 16980353213) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8781505959783715651750) (lf 15436128358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 14967070879)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (node (lf 4228276263) (lf 15301640209) (lf 4228276263) (lf 4228276263)) (lf 6241755205) (lf 1062977070778040484))) (node (node (node (lf 79791760533807327459983364) (lf 13429788191944442740780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 119860189937736) (lf 139101174472885) (lf 139101174472885)) (lf 119311307530389)) (node (node (lf 14161207443) (lf 16175145137) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715875) (lf 3506547) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 121510733439179)) (node (node (lf 101715631349909) (lf 2089209) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 12101424440460528091144) (lf 1827033)) (node (node (lf 6375858207) (lf 3277089) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 105563317338136) (lf 106115288604825) (lf 106115288604825)) (lf 6376005711) (lf 131407277777095))) (node (node (node (lf 1679505) (lf 9298240007368015970476) (lf 1679505) (lf 1679505)) (node (lf 56628003266595) (lf 3408215) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228341807) (lf 17047388244) (lf 4228341807) (lf 4228341807)) (lf 1540282755446358086)) (node (node (lf 83418980840616371454885892) (lf 16712130791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 97926681115943859833552900) (lf 68725718605901)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 417827) (lf 15301640199) (lf 417827) (lf 417827)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 10625473221738958618640) (lf 3522857) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11584825526706189451290) (lf 116559507521576) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040845519) (lf 136904835916005)))) (node (node (node (node (lf 1204359) (lf 9150666052579048063144) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 3522871) (lf 6644129827) (lf 6644129827)) (node (lf 35738222026781) (lf 136351522422836) (lf 35738222026781) (lf 35738222026781)) (lf 5704933395)) (node (node (lf 1695879) (lf 140203773485263) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 3391845) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779502624) (lf 138553766936676) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16711885015)) (node (node (lf 5838675991) (lf 136904835801273) (lf 5838675991) (lf 5838675991)) (node (lf 7449468967) (lf 12885991488) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 139103053717709)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 103915996995749) (lf 12482723857) (lf 103915996995749) (lf 103915996995749)) (lf 129207314768067) (lf 1603336999258325028))) (node (node (node (lf 1105927) (lf 1071986469458493610) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 3522881) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714816837451367415836) (lf 116561118134336) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8043744303020015894674)) (node (node (lf 1812111379) (lf 13577312605488510795824) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5033730115) (lf 17047715964) (lf 5033730115) (lf 5033730115)) (lf 1794139)) (node (node (lf 18143619768329) (lf 17114783935) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 16107217008) (lf 62126769446959) (lf 62126769446959)) (lf 127008023109831) (lf 17114587343)) (node (node (lf 14832607389) (lf 3162391) (lf 14832607389) (lf 14832607389)) (node (lf 1396149972701069334) (lf 1916945) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 13758980293) (lf 1892455))) (node (node (node (lf 7379382255801213173892) (lf 132507057873069) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 3342667) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 131954818023496) (lf 139100905971869) (lf 139100905971869)) (lf 121510599237829)) (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 3408249) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 122610245066907)) (node (node (lf 101715631349897) (lf 2089153) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 12482723847) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614661) (lf 1810649)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 864792845361676440) (lf 119856968712216) (lf 864792845361676440) (lf 864792845361676440)) (lf 6375989319) (lf 128108608413863))) (node (node (node (lf 1679517) (lf 62129856897103) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 3539287) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691405471) (lf 15705227350) (lf 106115691405471) (lf 106115691405471)) (lf 12617996332616565440534)) (node (node (lf 99516339626131) (lf 16577781975) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 12839352759550854397980)) (node (node (lf 87421711769747) (lf 3293443) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550840499) (lf 1916935) (lf 12550840499) (lf 12550840499)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 106113677910169) (lf 3309867) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 126455112319016) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185) (lf 132506789404873)))) (node (node (node (node (lf 1597587) (lf 9150666052578913616040) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 3506491) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627)) (node (node (lf 927837191354318982) (lf 9372026984762366017742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 3539301) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (lf 136903762043033)) (node (node (lf 84023517438318590189256710) (lf 208915598770268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 14228168788) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 6241361941) (lf 3211535) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 13422362641) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173263995074) (lf 128108474425509))) (node (node (node (lf 581639) (lf 68727060930661) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472891) (lf 126456722931776) (lf 139101174472891) (lf 139101174472891)) (lf 46734814781461)) (node (node (lf 5570256915) (lf 132507192107217) (lf 5570256915) (lf 5570256915)) (node (lf 1342097980676988962) (lf 3408241) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644392003) (lf 12765570287955625001034)) (node (node (lf 1261025489527685128) (lf 140204310388927) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62126769446953) (lf 16912523388) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489772093574) (lf 122610245099679)) (node (node (lf 2214846487) (lf 3195163) (lf 2214846487) (lf 2214846487)) (node (lf 170428463366166) (lf 16643981329) (lf 170428463366166) (lf 170428463366166)) (lf 15906513101) (lf 61029808136231))) (node (node (node (lf 630801) (lf 139104127639757) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 3277139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 117661971955796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8117540287063797563540)) (node (node (lf 46731190509587) (lf 2023651) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 3506553) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 999920078253867162)) (node (node (lf 7969822186296669536392) (lf 2072769) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 13422362631) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035271) (lf 1777873)) (node (node (lf 12819095703) (lf 3227943) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120665752) (lf 131951596797976) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14027448519) (lf 135805189808295))) (node (node (node (lf 385041) (lf 132507192090855) (lf 385041) (lf 385041)) (node (lf 783718705347707014) (lf 3539291) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 140200551866543) (lf 17047404630) (lf 140200551866543) (lf 140200551866543)) (lf 122609976533143)) (node (node (lf 117108525703317) (lf 3080313) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 1187845) (lf 12684992677) (lf 12684992677)) (lf 125907840344261) (lf 16980353243)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 16643981319) (lf 12550824083) (lf 12550824083)) (lf 50033081294923) (lf 15504007363)) (node (node (lf 10805813401) (lf 3309873) (lf 10805813401) (lf 10805813401)) (node (lf 105015911276715) (lf 138549740404776) (lf 105015911276715) (lf 105015911276715)) (lf 14027448525) (lf 128108608430249))))) (node (node (node (node (node (lf 286739) (lf 136904835899561) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 3506485) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221082) (lf 116560312827956) (lf 855787295844221082) (lf 855787295844221082)) (lf 16174948557)) (node (node (lf 647215) (lf 132507192058063) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 3277151) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019871287591070) (lf 136354072559706) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 9076798002144061472918)) (node (node (lf 7822230218758660702340) (lf 16712130777) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 11274616837) (lf 3288719403) (lf 3288719403)) (lf 8412670170696942895236) (lf 139103053766861)) (node (node (lf 120409073868947) (lf 3178761) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 2080903) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 1876069))) (node (node (node (lf 172037) (lf 130307900137643) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 3211583) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311925) (lf 126456320278586) (lf 68723839311925) (lf 68723839311925)) (lf 14295916739)) (node (node (lf 663569) (lf 1974385) (lf 663569) (lf 663569)) (node (lf 128104984289445) (lf 3539303) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953559225) (lf 16913350780) (lf 12953559225) (lf 12953559225)) (lf 119311307448473)) (node (node (lf 711652314142883974) (lf 1711436585126035516) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226791) (lf 15301640197) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 14967070935)) (node (node (lf 12684861595) (lf 3391763) (lf 12684861595) (lf 12684861595)) (node (lf 828761849185206420) (lf 14362484822) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 128108474179749))) (node (node (node (lf 1122313) (lf 68726792429645) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 3375433) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021021) (lf 17047224384) (lf 139100906021021) (lf 139100906021021)) (lf 12544200348022960848916)) (node (node (lf 14161191059) (lf 16175177937) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 3391859) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 122610379350227)) (node (node (lf 119307280507029) (lf 2089213) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 1105937) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453641) (lf 9371950412022486253726)) (node (node (lf 6375596059) (lf 3178785) (lf 6375596059) (lf 6375596059)) (node (lf 101716973658265) (lf 2080913) (lf 101716973658265) (lf 101716973658265)) (lf 1695823) (lf 13208364209366475784230))) (node (node (node (lf 9887797121271134814212) (lf 139104127590573) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154452519) (lf 3490133) (lf 3154452519) (lf 3154452519)) (node (lf 35738356244511) (lf 131955623329876) (lf 35738356244511) (lf 35738356244511)) (lf 1761367)) (node (node (lf 46732801187861) (lf 1728691) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 3391869) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 51133398294605)) (node (node (lf 32437539397651) (lf 3162371) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 14362402902) (lf 3557187619) (lf 3557187619)) (lf 114912455598217) (lf 6913040483)) (node (node (lf 35736342749213) (lf 3424553) (lf 35736342749213) (lf 35736342749213)) (node (lf 11584834534455804051498) (lf 102265856147496) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040714443) (lf 9076870068535266164902)))) (node (node (node (node (lf 1204357) (lf 132506789159081) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3424567) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 126455917625396) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 1695889) (lf 140203773485287) (lf 1695889) (lf 1695889)) (node (lf 1333091880732508168) (lf 3228003) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 35738356162593) (lf 15705342052) (lf 35738356162593) (lf 35738356162593)) (lf 136903762043093)) (node (node (lf 1677910035) (lf 16712016089) (lf 1677910035) (lf 1677910035)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 14832803997)) (node (node (lf 1286173) (lf 3178765) (lf 1286173) (lf 1286173)) (node (lf 1387137825643986964) (lf 11275477032) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120410416439491) (lf 59930162274341))) (node (node (node (lf 1220741) (lf 129207851638955) (lf 1220741) (lf 1220741)) (node (lf 29140078338083) (lf 3408193) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570810909) (lf 138550948364346) (lf 68723570810909) (lf 68723570810909)) (lf 14430134419)) (node (node (lf 1712273) (lf 62129722499121) (lf 1712273) (lf 1712273)) (node (lf 6789194545579406164104) (lf 3162479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7121298999747529801888) (lf 17047617648) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16711884953)) (node (node (lf 1253401) (lf 139104060407996) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 1916933) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 14967038159)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (node (lf 4228276247) (lf 15302008932) (lf 4228276247) (lf 4228276247)) (lf 7315497029) (lf 1044961022799544484))) (node (node (node (lf 79791760605864921497911300) (lf 132507057873125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 3490121) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 125357748158536) (lf 139101174472877) (lf 139101174472877)) (lf 121510330785989)) (node (node (lf 12013756563) (lf 132506789224625) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 3539315) (lf 129205167055019) (lf 129205167055019)) (lf 14161633475) (lf 121510733439131)) (node (node (lf 101715094446217) (lf 17114800321) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 11275395112) (lf 106114751766697) (lf 106114751766697)) (lf 1477220814650114056) (lf 14967054497)) (node (node (lf 86441664369572614550798358) (lf 3522851) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184553) (lf 109961363914776) (lf 136902151184553) (lf 136902151184553)) (lf 7449747535) (lf 131407277777063))) (node (node (node (lf 1286277) (lf 9298226494919463764140) (lf 1286277) (lf 1286277)) (node (lf 6912532515) (lf 3424599) (lf 6912532515) (lf 6912532515)) (node (lf 4228341791) (lf 119861129461846) (lf 4228341791) (lf 4228341791)) (lf 1540282755446358038)) (node (node (lf 86321931657363) (lf 16712130775) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 3506557) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 68725718605853)) (node (node (lf 50031738707987) (lf 3227907) (lf 50031738707987) (lf 50031738707987)) (node (lf 417811) (lf 15301927012) (lf 417811) (lf 417811)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 10625612834976808796176) (lf 3162411) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11584834533905444192282) (lf 117659019165736) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8781650092566125297862) (lf 128108608659657)))) (node (node (node (node (lf 1335431) (lf 8855486620552901755048) (lf 1335431) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 3359035) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311931) (lf 138550545711156) (lf 68723839311931) (lf 68723839311931)) (lf 6107619411)) (node (node (lf 1433759) (lf 140203773485231) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 3424613) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047604256) (lf 17047519332) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 14564384921)) (node (node (lf 2080563219) (lf 1121531562716496056) (lf 2080563219) (lf 2080563219)) (node (lf 7449600047) (lf 13422362629) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995733) (lf 12483436602) (lf 103915996995733) (lf 103915996995733)) (lf 981897982156300482) (lf 1603340847750348836))) (node (node (node (lf 73735) (lf 1062978719843958954) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187765) (lf 117660629778496) (lf 106115557187765) (lf 106115557187765)) (lf 1744981)) (node (node (lf 3422724115) (lf 1657386792661942320) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 52233044189259)) (node (node (lf 18143619751945) (lf 17114718431) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 16643981317) (lf 35737416605737) (lf 35737416605737)) (lf 7896134315035445444742) (lf 17114587295)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 170428463464486) (lf 1917073) (lf 170428463464486) (lf 170428463464486)) (lf 14832738507) (lf 61029808365639))) (node (node (node (lf 7379454313395251101828) (lf 139104127639781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229502117) (lf 3178833) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084401006900703232156) (lf 136352864600136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311307415701)) (node (node (lf 29138736029715) (lf 811059) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 3424633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734143692867) (lf 122610245001371)) (node (node (lf 6789122479188201341064) (lf 2072825) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 12483354682) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125765) (lf 14832836769)) (node (node (lf 10671579287) (lf 3309861) (lf 10671579287) (lf 10671579287)) (node (lf 1116998273120764072) (lf 125354526933016) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 7449731143) (lf 135805726941383))) (node (node (node (lf 1679533) (lf 62129856897071) (lf 1679533) (lf 1679533)) (node (lf 127004935774371) (lf 3359067) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117051) (lf 131955757547606) (lf 140200686117051) (lf 140200686117051)) (lf 122610110881991)) (node (node (lf 117108525670547) (lf 1144050661371723990) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 1089543) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 12839492372788972978204)) (node (node (lf 102815008792731) (lf 3326211) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170915) (lf 1917063) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 10805829785) (lf 3178801) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 15704850472) (lf 103916399648939) (lf 103916399648939)) (lf 12396576851988690042896) (lf 132506789404841)))) (node (node (node (node (lf 1597603) (lf 131407546245323) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 3522875) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860077) (lf 116560715481146) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579)) (node (node (lf 1187857) (lf 9372026984762366017710) (lf 1187857) (lf 1187857)) (node (lf 101716168335497) (lf 3359079) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575609) (lf 138553901154406) (lf 12953575609) (lf 12953575609)) (lf 14564368585)) (node (node (lf 87421443301523) (lf 208915598770236) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 14362001413) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 52232909938719)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 101716973625493) (lf 13422960712) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 130307497681093))) (node (node (node (lf 1122439) (lf 62129722662989) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 15705047104) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293)) (node (node (lf 82814444134824463330082835) (lf 16175194345) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1342104577880981547) (lf 3441009) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97322144410151951708749891) (lf 104575551798932480008470554)) (node (node (lf 1261025489527668744) (lf 140204310257855) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 91880723694654925561987088) (lf 2080773) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489704943750) (lf 140202699612367)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 1396149972701069334) (lf 16644186232) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14832738501) (lf 1612349146651181126))) (node (node (node (lf 237573) (lf 139104127639725) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 3375445) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 119860995244116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 990910679573217428)) (node (node (lf 46732801122323) (lf 2023635) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3539321) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 999920078253801626)) (node (node (lf 7969822190145161576584) (lf 2040049) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827363070096) (lf 13422878792) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455614601) (lf 1777825)) (node (node (lf 14966579351) (lf 3309863) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 136349643374616) (lf 1531963) (lf 1531963)) (lf 14966989007) (lf 9076870068535266394310))) (node (node (node (lf 647185) (lf 140203907735787) (lf 647185) (lf 647185)) (node (lf 1035920284480454790) (lf 3277149) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140200551866527) (lf 125358956118106) (lf 140200551866527) (lf 140200551866527)) (lf 9076798002144061571270)) (node (node (lf 117110136316053) (lf 3080313) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 1089553) (lf 15906218149) (lf 15906218149)) (lf 125908377215173) (lf 14832853149)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 837768498751226002) (lf 16644104312) (lf 837768498751226002) (lf 837768498751226002)) (lf 1486230763086635074) (lf 15504007331)) (node (node (lf 12953329821) (lf 3375413) (lf 12953329821) (lf 12953329821)) (node (lf 105015911276699) (lf 17047027752) (lf 105015911276699) (lf 105015911276699)) (lf 14027448521) (lf 136905372803301))))) (node (node (node (node (node (lf 548883) (lf 128108474212521) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 3522869) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844155546) (lf 117659824472116) (lf 855787295844155546) (lf 855787295844155546)) (lf 16174948553)) (node (node (lf 9961593105864873607174) (lf 132507192058031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663433) (lf 3318163) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019321196232862) (lf 138553095848026) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9076798001593970114710)) (node (node (lf 7822230220957683957892) (lf 16712130745) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 11275378728) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 139103053766813)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 10200743953) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 59930162520133))) (node (node (node (lf 303109) (lf 131407411962059) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 3277119) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 15704997946) (lf 68723839311917) (lf 68723839311917)) (lf 14295916691)) (node (node (lf 1187977) (lf 62129856946257) (lf 1187977) (lf 1187977)) (node (lf 101716168319113) (lf 3178861) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559217) (lf 2081002) (lf 12953559217) (lf 12953559217)) (lf 136903762026649)) (node (node (lf 963853893275631750) (lf 16980484317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16040452263) (lf 15301910628) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 14967070927)) (node (node (lf 14832345243) (lf 3490067) (lf 14832345243) (lf 14832345243)) (node (lf 846776247694688404) (lf 14630469649) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 130307497435301))) (node (node (node (lf 40134926082057) (lf 68726792429613) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 3408201) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138605) (lf 116561655005256) (lf 106115557138605) (lf 106115557138605)) (lf 1531274456545656852)) (node (node (lf 10403111059) (lf 16175177905) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 3424627) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 122610379350219)) (node (node (lf 101715631349911) (lf 17114833089) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 1187975) (lf 132503030849709) (lf 132503030849709)) (lf 44535120437257) (lf 1827037)) (node (node (lf 4228112407) (lf 3211553) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 98966247473176) (lf 136901614280873) (lf 136901614280873)) (lf 5436465227) (lf 128108608643271))) (node (node (node (lf 1286289) (lf 9298240007368016167116) (lf 1286289) (lf 1286289)) (node (lf 56628003282983) (lf 3539285) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592303) (lf 136353669906516) (lf 4362592303) (lf 4362592303)) (lf 47834326425623)) (node (node (lf 83417800140907063963435012) (lf 135255098540210) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 68725718605909)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 14630469639) (lf 3557187603) (lf 3557187603)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 35736342749209) (lf 3457321) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834534455804051482) (lf 105564391079976) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14966972615) (lf 9076870067985174806694)))) (node (node (node (node (lf 1335429) (lf 136904835670185) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 3473719) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026805) (lf 15704948788) (lf 35738222026805) (lf 35738222026805)) (lf 6107603027)) (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 1333091880732491784) (lf 3309923) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1441187619047702576) (lf 131956697071716) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 119311441764505)) (node (node (lf 2080579607) (lf 16712016057) (lf 2080579607) (lf 2080579607)) (node (lf 4228243499) (lf 12483338298) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 16980353229)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 1387141674136010772) (lf 12080021521) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129206509461699) (lf 1603340847750594628))) (node (node (node (lf 1351813) (lf 1071986469458690250) (lf 1351813) (lf 1351813)) (node (lf 55528357404707) (lf 3440961) (lf 55528357404707) (lf 55528357404707)) (node (lf 95507501207548606221221916) (lf 17047175226) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14698569923)) (node (node (lf 1204243) (lf 1657386792662171728) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3211631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1597507) (lf 138555109113976) (lf 1597507) (lf 1597507)) (lf 136903761928345)) (node (node (lf 18143619768341) (lf 17114783983) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 1917061) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 17114587351)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 3422871575) (lf 15435874321) (lf 3422871575) (lf 3422871575)) (lf 7315628109) (lf 1062975421309026468))) (node (node (node (lf 110512261243017) (lf 139104396091627) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 126457259802696) (lf 139101174472861) (lf 139101174472861)) (lf 121510330785941)) (node (node (lf 14161240211) (lf 16174948529) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 3252619) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 121510733373595)) (node (node (lf 119307280490633) (lf 2089201) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 12080021511) (lf 132503030833321) (lf 132503030833321)) (lf 1477224663142154248) (lf 1827025)) (node (node (lf 10805829787) (lf 3178789) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184537) (lf 116558433779736) (lf 136902151184537) (lf 136902151184537)) (lf 5302214727) (lf 135805324288199))) (node (node (node (lf 1417349) (lf 9298240007367613317292) (lf 1417349) (lf 1417349)) (node (lf 6912598055) (lf 3473751) (lf 6912598055) (lf 6912598055)) (node (lf 11732417495893935505438) (lf 125358687682646) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1540278906820018198)) (node (node (lf 99516071190675) (lf 17114783975) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 3539325) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 68725718556749)) (node (node (lf 10404224882845128286226) (lf 3260675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 15435874311) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 13060754226330580041762)) (node (node (lf 106113677910173) (lf 3244331) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559987) (lf 119858042454056) (lf 105016045559987) (lf 105016045559987)) (lf 1712209) (lf 128108608659625)))) (node (node (node (node (lf 1597575) (lf 9150634525732254580904) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 3391803) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 17047126068) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171)) (node (node (lf 1695903) (lf 140203773452495) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 3457381) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187618913386528) (lf 15705358438) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 136903762043081)) (node (node (lf 5838659603) (lf 2072701) (lf 5838659603) (lf 5838659603)) (node (lf 11879702699) (lf 13422862408) (lf 11879702699) (lf 11879702699)) (lf 47834057990211) (lf 9298154428528259072156)) (node (node (lf 6241394717) (lf 3326221) (lf 6241394717) (lf 6241394717)) (node (lf 99517816152213) (lf 12885426193) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 130307766132963))) (node (node (node (lf 188423) (lf 1071985919098699946) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 3457347) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187757) (lf 119859653066816) (lf 106115557187757) (lf 106115557187757)) (lf 51132995625029)) (node (node (lf 1812127763) (lf 1657386792527724592) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 52233044189211)) (node (node (lf 1261025489527685140) (lf 17114718399) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 62125695672361) (lf 16644087928) (lf 62125695672361) (lf 62125695672361)) (lf 8486430125394151096454) (lf 122610245099727)) (node (node (lf 1302559) (lf 3522841) (lf 1302559) (lf 1302559)) (node (lf 170428463464470) (lf 16107044881) (lf 170428463464470) (lf 170428463464470)) (lf 15906480331) (lf 61029808365607))) (node (node (node (lf 237585) (lf 130307900350669) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 3211601) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 138551887888456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 121510330671253)) (node (node (lf 46730922074131) (lf 679987) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530236715075) (lf 120410684874907)) (node (node (lf 7969714099905612644488) (lf 16980582593) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 12885426183) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147973) (lf 1810641)) (node (node (lf 12819095707) (lf 3162407) (lf 12819095707) (lf 12819095707)) (node (lf 1116998273120764056) (lf 126454038577176) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 7449862223) (lf 135805726941351))) (node (node (node (lf 918828892453732484) (lf 1648379043718479918) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338443943) (lf 3391835) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117039) (lf 136353804124246) (lf 140200686117039) (lf 140200686117039)) (lf 135804250415303)) (node (node (lf 117110136283283) (lf 2039929) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 1106053) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 14832853205)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170899) (lf 16107044871) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 12953329823) (lf 3211569) (lf 12953329823) (lf 12953329823)) (node (lf 103916399648923) (lf 131952670539816) (lf 103916399648923) (lf 103916399648923)) (lf 12396716465226540220432) (lf 136904835915977)))) (node (node (node (node (lf 873787397950718084) (lf 131407546245291) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 3178813) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (lf 102157552558725185994768402)) (node (node (lf 139273) (lf 8855513644349823500462) (lf 139273) (lf 139273)) (node (lf 128105521160359) (lf 3408231) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691323553) (lf 17047535718) (lf 106115691323553) (lf 106115691323553)) (lf 16711885013)) (node (node (lf 118207768879251) (lf 208915598639164) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 14362386518) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 12913148743045081579550)) (node (node (lf 85837127663781805736280084) (lf 3260687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996881045) (lf 14227767313) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 125909316706469))) (node (node (node (lf 1237127) (lf 62129722662957) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 3342661) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665309) (lf 131954281152576) (lf 103916399665309) (lf 103916399665309)) (lf 1531274456545771588)) (node (node (lf 10134659219) (lf 132507192074417) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 3457393) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 12765570287955625000986)) (node (node (lf 88520954929301) (lf 140203773386943) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 2080901) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 140202699612319)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703145) (lf 16912449553) (lf 106115288703145) (lf 106115288703145)) (lf 15906480325) (lf 1612349146651181094))) (node (node (node (lf 368645) (lf 132507057823949) (lf 368645) (lf 368645)) (node (lf 8412526040113757855876) (lf 3391829) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (lf 972894631594852500)) (node (node (lf 29139004497941) (lf 2023603) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 990912328639266970)) (node (node (lf 7969822190145161560200) (lf 2040001) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466419) (lf 14227767303) (lf 1466419) (lf 1466419)) (lf 128107668906183) (lf 1712289)) (node (node (lf 14966841503) (lf 3326247) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399003) (lf 138548666662936) (lf 34638710399003) (lf 34638710399003)) (lf 16040730831) (lf 9076870068535266394278))) (node (node (node (lf 253959) (lf 132507192090831) (lf 253959) (lf 253959)) (node (lf 1035923583082487942) (lf 3342685) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 864796144299262110) (lf 126458467762266) (lf 864796144299262110) (lf 864796144299262110)) (lf 8191327264458147414166)) (node (node (lf 117110136348821) (lf 3080313) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 1187973) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 16912449543) (lf 1482805) (lf 1482805)) (lf 1486237360290627659) (lf 15772442819)) (node (node (lf 12953329817) (lf 3391797) (lf 12953329817) (lf 12953329817)) (node (lf 105015911211163) (lf 102266661453876) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595529) (lf 132506789388489))))) (node (node (node (node (node (lf 548899) (lf 136905372803273) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 3359031) (lf 3422855203) (lf 3422855203)) (node (lf 846779546229620890) (lf 119858847760436) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855378520966094717072)) (node (node (lf 1302673) (lf 140203907735759) (lf 1302673) (lf 1302673)) (node (lf 1333091880732508196) (lf 3342687) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1581121) (lf 17047437402) (lf 1581121) (lf 1581121)) (lf 14564384981)) (node (node (lf 7822230220957885309060) (lf 136905775456473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228259887) (lf 12080021509) (lf 4228259887) (lf 4228259887)) (lf 8412670172896167501956) (lf 14832804045)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387141674136125476) (lf 10201735192) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 129206375243971) (lf 59930162520101))) (node (node (node (lf 565253) (lf 131407411962027) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311901) (lf 131953878499386) (lf 68723839311901) (lf 68723839311901)) (lf 14698602707)) (node (node (lf 1319057) (lf 62129856946225) (lf 1319057) (lf 1319057)) (node (lf 128105521160357) (lf 3309933) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953559201) (lf 136355548954736) (lf 12953559201) (lf 12953559201)) (lf 16711885001)) (node (node (lf 963857191877664902) (lf 16980484285) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16040583343) (lf 15435874309) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 17114587355)) (node (node (lf 10805813397) (lf 3522835) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 14630920282) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 1062977070778040516))) (node (node (node (lf 79790579942186610048679940) (lf 13429734148748914294828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 3424585) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 117661166649416) (lf 106115557138589) (lf 106115557138589)) (lf 119311307530437)) (node (node (lf 12013723795) (lf 16175145169) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 3473779) (lf 102816082649251) (lf 102816082649251)) (lf 14161600707) (lf 122610379350171)) (node (node (lf 88520954912905) (lf 17114800369) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 1477224663142154308) (lf 14967087265)) (node (node (lf 6375596055) (lf 3244321) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 102264782405656) (lf 136901614280857) (lf 136901614280857)) (lf 5436465223) (lf 135805726957799))) (node (node (node (lf 1417361) (lf 9298240007368016167084) (lf 1417361) (lf 1417361)) (node (lf 6912548903) (lf 3359063) (lf 6912548903) (lf 6912548903)) (node (lf 4362592287) (lf 138552693194836) (lf 4362592287) (lf 4362592287)) (lf 52232641372183)) (node (node (lf 83418980732527781374738436) (lf 17114800375) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 3441021) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 51133398294557)) (node (node (lf 50029859659795) (lf 3195139) (lf 50029859659795) (lf 50029859659795)) (node (lf 483379) (lf 14630838362) (lf 483379) (lf 483379)) (lf 119310502109321) (lf 6778806307)) (node (node (lf 35736342732825) (lf 3506473) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584834534455803985946) (lf 109962437656616) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040714439) (lf 132506789404901)))) (node (node (node (node (lf 1597573) (lf 9150666052579048063176) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 3506487) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026797) (lf 131953475846196) (lf 35738222026797) (lf 35738222026797)) (lf 5704933443)) (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 3375461) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702560) (lf 136354743648356) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 14564384969)) (node (node (lf 47830836387863) (lf 16711884985) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 12885426181) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 16980353181)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740181) (lf 12080783412) (lf 101716973740181) (lf 101716973740181)) (lf 129207314800843) (lf 1603340847750594596))) (node (node (node (lf 1613957) (lf 1071986469458690218) (lf 1613957) (lf 1613957)) (node (lf 55528894275619) (lf 3473729) (lf 55528894275619) (lf 55528894275619)) (node (lf 95509714830349899919622172) (lf 109964048269376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14698569875)) (node (node (lf 1543675923) (lf 1657386792662171696) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3244399) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4765294659) (lf 17047683192) (lf 4765294659) (lf 4765294659)) (lf 9150562459341049888920)) (node (node (lf 13745439023113) (lf 17114783967) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 16107044869) (lf 62125695688745) (lf 62125695688745)) (lf 127008023044291) (lf 14967038111)) (node (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (node (lf 4228177943) (lf 15436226662) (lf 4228177943) (lf 4228177943)) (lf 14027432139) (lf 1062977070777794724))) (node (node (node (lf 6198790635083801870468) (lf 132507057873101) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 3244363) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 15705112648) (lf 139100905971885) (lf 139100905971885)) (lf 117112149942421)) (node (node (lf 7748434236364146507923) (lf 8892402629997261095088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 8338874188302428700867) (lf 122610245066955)) (node (node (lf 119309428007061) (lf 17114734785) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607917) (lf 12080701492) (lf 132504104607917) (lf 132504104607917)) (lf 1477224663142137864) (lf 1826977)) (node (node (lf 10805829783) (lf 3195173) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 117657945423896) (lf 136901614182553) (lf 136901614182553)) (lf 6375989323) (lf 135805324288167))) (node (node (node (lf 1417373) (lf 1957999) (lf 1417373) (lf 1417373)) (node (lf 88859811084653856798556166) (lf 3490135) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691405487) (lf 126458199326806) (lf 106115691405487) (lf 106115691405487)) (lf 1540282755446259734)) (node (node (lf 117108257235091) (lf 17114783959) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 3383707) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 15436144742) (lf 3959840787) (lf 3959840787)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 10805829789) (lf 3260715) (lf 10805829789) (lf 10805829789)) (node (lf 105016045559979) (lf 125355600674856) (lf 105016045559979) (lf 105016045559979)) (lf 62127843434569) (lf 136905372803303)))) (node (node (node (node (lf 1335443) (lf 9150666052579047833768) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 3440955) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123)) (node (node (lf 1695919) (lf 140203773452463) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 3506533) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575613) (lf 131956831289446) (lf 12953575613) (lf 12953575613)) (lf 119311441666201)) (node (node (lf 5838725143) (lf 68726792364093) (lf 5838725143) (lf 5838725143)) (node (lf 11879702695) (lf 14227767301) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 1826911)) (node (node (lf 4093878293) (lf 3162383) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447589) (lf 12886089792) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 128108474425541))) (node (node (node (lf 319495) (lf 1941613) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 3490115) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187741) (lf 125357211287616) (lf 106115557187741) (lf 106115557187741)) (lf 51132995624981)) (node (node (lf 3422773267) (lf 16175194349) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 51133398278171)) (node (node (lf 1261021641035644936) (lf 17114587327) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62126769446957) (lf 16912449541) (lf 62126769446957) (lf 62126769446957)) (lf 8486466154191170060422) (lf 140202699612375)) (node (node (lf 2214846491) (lf 3162395) (lf 2214846491) (lf 2214846491)) (node (lf 170427658059798) (lf 16107315312) (lf 170427658059798) (lf 170427658059798)) (lf 14027432133) (lf 56631493189671))) (node (node (node (lf 368657) (lf 130307900350637) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 3342673) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 17047289928) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 990910679573217476)) (node (node (lf 29139004465171) (lf 203416228479026) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 999920078253867210)) (node (node (lf 7969822190145161576596) (lf 2072817) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 12886007872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 110514274869385) (lf 1810593)) (node (node (lf 14966579355) (lf 3211559) (lf 14966579355) (lf 14966579355)) (node (lf 1116994424494424216) (lf 15704719384) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14027448523) (lf 131407143297191))) (node (node (node (lf 253969) (lf 1648378493358686254) (lf 253969) (lf 253969)) (node (lf 127005338427555) (lf 3440987) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117023) (lf 138552827412566) (lf 140200686117023) (lf 140200686117023)) (lf 119311441649815)) (node (node (lf 99516339658901) (lf 3080313) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 139269) (lf 15906250925) (lf 15906250925)) (lf 117111747322053) (lf 14832853197)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824099) (lf 16107233392) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 15772475619)) (node (node (lf 106113677893785) (lf 3244337) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 136350717116456) (lf 103916399583387) (lf 103916399583387)) (lf 114912858317001) (lf 136904835915945)))) (node (node (node (node (lf 1089541) (lf 130307900334283) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 3277117) (lf 12013854883) (lf 12013854883)) (node (lf 35738221977645) (lf 119859250413626) (lf 35738221977645) (lf 35738221977645)) (lf 14430150867)) (node (node (lf 270353) (lf 9372026984762365821102) (lf 270353) (lf 270353)) (node (lf 128104447402121) (lf 3424615) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575601) (lf 16108044400) (lf 12953575601) (lf 12953575601)) (lf 14564368537)) (node (node (lf 118208171548823) (lf 1711436585126035516) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 14630469637) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 1576312102422429726)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571364) (lf 14228267092) (lf 846777897163571364) (lf 846777897163571364)) (lf 5167996997) (lf 130307766132933))) (node (node (node (lf 1368199) (lf 68727060930637) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 3211591) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 136352327729216) (lf 139100906021045) (lf 139100906021045)) (lf 1531274456545771540)) (node (node (lf 10403094675) (lf 16175177961) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 12765561280206010400794)) (node (node (lf 84122774184073) (lf 1148553160883421374) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191824) (lf 139271) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 140202699579599)) (node (node (lf 2080595991) (lf 3522845) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703129) (lf 16912621692) (lf 106115288703129) (lf 106115288703129)) (lf 15906611405) (lf 1612345298024710182))) (node (node (node (lf 368669) (lf 132507057823917) (lf 368669) (lf 368669)) (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 126458065109076) (lf 4362592315) (lf 4362592315)) (lf 990909030104334484)) (node (node (lf 46731190542357) (lf 1859795) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 999919527894007962)) (node (node (lf 1269787) (lf 1974465) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 14228185172) (lf 434227) (lf 434227)) (lf 119311039013061) (lf 999920078052524192)) (node (node (lf 8191210140627843104918) (lf 3375401) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064487963) (lf 17046896664) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023) (lf 8781695141208057757862))) (node (node (node (lf 385055) (lf 132507192090799) (lf 385055) (lf 385055)) (node (lf 1035923583015338118) (lf 3162463) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1144019871287689390) (lf 15705260122) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 9076798002144061571222)) (node (node (lf 6641530511650192507012) (lf 3080313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 10200743941) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7822338331541218279556) (lf 139103053766869)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834789) (lf 16912539772) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 15772442787)) (node (node (lf 7084274890716363292816) (lf 3424565) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 102816351084699) (lf 105565196386356) (lf 102816351084699) (lf 102816351084699)) (lf 16174948559) (lf 132506789388457))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c07d815902ae2a440298cb50cba196c37085bb035601d412683a70816113c48e8b36952334fc4d08aff0212381c47d8ad112ee29743a38dc3162e03ec0ab815915222bc400f804d1606368c5938e271a8a2c3c25383a111c60dd41b9865d09da00726a2cd531c562cba3a3c109163635144d08aff021203ec30f81570cb61d1c33f4d3f9c0e268457f802700420efc1e18b0f1606354c5978e2f1b4623ec5938ad115ae25dc4bd8a5d149238ac69f8b1b1b862c5c3518e2c9c5f381c4d08aff077e2c3c1e18b031aa62cbc01380211b4623ec5938ad115ae25dc4bd8a5d1522292469f8b1b1b862c5c07d8e2b1c4e38b6589854b1b42142412f87e29c57220459d4e27804e00947138b230f223684714c76104be1f72713caf1003e1dbc27d87db0f561974291824b0c4a007269fce070212368412f8d3e9aa7009401083391aa5381e7038b3293fb25dc4fe8d3c94d72b545354e2595de299a711c3390519388669d8a8e934304444d04a25933a2ac45124e1f8bf2170270ec5130f75386e3b888e49c3300940118e1786be361a70ac2510ffe1dc442587a894ff2b7453f4de186e210cc1cf4da384ce36824d0ce0702122ccc58d80270046008447d8ad115ae25dc4bd8a5d1492368c343868f0e922c5c58986410c122cec4778de10d0925d604289751341368e59988fb15a225dc52e8b1b167623bc6d18d459a8a2c5a709c41907c93846470882e9bc7189c6f14e0f964e37ec5914e0d91aa1902705c4bd0a6938261af838a9c0f252459d4d45804e008c6a24e05887e24aa701c1830811380642e807493d325fc4f449e395aa278a6ffcdf7123937f66c18d389bf7009c0128d609bf313ec3d34df7997a27fa6faccbd14bd37ce3b187ba9be3144c6f7c7630f7d37b66ef89e09bd714a43ed4de9864602626f3cde5145526ce4d9897d92fa287656c88fa885f28742174de595ca27f26a2c6411a8a182458f8de38e4619fa6f0c5090a95377e5728a909bbb04ec6edcad91bb32a244d94d3391d634ca6ebcdcf11f1375627d87aa9ba71c1c6e8c4f70cad281e5038aef145125e64bc8ad2936f2b744db4dcf95a62b545164dcd901a35da6e5c1dd090537261b8840293732b7c4dc4dc7907234da6e2c7250b1e1b6a6e1c027004636ea6e0c251100a1ea26dfcad715421ef26dec4fd00e936ee30586409b73104c48e49e592f627926dbc7351b6b163c36f4db389e2195a6d8c86300e936be4778da29b5b23f448e8dab95a236a65728ae29a8b009c0118d449b3f281c4c08d9e9b4f11cc6684da592ee2a726d1c61f0d0e1cb433f4da1804a00846a7cd4f051135766ae89e49b3f277c1444d9d8e721a126cdc3b31b3335645034d918c4236426cbcd13070d365620683e29b27164436f4d918dea1b62502c97f1409363e3208d8d94ba362e4bb8d8995a223ea225c44b00e9361e47e8ad115ca27f41c54d8592fa298a6c1c641152b2a5455f8a609b03298c6bfca89140535f65228d7b95ca29726bcc8eb0d22244a6bbc3c5122535d66818a009ae735442a54d3f804e008469f8b1311fa2b5c4bd8a490a9614243f087610ede35ac5914d7190722c8a6b7c7bb1adb34ec5674d6b804e00946b4c7911acf345447e4d6595a62b5455d4d638e6e1a124b7c96f02dd35863b187909abf29246aecabf15ad356e4b289eb0571276656689d8942726045094d599302355e56788fc9aab0094011838a9a8714a46a14d53851a353e6a789e4949725f45254d519492353e4bd8d4195ae23f269fc8f1004e00940118d3f0a522b446a18977162e2974548864111a21e446a04d4d8a3219a42ea87ba9a8f14a43f04a41959a290269fcd3f1a8d352e289854a9a93184c38c85190cd1351e47e8b329a8b18343204d438c3e1a243404d4196461dbc3f587e09a2723f44f7cd1313f925be4de896f13de0ae269fc8f10a521fd434a87e111be1a0269ec36108320e1a69dcaef153534e627087909a6f1d8c3c74d3589fa194c1d28447088a01d2699c61f0d1619fa698c7ab0f5216f442f80749a5f1eac3d485bd09fd348e2f38d229a5b225c2f380989a570b3441a4d2984e61fdc3f04d2790f220d2692c8e911c9348e19380989a431dec00e4d1f8b6a0bc403a4d1d858e102268dc5b50db934663de828715362bbc4ef4d1791c60fd436c4d159522344e5728ad09a23045c08a8cc4941b2834550cabf1541343e068863e9a1b08943d64d0b91de11ec3a0893e9a13100c0ee86d89a0f060c36c4d0595ae1e34681c97b1529340608883b499ff099c1d94cfd8b7e20b267dc97713fa0e2267cc8ed19ef1ddc4724cf581b618fa679c7ad0f4e200c12a4cf19302299c3344cdb801208dc66d4cef8c5e18b400e47038e0601d2676c44319a933ae1bb8379003933a6417883505fa16d403a4ce78646088a4ccc999131b018c4b4c969131933964b1800899c71df42c8883299c31df43bf801c99bf036c0718cdd8012336e031896315ba262a66ccacf19af2bbc5034cd590b6216403a4cd38b1e1cec36b4cd186e210cc2014ccf90723336211891a999714a433d4cc98a3e331e2c584ce998b09ac1368cc3801202144b38adf133133064cc8084997f246465ec97915cd32ee46b88f915822bbc5674cb9898612fc4164cb784e61f8265ac8e30c46189407d801d04860e8a659c2510f55) (ReplayFast.packedGroup 6 0xce445a492581560294284851312493d463b18ee89e9f0e6c3d54f4d881624827a5c84b17653d2641c8f4894bf2b5452f4f4989c218f465fccbf14bd2a5654a878c95272b545494f4790561b7a523cad5148d33ae3448cea9e8b36641dc4a11946628427a1c1090d093a1600c80c51d093d0641584089e7f2ebc3bb8bb29e7b021c0328f3b8196061279cc8f1003214bc09186849e633cc44724f378ec620e47284f3590de20ba799c3c909553cc64778bc29e5f11742494ceb91e233aa796c6690f763cae5508a6c9ab3356454d4f2986f62392793c6e11d9d3c965dd8f2392922f0a790c2730fb93c7e5db8f1d929a2f0a78bc6e11e223c5c5df4f1b8fd21f7278cc25f07713c5e5e1894912a2209c5dd8b9717263c566c58db89e2725f43344f1192862f0a55ecabf15793c3e2688efe9e1b15141464f0b91de19ea784c37511c93c1e3fe8df89e0b187c33d4d7f8ede09443f687aa94c7298c6bf83889e07134431e4f0189c23bfe6c6863c9dfb144c6f94efb802e006c3184ef98fda1e9a77bc3af0f813bd63df8ef391a60eca778c3b51a220eca4cdc99b01093bb6289866c9adf35bc47b4ee78fce1e9a695c45d095533be5d78ce191162eca4bbcd990769209e4138473172e24d449886e1011601a40328bbf19c21c544a4894d17762edc7678bab11f62b444bb8ae3123239245d98837171e1dc441683710b26188c4724ceb8c3e332a670cbbf104e24d44988949129a2eec5db8ceb1b16238446f87450dc22d1457e8bb319c21dc40c18bab0dbe20e441589230816101a675cb4515fa33ac3648cef1a562eca675c745168a2bf44728ceb07f63bb2690c01903063a12492c56d1735209e4a4894d1766209c77388dd08062eec46c892d08023484366882d11f224945df883715a71b845694d218dc2022c044808700d2019c0328187002e00641688593105a20dc4928ec5177d209e77387450112021c0338065127e3bc420084031a42061c74c8017104e2392690c6cb030634844724ef197761b841b88b8f128625445df8b971ddf362c7244eed8dbe16445d94ee79252102c4a48ee69dd710241668bb29dcf3b9c5df4ee990721e32690c08b01122d1457e8d2119c22272773cee317753b96477867e9dc71b846d64827904e0b42770c91910722eaa76fc6131d2d3b7630488e49db737fc1c34ed9906e1ea276bc6e112393b5620c891c9da723dc41b8ad29da3099c1db4ecf91f220e45694d8b9b162b8a766c7631ce13b2e5768a05070d2ade5778ab69d9322844164ec781f60572762cad311f13b0e3bf8d2a9d830d7c1c34e8f8a123a3a75fc0f507493af61e980fb07b11e063c088e49d7708d469b4eb98e5a2f0a75bc8370f193ad629487f50d2a15ca759c69512253ac6070838a9d5f099c3de498193022b041af88d69b4b36945614a0b95aa282a54fcad5153d392e72588fc9d5b1ddc4164cf18a1233c2507ca6f1512283a755c77117651e0600b80190f013aa65348ae5158534865a28afd0ef23482533c60b14cd3a9e205891c9d4b099c751c33905153a86305897d0cd53a7e7128ace94cf299c5674e9d8c163a5a74dcd8d1d113a660438065019a061a74bc1110cd53a561af838892fb25f45374a6782222604533866a9d1b3a341c44e93867222ba748c60b0c793a3e43787ba9d1b38944fd4e8b8c5e0612744c60b0c7d3a1e6b3878e9d0b165436f4d6391de358a518c78111c925fe4bf8a309d070444740c367076932f665e8a929cff144c3df4e7d90de1ef273dc4df0f1939e630a89649cef044473ac45f076939ce41b892a9ce3099c3df4e6f99b20ed2736cb4115f2026c06a80df19b939ae0f380dd0269259e56f8966933326640424e698a1219b2733c1110cd9399617282df0929398e08883b69cc30d7c1da4e5f81ba0e226ddc0e11b753976206848e9cb70abc437825f0f7939661b0840d070d395e3fc87da9317262c0314ad3997e2b4a72ac60b1ca7038431f4e5189c21e32672c45d080125964b28ce49c9f144c3344e4d91ee0384725ce4b15b12bae5758e4b9b0a18fa724c4231239391e07083889b6f189c6db4a4d95ba293222bc4bf0b62141222ac45700de1152722c6210db1390e0638122889711342254e418b7216dc3d34e3f84ee1f8271ec88504ee1f72548c531152138ee2dd84fe9c7323c400d852f0fb61f8444282789c6f16ec2824e358ede1eaa382c04502751c0e38287029c670f240fe815a9c6311241d04e2f8a4e1f6a713c8df0cb9368e0fe81569b4313bc3d54d6b804a008c7044d5392f62c5a69fc34b056932d613882b0960725e447b4a49957e29223a3ce070e8e38645834a9191061f6a52ec8370f4d1d1e70389a115fe1d1c47f8ad112ee29747138d3f0e8f381c5818b170e8e25ee6c68dc28e8f2a4470388ff15a225dc52e897b0e8d2c4e3a7815a96072a444d08aff02122be4578801f01f625ec0ac8157160615a40298cb50eae196a581c7570cc125ee70388f915ae25ec52489a115fe009c01083bf07862c3c5818d531b4636845978b2704be22ec3f387f116462c4c6b5854b0ec238b628487e49c5713ec3304a919522381c4d08aff1a7e23ec568897714ba389e6e1869f162d351612f83b29a7f268457f869316352a4669f8e0713422bfc0848af915e2007c47d8ad112ee297457187471b86)) (q (ReplayFast.packedGroup 6 0x72546cb4700392a2e5b7801c95132dac00e4a859696007253acb53003929ce5b3801c94df2d1400e4a5996860072047c08f00390236046801c8083010400e403f807e007201dc03b003900c6018801c944f2bc400e40918122007201ec03d0039018e51380628013289c00449dd944e2772042ca85010925c6542897093132a144c44991956226424b9cab112e525b6558896c8edb2b343b6496b959a25aa4e8cacd13a126b656689ac930f2b344c349cf95be273a4d5cadf1355288656e8a2093d72b744f549d595ba27524d8cadd136126fe56a89be946f2b9456140bb95ca02ea51acae514e928565728a14934f2bbc4d34a3395de29ca109ca330425072e51981ca833b28cc0ce499d9466267250dca33143526d651989b4933f2a244cf4995951226524e5ca8914dd12ee55f84ba91af2b2c46b49c19592235a4dfcac511ad269e56088d6934b2b1c46b476d95161db24d1ca8d0ed9187652c861c897728d425d499f946e12ea109c9cb0425072e4e081ca833b26fc0ce40bb934602ea4cec9a7017526564d280ba810b267c0424991933a0212031c99500c5263e4c7806292e72644031400992e600224b8c971001125b64b6800892d725ac0044d35805e34d2710c7631c4138e600a8e389a2300d46884cc5806e3312066c0cb01993a163178e849e73005479c4d218c5e34824b1c02512c535b63b18d6ca00f1dc480344818fd612027e2c3cf1f8938f63bd8e3c9c7f1dec71f4d2d808234b208cc03502310cfe050833e9a4f1ddc693433d81420cf20f5c09f03d507a604f81e881cf008c07340e9804603a219dc0a1067508f6012823c8473009411c423f804a08fa11dc025047509be01b826e8a3700e428d451d80721472273c02709cd139601384e489d3009c27445f3814617ca694c77b1a5101260108048808f008402345f5814617d2025c0210095039601180e49f9f0bb47e7503187823782815c0a920553e961de8fa49c1701047054e3b805e38ea71bc02f1c6d390e01e8e429a8723c46a1453b808214ea299c0410a6514de02085368a73010429c4535808214d2281c02f0a05014e01d80528c0f02ac30340ff805603fa081c02b020504060158100820b00ac082435581520d521a9c0a906a50d66054835886b702a41ad41ff814e07fa027c03b009d014601d80509a4701046914123807a048a093c03d024d049601e812484fb00fc13e4279807e09e2094c03d025113fe01784fe820f00ac083435781520d5a12ec02d04b909ee01f827a84ff00fc13f4505805e1412280c02f0a01141e017850684b700b412d4257805a095a12cc02d04b1095601682549fa300ac7e84f618b623d8222bc02f08ad40be401891292c71d8c3b4876b001208ec4b18add139940b6469836904721e3a815c2eb06ad40a6039845aa04f01340ad50258b1e1b5a811c58f106540862fb856ca03f14c43f2501d84be366a80dc58f0eee2234416501981d606ca80bc04d0ae540562c785eaa0271c5c3af5011809a0572807c25f0a121f82548c8f1152137ae4788deaa01b208c36e49ff95aa27fa805c8f111c9402615e8328a00f215441685b10f4d40160eb8402a007184c62c5001909e214403a4fff858a10027fec19912393fee29885ea932f265c0424ff98b0620b27fbc2f105a13fd62898f949fe716ec3d64ff185ce0e1a7f7c42b12393fb618983110765037606e842b07113fae0cc83889fd33a5c46a83b69327018c54289929fcf184c3344fe588163f8e6c5891a9fc322bc7efcb0315753f7641b87ac9fb713442a34fd984be04241db4f439e860eda7ebc76318b9259e4b3800892d30cec031896913e93846708840094772b3451d4fd5860e0c141d94fd381a20e2251ccadf14713f4605f81a102093f3e10b825a9f9b01340a94fcb8b9622d27e4c21f043a10027e3c2d108013f1602686ad02b53f0e0888bcc9f83044409c4ae395ca2b8c48d4fbf85da10027dec35f076d3eee445893e9f7321bc49f4fb784d61dac3de4fb58c021d7a7d9cde30cfe18ac0c34a2590e221cc0428a2508d93ec64a88c689f5f0b342004fad91b619f27d5c37108013ea611283869d6723ac7594fa791d6244a7d2c2511bc13e8e290867a9f431cdc49f4f9f8c4e23927cacf950f753e76205891a9f3720e448d4ab790723e4a54dcab715353e662c684ce9f2f184c62d4f9591a219b27c9c8af123636a455c4f9189f21e9a7c7c4090802068c6744e01906e22d2433c853105d219642f8e008f0321940398866819b03343c04f8d8f1e1e4c3b284e489031dbc29387e088ff1204049847e9f17144c47b8e9f0cdd3e26389871100e91c36386870f00e93e1e2e386689f0b01c403984529adb23e46b687be9f070e8c1cf81ad02013e066128f7f882630ea697cd2f005e1eaa7bec3671ef7117c1d94f7986ba23927bbcae50c1a2b0e56188d69eeb13846244f73848a1ea26bec63d1afa152a6f4c03f1bd13dc601f832304f13dbe015802f0cb93db630f868b0cb53d8e11a8f631d753dae0ec86849ed3239c4778c749ecf1b6436d84cb0b293d963b18c949b4b144c46b8da50f75265e56e89969ec735d41c34f61897e1652710c7bb1c421e32754c8d71d5219a27afc02b005e197a555cadd15553d762848e669eb70d841c34f599e5619a27abc83d0f1d3d5641b89189ea7) (ReplayFast.packedGroup 6 0x246a8c9c30906220a2a8c8c2e71235463e133906aa31b1dac13087bca31712fc8c4c5b10a01461e51c898d04663e328c2c6d92286197a894c7eb2251389e350880109f6389c3d54a439486151a7f9c7711fe61dc43d687a911761ff465c84fea307183431e51698a1645a28c0c4fb22f945fe068865ea2fb187c3448656a2f71dbc40b51798ec632728bbc68d0cb50c1e183828aa2eb188437f865aa28b45140f44b2984220ae2356c6ad165145ce6d48a08a2e31ea43d6880109fd37de6fb8ed4a2df37dc1c4516d8c1219728b5c4fb0cb945a630a8668866b0cd442088aea2cf12e42bd5165954e211a521ce2514853e9e34c8fa6968b23a45a251638c1619a25a2c6ad1689458634a8cca968f23a45a344159cbe10544c6515f881a42428aed0430db9456e350910ea2b3177c2ca5147a28e1b5a8abc84b0f4d45565868832a2a706e41da515191f632b28a7c77f11c9453615b83e2a29715ec3604e2d84be38b28a4c0450a95451e0eb86dca28b26444e45143834202fc07f514184ce23e466c906aa2770d8489d513f8fd637aa89ec853125544ee20b8feaa2732e64284854ca26f214c3d64e5f86c2105c72f5135856e20ba899c41b12360b741f15131908a2bd2897c0f30365366e1338d9aa25b13742a7512b971e004400a8013156144a63b78df8a24f187c32e5125837e02d40b75123808a04e253dc30d05711bc6378897314f544860cc911f9a260e2288ec0131509446e0098ac4a23323ec5bc5117840a0b6c15c5115815e185c33549a1804600844d08136a22713ec3d751118a9e2e62887c4fb0cad44367ad84152217089c66e51098c2e02d4335510789ea195a30ec003000e187267ac61119e9441655089a4a207174c33450f9932e43e4660510191d21f9287fc7f11bd543f60848e80a1f702bc1da50f99316135c4b350f78ece1d944b350f58c1e18444b350f38ee21ea2878c21d059d43be07180db1316263c4b2898704c2012414450ed8c1631e2875c6970a521a02874c09d01420a32873c15f0db14396270863d11a234e2871c30906220a1a870c4b5146d437e30880db1c95135e30784d70c79437631e876109a21eb286dc4e10f2543663bf82c3105d435e305866aa1ab0d8420b90d381c60e22868c015002200fa867c0450515427e3d587a7042a427a863c76f1096431a866c77110ae1eb2865c0450a9d43263b790c78fce1ea2862c2351a263d6a861cddf218308d43c950bf8bc23d8285ec76921771dac66150b98dc641c285bc8790fb542d64298ca4882b0d8420a46398716234431c8790a167085c3d650b18c1e18444b250af8c3625aa856cbad16da2662855c619146d42a613282611985429e3468656a14b089472c50a3844a1ea2850c7ab0f4e427e17d8254882b105484ec231070d426e30d861902d2330a84cc339116533c647d8cf1159d425e320838b212b13441128e34a12709e400d82151a5d424619c848ca11f179c299508d8ede1fa447487daa11723ec641508981f21982843c62309ea133a842c76f0f4d420e6898b42a10325b44d7507f86ce26fa83ec16b19b941ee22f8c42a0f30d7c51b4ba7974e0054008801314e52c1619c8b04a0ef1d8c63e888b18fd41d61b38a36a0e7222c606507189c618f2837c763146d41b6309866a968710345a1506b86ce0eca834c2bf1061419e39f87410029419622f84130919418e1668f8ea0c3309461d845f07c9417e07e844707414176088866ea0b70114146505990ca01d482bc4fd0f59415619083250445414e13b87e4a0a30b34800882ea09f4004416504d812e1784825c83516420b3a824c7f10fb5411e020803d0d0141160ed8126a087075c0c2502ba056327a766cc9317f63b3464e50418efe40fe1b988e4a07b22ec45f882ca077188c3be88e4a07313dc2b6503789da15b281ac7790fb540ce1b988e504360e7a816c3a1074e0dcc12b4053814a014a815c83919153f3e0888bd09e73006c1108593106938e632e81af0cad34a61ba862511c92e0e07d815696ff12fc2788b5e96a7005c1ba8b5296f71f743f2855d10312dde20c883916ae2dce6fb891a96df01c40c24b6b808200fc3f24b678ec6099c5b1ca370f7e199633283b696bf20b4590886c96b71eb4586c21716192d5e11a8d3c96a703d45a7c3a307420be412b4b4b931606e44cb4b478d422d163fa891296870d8411a83869673117c2464b318b22133a596c6a1165320044894b21905a0bc441a4b0d85da0952582c36708be099c1d98afd940e123257ac2331a6d2bc61af902c95df1de471c4ae58c523ce200ecb3100392b3658e8acc95972c645654ac996222b22563cb39158d2b1659a8ac495872cf45614ac1965a2b0255fcb15157d2ac65848ab0951b2c045464a8b96522a2a544cb2515112a165828a8494eb2c3453a4a73964229ca56fc8e91a51026657e809894df2bf45374a5995f6296201dc029007500c65798030944f007c5134add805a3f3a56ac3152055014e0148052809f00a4027405180520142024c09d0091011e04e804680970274025404980660122023c033008d012e019804a81332bd404c4015802a0262009c013013100460088098803b2ddc00e4acd96c60072565cb5f00392b265ab801c958f2dfc00e4ac596f60072561cb8300392b065b9801c957f2d6c00e4ab1969e))) (q (q (ReplayFast.packedGroup 6 0x22441684b35a53a2c440178b1911f62b6c4bf8acf1c4a335c56b8aa115a237946d4860b163a2c041af837d15f62bcc036806b005600a4007800d003e002c563845b08460e241c380e301b63dbc0aa81e1091e1254732846508ce2cf459a88ed1516258c6a68cc1132e26344f986ed067a20fc4914f6f8cc60d7c94e8b112512003c006800b021204a40e983b503b2117c2018a74966b2c74580929d16224a24036806b001e003400581e103e6123c22e845f14ea2cf42018401030e1c9c49f83210eae0b448128098805f2c74580800f001a002c319869f23562b1c7b78b1d1602198c93591e50dc24a74588842306be00bc007800d001600b446f8eef166a37fc1c383cf150a08d4592890d0f553d7e3fb8912963b4b7c370800b001e003494e8b1106be499c56292a9158e4b8456592e3163a04442118afb15e6007c47d8ad1159e379466b8e2523e60e1c1da91f7076e080c7af860923ca19b474b869b23f62c548fa89669ebf1b847af52e3805e00ac343861f0cb14b8621191d6a5bf4a745888b3d0016003c0069267158a250c7778ac694c703845318e54a5bb20e449152db84f21f7296cc2790fc94b5e118898c9daf102c76b52d58bbe1f92969c843218216a448c52d1816205b2967c42923294b3608683b4a59723ec74f866ca593188432f4a1f92e6287a8d5c00b001e0034565869f23554b1e3768918a58b04440708cfaa3d31aac8f452c394220eda960c61319754ad630692b4a57f20dc49152bd99ae0eda216c973143e10b295dc6850d1214d295cc73d0dad4ade3dd87c10ed2344295ac0e11b014ace4d38ace9b7f099c6df88f8a56310cc20052af86360d52956c60d0c7d4aae7ea88b28327124c0c9848ca553250c59e52a78b46169474852a5a546123c0ca81911d114a8e0cd81971d114a5e46e88e3252d4a8634b867ea53f18347265289967a250c944529386623fb445752898016003c0068ac7254229d41b88ab125122b446d49293199a4a7a950d2a115ce25e494452a1a526003c006800b1236104c94fcac9253b254459e529b88323f8a94cc0db07114a5e349867ea527003c006800b252600744709257805e00b492b5295846e107c1c35293929a2cf2948c2cb105d1e166d4878512314a3e31a8a36a51b18ec1c5528b90f243fa3c2cd7b146e1e1431e5289801e00340059267250f23dc5625285846a3a1a941c1dd03ae1012940c351056949fe3b2876712c949f615882b5062e0d5a8ddc23509c234e41c588d1237549ee5318644a4f30ce41435277867249d61338286a4e7234432052718eca1d9c66e526f92161d7a5b9cb73071149b6573891aa4cb20e4932526b801600ac014815d24d305640f98128a4cf252459e4b3986722ce2746c60b01c23a3474b5265846a0ce490b8a2d0919498e22e8d009e5b1d8c79652618fba1f943fa8532a4bf20e400e525d957236a4491525b89c6496626d8cdca4af20dc41c87ad164949564d38ae0a4a7178436e525183aa11f2927c845084a248a8d3c687234d493642b885500e9492e1338769076e04544b5524981f60e82923c07100de21aa922c40b07493cae3368f2b0f7d122e13381110a2601147338a6d14e227944da8a11051604e424583b8a487131c2ec853aa483145c28c8cc2a47f113c2288074a46b0be491a523d8c1603845318640a47718142b95239897a14ea91bc613137d48d60d1845aa46704445ef4cfb876a33ec50452319886117c616522f91ba100c20482ef08b548b620182ef081148ae5738cce9ec70d7c3b18ebb1ec6099c54784231a76335c3de83b707660714512522998862fec913c413160948967ef88aca44707343af52219b92101c18f8ff6a43f09443d451e18ec2237c8f0878ca30f17cc8c38a54a43b109c0f38494a4370ed48fb921988ce265a8d0c91b1232109c21285a52341485e54989ff242b1e3c909c8d3070d4846270860d236b46d43c6520f84a2215c42a839f074606b403a520d8ece0d8c4df4cdb845e336a85bc777216d482e2148845123548263b38363146d481e01c898d23f5481634386569b03106437283891b0218fa901c3bf1bc1480644a893ea3ff074c09151fd8ef21dec56051fb8ba247e60e48cc0a3ef0ed418783b6a3eb1854285866ca3e7034c1b283889b7b196c32e81b11b7947c6402804d0ae147be3d087a30b81412e470904aa3db13dc8be51eb8026005401e51e983fa05728f3c8790fb94796015802f0cc1478e34085e51c1547862688656a3bf13f477351118146027488851dd8c1a1af28edc0bd01fd476688b83e2a3af038488f49ef93de0e228eac2090475474e535866c9db3089476c51d181c204da8e7c8391169473641c88aca2cb264c8b251cb8dc23b528e4cae114661ae28e3ca1b15d94716198848ca38715548e0c4bd0a0146fe31086f50cb546f626285df0a6546ee6c08640a373294c2f951b78e5e1cac86851b59a0626928d9c0a3014222ca6d8c8611b6146c68748235175146be0dc81eaa35b13742a351ab805600bc58c87090cc146a638491a78c3e196a8d2c039006a19b28d1c98300910cfe1468289060a0cfa8d0c5f300c6295a89fc76f227d1c764c88cc115061c74306898d09ba1b8c31e519f8b12181a8cec69b0dea18848874ccb8d1e332a8cdc7bb11a219a28ccc41d1239465e20d91959082) (ReplayFast.packedGroup 6 0x4de29bec623220d4dee26887a68fc723643f1537982b6057405e8128a6ef03ec32d53758f22234c1c552398ae648e42ba537390aa13cc41685e7099d4ce63f69338889b113466a466591aa19928c4ccb923114dc60d78e3b26df0064080536d859a20ca9b2c3a3073e06b49b2536b86e20e7c9b4c43b087a01d29b3c3730eea0e8c1cf87a90f5606b42de936585fa01d29b1c9751569339e3bf881b05f6339c7c7536188f20b2c449893f11b220ba9afc2cb08020c9c417535d8fee35da9adc919123a20fc20e898aa6b32374201840903620bbc03a519b9a7638948cd5357878a0f1c027535585ce0e0c0318a3715521e1c423535389a618ec1c6838905ce081c1b28cdc9fc30ce47f0534f8c3e4d3a9a8c7750f594d3e3458656a69b16fc0d88074a15f1864857534b833e06129a4c72b0bd54d1e32f87a507494d163438f04a6871fcc9a0c2750fb939ee4218e7aa67f1bd48d3533d98823dec615533b86ea1ddc46e837316d60dc482585b5097e13143ed87e504f235fc99cc7f310d94cde01380250f254cd659e836912d54cce3c39212a6632374471893f0d0a0764091532f81ea03f40c352538c42494c722532d970e004c00a801115194cae1af83b2a48715d49218570a653030c0815327835a03fa992cc6f231e3072991c5651c754c861d180c31f0548fe19b89988017002c91f51b7801646da8f5c00b23d536c60058db0a49b002c926520f8016483a6dec00b1b79434600590d0a0b3002c82c505180164142831c00b20c5023e005808ea09f002c827408d8016023201ec00b007902460058090807f002c01f50478016411a020c00b00812dae0058b6a9f13002c7c4486580162192386c00b0e193e3e0058f8ea003002c8004f8380163e0a225c00b08951c0e00587029a3f002c68f4d31801634c2679c00b19e501d6005807499d3002c6744cd580163352676c00b19d94c7e0d881a508094c762de8500a63716c42c9531985ea0d5a98bc1a303094c5616a82fea6270bb4167531186be365a8fcc5c923f14c3e4a18ac2a61b1ddc47687e4a6171ddc984c8f10fc94c1e211892299b7138c26d8cda933f1ddc43c87de8afb353428b857d133d4c1633685d10cd54c0e13290e30f794c06087866b037a04d297fc2330452337297ec60b0c8208d497d84db07160e34469836525461e3c4b582e9131d4bee117836307154be608881349b0703846c14df79bee34f297bc777111e4a4297ac1d3030d360e2708d8323754bce29a8684a5e304cc24952ef821e4bba0e5c16908c6072a977c71b21ad4bb61998233050d0a1609c828509254bae28984e122914ba63a886d8833b079c06f819ca5cf1b9477f51bb846a46ec4698d38a5cb13543b28790a5c7182c33652df8dae4b5e2f4882ca553224439d893ea53b0c641ab5289917624fa943c4d30c8149ce19c84231f2549ae246891b24cf36a451552578dc224628fdc1f50ebd44de1879136a3cb08341018386a26f0c1424651278ee244da84eca0f0cd92cf61b58b258c2228da4fbc9d913ed2c267f283a4805b20e400f402b89a6337200fc4e124e63942007c43f0749003608883b880172cf4005800f001a250c4a68ac7003a003c006800b003e20e492b8ac10ee22c9200fc00f001a002c9338ac511f62b446d4801f16124a24015802d1f3a0e9259ac6e512392c7647788e496231834372863e9603107c84e4a73883e0e1c04cc2df091901b616d8cdc80d71a34893402993a208ea00fc06d00d60df494e92a908b62cf4005800f001a007c56688ef0e5a2c74580802914e64a74588928900da003c006800b08ba117c53a8401013224fa014c693005600a40f9811f02a929ce1af929d1622002c006800f25522b1c58e8b01003e2b3459e8a7302120ed45088adb163325249434a7391de108c349802b0052003c006800b02aa36bc6f181e1163229cc24786e5162b28ac57dcda91c9118c61938482803f499c00f402f859611e4204401f805e2c6458e8b0106be4a74588800f001a002c56286310d522c5459e88fd15a22b3c56d8de519ae25fc8698af3003e11947ea849303d227144e3898716692bce1af8467022e0ed200fd29d005e2c64007800d00162b1458e8b010c621aa447e8acf1c4a2b5c5248b150c160df457d8af3005600a400f89851982143c334866d0b9204242a6804705020f4c885c75b02a508ae118910a803f4a74588835f005e2c64007800d00162b1458e8b010c621aa459e88fd15a237948698acf1c4a2b5c5248b150c162bec579801f166a260c4c389970a1e19a433685c9022a151c26e84d3131e259c20f822b070d434e21090d2966b23f45688d7b001e00340058b35084644b64a18ac6966b23f45688ad71bca29241c4838701b62bec579801f225a259c113822b008e2cd2896cafb003e134c2858e910a8e152c2d292d7008d3dbe47d8dcf091d2cd64c692a7225918c6017800f001a002c5628663166a236c3188b3d06fa4a74588928900da01ac007800d00161c9c7b7845d08be24fc53a894308b6100c200818101313dbe58e8b01253a2c441be806d00d600ac014800f001a002c4a188fb158e116c5678adb0846335c4bf848f1ede07840aa4b3586fa4a7458e8b010cc649ac1e9800f001a002c59a8ac4a3573a7c7274b3585024aa459a4e5d88be397204cc3210132)) (q (ReplayFast.packedGroup 6 0x12bc336402d805a3c92144c4d114b901966fa8b10805b2e1c0328bab17463ae478b8ba30156029c3af868f173623fc5688ddf1af636a45e18f11177e25344a88bb7172e20e40168e51123624643b28767084a1bb473640659e2e2e8c05580a700ca1a3c75c875e80cb2e1c0328b9b010e02240458289174e2f0c5d186271d723c5c7888bbf015223bc4a88b970db23d2c5c788e506e23cf27a5c8fb15a237946d48d7b1682026c57c84231c1a392466684dd0dde4d4a144cf11177e183437280a911f6392c5688ad7159e03846bd8da913ca2e3c31e8b351232134426e84d305d21eb4736822504a22e2c0228289041e08344d34f319b162cd2032c065081620dc7888fe3177d019e3728ec480cb01947a58bb680cb20dc78b8ba31e222efc05580a70112021c045806517361a3c3af872311fe2e9c9cb8ad080cb2e1c41b806700d23c4445188691e2e2e8c5df80a90112021c04588ff15a235ec032912b01c22c445d387230c4e1b6436b85911e62032c79e837714dd01965c3863311fe2b446d488a311ea3c445df80a900ca4e0c9798b9712c223bc9ce88e506e22e4c9cfc41312354e76471862b273304041d2538391fe2b5c4f2822504a22e2c82d833926ab2e5c979c95117854aee212848ca4b317242ea88aca1df164436b4ffd86721252739c43f1ce53b862708d689c1b475c0708e0c9d57132429a4e5b899214ea130c2e3091902a60548f11177d02a678b80a88427060c20340a99dc2029c055875f1d563b847918bbb0112021c033808b17562ecc3bb877f0efa2ebc53788f7015a2b446bd8da91bca084c895825b0152396c5cf90ef04c22e8c92c8b8701c22c445d38ffd17260d8420c8388a4b3237c46c8697023a4bca130cf23177623dc5688da9241637946bd925901c20982877c6ed10862462130cf23177623dc5688d7b1bca36a4905925901c6182c56b89e51682026c57c92bb09c2136c66d826121de2e2a95dc0e31bbe1d8404d8af90f1a1e4441c9354a4b3182c5a0809b15f24bec74486410dde1bb492c4e5b8116022404382132256019c5d9877f04b602a47918bbb11ee2b443be8a6f1dc2237c32f80bf017a39145d392bb1cb62e8a95dc77d0eee237c46c92ba9cb71d8415dc61320f102a65d58f2317762ecc3bb8baf11ee2b5c5508ad11bbe1d8405580a9014a01a4268938b0f1a1e442b28837107208d45db8b8b1cb6233a109cf2317762ecc47b8ad11af61df43bf8a6f11be01a415d82130cbe1a6c9c542138efa1dfc5378bab1e462eec3bb8baf11ee2b446bd82bb042636a4770891511c20224043806700ca022c0348b9f27264e0c12b83a508162cd45d38ffd094611629c1cf23177623dc5688d7b057636a4770891511c20224043806700ca022c1de8261044a0e9420584591ffa2cd45d34ffd91be341a130cf23177623dc56b8aa115a2377c3b080ab015202946e38e871a722edc41b8ffc84272eac7918bbb0eee2ebc47b8ad715422b446bd8ddf0efa1dfc53788e111be1d8405580a9014a084c13082bb074608946e38e870f222edc41b84d10cbe2e7c69c8ffd9736202c2b78e8f119d0aee77088df0112021c04580d1017e03d436c8b9f16222e9a130cee111c2237c044808701162d4c5a78b9f01a202fc588938284272eac7918bbb0eee2ebc47b8ad7154227945688de51bbe2b6c3be877f14de02b43b08089010e019c045912b04b64e644218845273a2e2c5ab82350f224c0c15d8213095e39c2109caf90136263c5a0821304c225aa15dcde51b5210ac7fe838c84272d0404d8af9131e262c4b589eb06c60aec109539d81520294044827f05554e667918bbb0eee2ebc47b8ad715422b446d48ddf0efa1dfc53780ad1dc2237c3b08b410152029404d8089010e2be404589191d0e1e3475d8237045e13442d48b8b0556097c3df84af12ca262c37786eb173e2e9c32f80bf0db13b867708bc2a71323dc5dd51ab9a2a4782770cee1122a2534033806910d21dc44364f3f8c2646ac47b4ee1a7323b844a68bb69dc33c8c5dd88df1e7e195c5cf8ee1270f0224043808b0dca1c9c5d34f3f8e2e3c8c5dd8089010e022c9c38b9b0e5a2e8c47b8acf1c4a1c9c5d386131c9e3cfa770cd8b17661dc47705387a7123c8c5dd8089010e022c41c88f715a236a448c87270d364e1c5d3539b8c1a3bfa9c7c839271d4e6626184d11e462eec46f876100d23aac5d593930a024e6c5db9399101615945c5865b11ee2b446ef8791046a2ecc5c7877f01ea29ba9cdcf23177613443b088391ace1e329ccc0ab015224cc46753979b524e563728918a727130c282539183061b729c7c78d1a064e365748918a717130c280538997661dc45d553819bbe29a27ecc4c32639209e5e18943177e209c47a866326fe3f6424383d3178602ac0538089010e022c47c8ad11b523c5c3af8727174e4e0448e93878dca2e7a9c2c0d11c95209e5e188f50cc64dfc7ec8487104e0f4a9c1c6d9174d4e0605380a5010e03ec0aa865b019204a2413c40b0156029c4a18bbf08262e4c9c088270ebd4e061b880a7014a021c03289370e4e100c0c380ed018a05527ecc66326fe2f0c044808701160f0c1e4912b172e3f642118943177d351622e8d449fb323e45678cd715a237941af80a9014e02949888389044a03441578fd902a94dfe05380a5010e) (q (ReplayFast.packedGroup 6 0x3ec8084cf190723d8a677ca350d712f0e212891a977f1d9c101878e97774d8c43b4bb388160e825d7c37708012e8e5688763173f377c3c64b9b9b3e0eda5c9c35f1a012e1e00c80fe9683151409d4af9930a0122055c7630f7902a62058225073d029e10a8256813720f44c5408b846a0d7c044c4231d963332043c4c50a6901a631588e4805b3c945e180a71e2e02ac0168b9f01362e6c34d875f0e2e0224043808b270e1c9c5d3861319e201a2052c8371a1901a64a680a71e2e02ac0168b9f01362e6c34d875f0e4e24cc78880a9014a022c034856d206e13ec2c98b5f176524be0ca848e81374d547918bbb1e222efc4978b93013629be6eb9064813724bc5c9836726aa117c7918bbb1e222efc209809b15f229bc5d18fe311f60b8c5688acf1b52285466b8db907ca34042d6818f12e627247b781b703d129be0168b9f0cc61a1c9a98bc2925f00b45cf8b41178625249c38bbb11ee2b5c5678aa11c4a24bc34f8b8714de33bc4768baf1d3304447fa4a6f805a2e7c5e18a6f126a4dfc5d94a6f805a2e7c31086250c4629bc74c88e31dd533be0168b9f125e1a7c5c38749178625245dd938711ee2b3c7128cd715ae2a845a080a911ca0d74931893f02223fd4677492f9786253478b802d173e02a405580a70ebe24cc497872717664dfc8814f1d86e223925dbc4231d292d065d98f1d005a2e7c437937f26aa2edc5e18949177623dc5a08ad11bca48fa9c3c02d173e2e8c3439352968302a45a088e511de2e8a9bfc08b00d2188431286230b263b0c5374b4192922eec47b8acf1c4a335c56b8aa11e2e00b45cf80a9168202ac053809b15f2239467c892f175e1d7c43885130d3e2e1c088905d1cce47d446888d50c2e1efc77881c9198948fe7888bbf1e2e00b45cf80a90112021c04588e306ba0dc41bb8379225629bc2118b7f22fe0e22881c8e51e2e00b45cf8f110152022c0348f3906f2195c5378b7f89ea2dfa78cc8a1105d33860e2866a9757109c5cbc6ef1239249637684dd0c79209e2688642805b2f0c016812b1e222efc054894d12a225245db8b9717764e5c30588270dde1b94376938711ee2b3c56d8cd71c4a25fc4928baf11da2eac86b866d260a142467081c91e32440a670c8ed247e1c7c6708a7f127e11749bf4bab924a2ebc4768f11177e00b49cb8949177625345db8827270e23dc56d897f159e38945688da90dda1bbc3058951172e04ac04d8af9175621bc711893f08ba045c91f919512e627249c4c1e9092546562129194a6ff3c445df809b15f2270c4c581e9084a124291fcb4101362be475cc331247d2eae4928baf1e222efc016939712922eec4a68bb7014e209c37080ab270e1d7c3548b9b11ee2b6c4bf8acf1c4a2b5c5248abd0dca1bb4377860b12a22e5c095809b15f22e2c4c5898f12e629fc4c389c9175619a428781171d71440e67087e49d7323b47888bbf1682026c0f4899706623384457893f122e11742484bab838e199c38f85ef0a9a42640234b8b90820cdc45749259e222efc016939712922eec4a68bb7014e209c37080ab270e1d7c3548b9b11ee2b3c7128ad7154229245688d7b0dca182c4a88b9716822be42898e4f0cda071c49287bb17161dac3b486410a8e02bc2e480091d712e2e28988f715ae2a845678e250c1619b437686ef1682026c57c84d3022a3edc4b28e6d131524965a0809b1c4621cc78f4827805a4e5c3058949177625445cb938909a22e2c4138925175d209e3058663014e0294044808711f6209c9bf8acf1c963894068815517660424094888b0cda005c284930d053a09e25c5c02d272e4e24268860b12922eec4a88b97129a2edc0958f11177e026c57c87490d522e6c26e84e111ee2ecc5d58ad1159e2b6c6bd8da919ae38944bf8e8922062ebc476888b127e1174952939d17160ce42468493084610944c78973135a272407281e9037a44529cec0a90112021c04587ed1afe1f74895825f26554e5e5d1869326a54e264a48bbb27073634748510392922eec01684d122064d4c492c92511ed4d4e05580a717463c5c979c72d0ebd24965678e2515a235ec05380a5124a3a2433680d102120552881c949177625345db8951172e00b47888bbf01362be434986a911ee2e8c5cd8ad115ae2b3c28984dd09a635ec5508e250cd219b431f81c7015e440c6a68cc50f7d440e47b8ad11af62d0404d8af90ed6247473689652546262a7a5c6b9123215dc41b882c9e7b1e142734a5d89060874204402d805a3c92142c62d11c900b67888bbf14ba1bb437286ef005a182c5c38b4101362be447d8ad1159e2b6456d8cd71c4a37644bf81111d2e19b49828f3d26aa1094031898b131e2a1c90d88d3266a145c142807f0e3d0a1604d8b4115f2262c90d83691326276c4c6920719820ee40f2828504dd3cf647d8acf1c4a04449828e971e222efc7f1935511f62b6c4bf809b15f23cf41718063150e1c7c0f284671edd3cf65a0809b091a11942338f1f92ea3ae6543871e9cdb10944208fe29c4717548814d078c5e341a6fac24b0749297678f8a5d178625249c44b8f808a388a52ec02d0c162e1c7888bbf0152026c57c8ad115ae2b3c6bd8da913ca389431f863d1caa247448c80df09a216ac5c782e9106e20e40318bab147a1eb4112825117162f0c4a88b970672416c14684e7025e) (ReplayFast.packedGroup 6 0x36c482b54818c3e31e2a3ec61f28fa31e2676c8df1d8620bc67682fd0b6a21b2a3ec61f28fa250c63b547da8fa23ec5688da91bbe23d430f86250c462b3431088e3129a31cc41c891b1232102c3708407080207540c381a108e630cc6678c05074a0e84112824307b21e4c34f84d10cc151f630f86250c4651f4566547f873e3af41d2532fa65e0e92a3ec2cd18e151ee46d88df112a24fc2f287e4a403236c398920084c30ba4130409985ca0262a3cc2c1080151de1fe9424a8eb21f443f8010a8e751cc3be877f150951ce4168833064221f488e444d91be2364665402d805a1132673c02d19cd4d36016934ca6af00b49ab5359805a4d629b2c02d26c94dae016936aa6cf00b49b3400b805a002a8dbc02d236d47ae01691ea9b6300b46d8524d805a4932907c02d241d36f60168dbca0b300b482c5051805a4142831c02d20c5413e016904e802700b40094011805a004200ac02d0029419e01690669f1300b47c44865805a2192386c02d0e193e3e0168f8ea00300b4800444b805a112a381c02d0e0534d60168d349a5b00b46964d1f805a347a698c02d1a61013e016804e80a300b40284d23805a348a03ac02d00e933a60168ce899ab00b466a4ced805a33b2a38c2e9085951be3058cba8c23183c3088cc4a8db08dc69b82e9070d51ae3f888830a4e1f7aa34c02d1d1a004400a801300821f7aa33c02d0e021bf403a546591c6188c31294638746090c01e41ab81f606a40d5924911c6196aa30c3611975517e17c825aa8bb068c0c3545b85f60e9288dc02d002a446aa2cc5bd0b7e197aa2bc02d04a2487c3d585bd26c9515633c9044a8a734ec66b8e7111a60edaa28c8d911b6508a9b4c02d26d1513e17c81b108b1513617e82fb074d512e933939ea05b03dc1df902c935726ac4e2544991f6511e22f8d5aa88b00b466a882ea88719ec3428697024544760168015223951062f1943f8c4e1b7c6b186d7287b06949ec5005953219fc30f862b02012a6605e8122940b11e42008321127d27a60ee9004885f099c3b182350f222a3c54c8d3b19ae27a450280ab0f7e0ecc1db9303050e0e1c1c585d3038a0b842448197132e10baa1dc8dd11c21f8481a9439864a09e2521ca430cd950de32d865f0d361402a1ac02d0e0e1c2c03a54338dfa1b72a18c02d00220054987542f906620b419082cea85b00b40098011002a29d2a13c82d284e20c2a15c8d9127220b2a14c45f1de1509e3bf9425863e0b3aa11c02d09f6443c3d387ab1c7216fc17d80749ebf23a47af54218bbe13142c9541f80361634168499d805a162403a86fb02ea1b620b1c8e90fee1f7206cc98d12ce03640b1899c9a8f1fe46a3541d86f20ddc558541b912e24fa9ecc1d327b15066461875ea82f1f9c3ee541589c2151aa09c7eb0fb950460bd8406a81f0b14417540d834e1d7aa05c5250cf5420684080e4a81327544e6540784ce09ac11c5405884a0cdc246540395b625fc5688da9084e24bc49144df8be2137c2a354019316263c4cb89d115e24a4a6adcadb12fe2b3c66b8ad1142a36a420983671b724e7c8cb906b07ca0f8c2d6818f131644dc1058d5aa7ff4cd41d983b5146e02bc1078964a5a31afc35c81c325a14ace305836725654ff6090808ca7f72b9c52f8e90a7f3076406753f7823602329a5c1d3018a4d2a9fac2eb06a502de05b816ca7e709cc15853f18d2219ea710c4e11c414fbe17c8400a7db00b42c8858902f6060c03a8ce7011d4fae13b8222a7d313849f3c5131c414f961b38bfca7c716cc2ca53e1a4aa24629efc1d908f94f7636f86d7034a06129edcc27107230829ecc0c503094f5e6078c0318163cdc60053d5805a00448f553d38ec61e329e8c1ad08b54f3e23b847b1882103461553cd805a004c00a8011158d4f2e29d93c98ae215cc2db8504a6e720dc416902aa6870c6415950d1864a3a3601690d09b0318346c0457f8efa15fa44dc35f1d191f8e01681a100e91f7e3f187de9133226404b889aa30f028c8c3533591a64cd297fc02525fd336e0128cdaa48300e49204d8186c236027f9c84b1fe542a601b90a88aff15fc9b952b586c24ad25bfc4c316fd3ce64708f38a15b2c9c85651df90ba477a826c5e920994c364429342a3f3028c8fc50eb91e243aa829c77b20a546a63bf936ca1e3222c9864b298d0e46a216ec2dd1651421e3b990869fb30c7487840878bbe021a3cdc79b1fb14c4e10b9312a3ff03148ff51fd8eee47f29e3c02d0026004400a8a8aa78b00b40098011002a2b22717ce2f278700b4008801500262daa6f4c02d1bd1434600990d094cb09543d649b5826a26d45324dff9bfe3b029e0c4fb0cbd4efe00b824b1f054ef62118ec0a777130430f84fea7730ddc47253b791de4ed630f88e4a76735ec74853b181a60e2a9d7c22526214eb62658592a757005c07f53a988164c429d3c01903094e9620c8b72a747104c59c53a181f64e761e183a2a72f106448d538784a24dfe1de839ea6c723b4472535585ca0b841435353843e09e2961c279043e2392931c21504f148fe9618aa2a2071fa44748912a06f36a46664f638c163d22792c413273e499c59c4d75846a43046ba8f5a943f085c12b4431943e10c2791c0d1074d3c5e166882e9e2304541db4eeb81f60e926b1c6271ac53b2e0848d9f88be3a02686c3c30d46))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c40694b2aadb006c39d91ab1bae141422b85030b6e55d42b287f52ad946ae8d58581291546ae36d83f11255375e1bb91ab0eea1e8c6eb92530c4213ec27e83fd07e205ec9b18817044601d414c82fe9baf46ac3d187750e7611cc1bb809708ba24d449888e50c4e55ec2b285550ac21fac40284f90ebe17ac13e81e10b1e088c1f782c100ea069c0fc83a51bae55f46568c9b17f255fe1af8d9aaafb328447c8ad915b637644bf9501186230cc5e480e125f1375e5ff8c11181e2f8419c8dd7092555ee3d1877506ee006c27f85b10b6e1b6c2f583fd0a6e55e63e88222aaef1e3464551ab8e76006c49a91ab2aeb1b5c31085050a0616dc2aa85eaa35724c41bb801b0b02163c22b85010c421a6c4728ca1194640ac64591ab11f555ce2c083770036005cab886d907fa0fc40bd892b12c22404400880d11ca086ca5955718c421414400948b12c155be39481d10ebd55b619394f30ebe074449a80131132163c8d4455f8abe55ae2db84feaad351f4887556791e21a02a15c17b035a101a9ffc1af03621b84008801511ba4ffc53a88fb06ce2b445678da919ae36e476a8ac915620e841df83bd265a2a14aa788ed11de4f1c56682671cc54ffe00a8011036223ec5688da91af60694370806f031601c40188a59144e23749ac840708ba0b44aa788ef08e62b349e2942b0e022b2c74888fb15a235ec744860b159e389466b8da9123a246472484250b56263c4c589ad27fe00142578e6701c950ae2c98f552855559666283b2a09f01d42c4904ea8234da4a08556383b2074c20455618646120aaafc1d3018a04a2aaecc9b0dca31f2aadc5130c16151c52589c0aab3057481780529ab3356405550ef8c5a43baaabc46908d63302aaac251077a0e9aaa9c37306ee305420c8c2caaa31cbc395954f802653daaa6c8391d0d003e1b8800eaa9718849298f610db95526a5d83a4aa8f1bfc657862108162c0c516954309fa112c6218e5d11f22b445678de519ae0e2473a80d1025a46fcaa2c69f17bd550e32f80d1223d5506748863d0c1a31aaa9fc075295e3eb2a9ec24327e554ee6c58cceaa7316eca5755378ffe515aa88c69b2a2154d61b789a6aa6723941b98375008154c647083a2a9fb1dbc13994fcaa5f1dbc3ed87e50fda09e2a96c777111637aaa95c76f0fda54a61228d2eaa4f0dd41b99504aa4b1a34a8d80fb0cb616ec7c4800b2a4709341d355219e1619fc298811f27a9547ea3e951d8d1a4ddaa8dc0fb00d554663f287df0ede2062a8bc76f0fda1f7283ec16520f954566bd863ca91f1dbca47551380c62aa442455118ede1faca11550fa38e0f92a86c6892845502e344940aaa17197471c80feaa131d243a28656aa0f0d1c1555067802a14ac83355058a5e0102a81c01515815406211848ea9f353cca7c54ffa1a21f82a7ec7ed0fc153ee29787e4a9f307742f4832729ef0044a7ac015158553ce2f481dd064e004aa78c41d12d153be06a92fea9db18ac3148ac2a9d7223c44693d4a9d3220c44293d4a9cf27444c754e58b2250baa71c3391f255386297853100220102a6fc1a903fd537600a801100262b32a6dd46927861f1446f8684a9b336e41f290e78dc2439aa6bd47d0cb5535615982b105e60d5aa69c891127d534603a84fd0cad533e03881a70c0e1d7aa66c77b0ef200f26edc04511fe376c09b54cb808a353a5d9cbb3123953261798354a98f1a7ca62d4350cb5530e12583a2a983225444b93d4a97f094c9b287aca0cf419c3148684a217014c8858158933b1ca44ce54bd8692233aa04c20306160b6ca044da38792368aa5dc37506e62b0aa5cc31706a946b695391aca96f182c9654fad81ee0e82341cfad0d0552d637286bea967025c04a8075030e163ca5883590f020bfaa58c8c9117e0bfaa57c447088a01d2a56cf6d269e06b42de8074a95352a436c54ab8c423914a54c6d702f6162403a540984de502411d54a7941626fc3b48ef0a94b237c41a8b211fb1528e316862f1515379e2468de7070d5286475868b1e09527e2208ffea93b09143d5549b84860e7a847c7dd211e1f82a41c24b0f5951f630f8c7912a2187ca418c7728fa30745d08b1b18662534a248c72a9330b24009549786ce0f8aa4acd131cb10b4e10e82d3012e4154a42c7e50fba1fac29954838c3e250c63c5057a906113c2289056a907238c1d294810c9a36c4495547d8c3e51f463c548191c603f41d2547d929a187ca3e8c6d11f62b6c4bf8acf19ae2b5c4f28ad11bca36a43128623159a188447188df18e65204a418c77290a525441b891b0816525ca4c885518e1526603a8869059a088c200840704be11740d083a526563012a4bc06f05821004203847b030d525647186210c4a187c3118acd11f62b446d48de515ae279456d897f28fa31b46399481290631dca4288df0f5a13f463882cd105e46a44488592a92710dc21a8074a90b31ac5d08b1b044a085c122824b17d63014a428c3308e64ea42005485a59e333419c84231c9220fc146848d092a0e343758973037604cc4e481e8a907187ca3e8c6d11f62b446f286250c462b34a4282250492092c7c48c05290624aca48c40b1d815216a42948ca91f1fac717548d91be1eb427e864b291724aca44c443290f110403a54858c3e520e4298c7090cf237c4334dd5900a375282bc8df00ea) (ReplayFast.packedGroup 6 0x391449b9427101a09644ae895315fd27be6168c1511f20d844f7542786320c8c23f895f09362044ace82aa96df115cae095a316de57b436b904d0bd24e4c039942696df115c5b780150dba141446f961980e650baad1c32720d2509aa81c4992b46540c65256179a0e57fc36b5615802217849c8560795824e463179390aa071c9c23c96071a0e57fca815613a95e3afe1ba8ebeac231a1433d869923fd568ead18ca4ac1f30b41b395ccac1b227c9e156038b6212fc27f55e5a7aa382c34255a3ac06568c24c84750f2e583449895e4a64b4c945f555eba95e0e92af2d6072bca1cecaf55603ac0611fa57fc0f501e6115417f80749343268457f56038e4e580ab06c62d2c1718bc56056099f020f92b03c0951ec25702b02c361081a0f92b01c4992c0618b431795df011a11f2b01c6d90dae07547b09601812e11f2af2c8e50db21b5c06595feab475794ad184992a96060caff95dd194a11e4a81d5ef2a0557fe7b084bf0121568ead18ca4abfb1554afc55fb984e4e9460755f9897a14caafbcad715d223dc9cf8c3eab471c9cad155f59f025762af9c3c30741568eaf2954b03aa578431086d70b6212fcad152d98fee23a496c55f180220072af2c4992bca329422b95c12bd657be39d86d72bdb18b4317809096df00540088b6f0a0957ae00a95e980222b02af3c1a327b1579622b84992bbe1b5caf1c7271949578605f95bcabbf18b4317808eabb340ac48d55d7997a4e7aaeac5610b6e141aab7c07100e611628aec555097a140a24cc49922ba577400995d72add56fe61b84231811561612382fea06724344809032aadf56148ae84992bba55baac2c49922ba5774009831f064e57543ba87a3105e57647b0954b2b7e057c0d1892b0d3a37a4009831f0eea088c193837306ba20bcac246738ce614caac2c45d2b0957760ee81d51c89576e19c8c36abb3188400b865b2b7a552aaead5d52baf1dfcae755d581264574310801b002e552c0c295bd00e2568eadd8500a2bb126400d915d2b461dd43d195c32ba6004c0c081dd0db63d842c482cd09fe20bc3f587fd1141574e1bb83232ba30b1c11155c388f211ec00955a3a2ba126422b95c32b45571e8158ca2ab87077400984792b0d568e8d486db030255be00984791949457600d80172ade237c3cb850508ae01c48ae86d6aadf1264ae185610aca568c3d187eb100a2004ae38f612b9e55bc00951d79852306c8eb8bc6ab9f0c9c18f882eab8f1174adf95c703ba004c6f4831f04460d7439395cd97f632746cd8caeab8f1b6c0ba80131bd20c7c11188e30dad568e24c95c30aaa006c268850508ae570403895bf002e004c0c28327105a571c36e88db20a6568c4ae847eab974e7c62155c991f232baae3c017030a1c9c36d55c586ce46d2ae1c01b0a0613fc3ba87a300e216c4adfd5bf2b8307740ea86daab7f005c0098de9030a0c7c36e88e3044556f60d081849cff31e464e8e7f18ad56ee2b2865a9c270d847094d75883235d2ac2cca32b0a2b4450a8c0d1c263092adcc93111c9126624c8097012a1214adbc95108f956d606895b398c2363c65055b182b2056c0d38104ab5f318c3058c72ab5b189c78555ab98c21904ad4c60b18e15686225892aab1f30743058c1aa96715942aa867aa4a71cec36d4499812e0ddc24c958f24a60ff4a5987750f461ffc3f39572a967126400d94b3100e14042d895a0ab3708d45f954b389322534acd94b2ab4f0efc92454b38932563c92983f1125605ec1fe86210036005c26886d70b02163c28087f11016257ca5995a3844a3d946458d691941563e39284992b46006c3fe84ff0b621f9c3ff87a30eea0ddc04b958f0db5569647b8c98ab47126400d84572b4346a4aba8ca4aaf755ec60a559d844a5672acfc0972ae555d639d88872ae956766578d69192555ee6578bfb192646ae11a8d6889330ddc04b91ab2af6494c31083fd2b1a12643ba87a31baf200cab944999bae1264acdc5e12b0d56661e2949aab2f0f141cf449986ee46acabd862124a60fc40bd83fd0036005c36b85810bbe140403a94a10aca15a4406865b0932086cacac90111c9564e6488b7d177a326c5fc8c13085f0d7c217449d97822e045fd8c93193a33c460a4499812e025417f835909321274818937901fd56363bd8d24aaf746acac688010e4a55eaac8cc970a263142ac7c3fd2ae556368d58dd70036141422b85030b6e15543fa87252b113d967b28c8aaaef2a4cabb557384fa088a8d5cdd706ee02548d587750f4655cc929862109f613f41fe83f102f6239411180750f9e558417f958b8696205aab9c7252356375cabd85650aaa15843f595732b1346a444c85eaaaf756243d187751bae0ddc00d84ff2af616c48d486db11320ff43e58222ab131e8c3ba8377012e006c31388e50dae1b64478858107fa13fc111880504f946ae6eb801b2356494cac485810da6175c28085652ae71d7c2509572ab13375cac3d1a91949561647b8ca0a3571c946eb801b0a0614142b285b723561d7c2508960ab071c9436b5581873e0e941e18100aafb1f3c472556d9af62f5c6388dbb18c1375e1bb809700361cec8d58dd711ce55b43ba88010f461fa440188e504fa188411184ff07fa16c436d556d8e7646ac6eb88e708e60ddc00b956d24a618841fe83f102f61b5c47285810436)) (q (ReplayFast.packedGroup 6 0x126437a89389dd3324c6558ee9196159ce3ff880b0a0158a60ee9628ace323c4472837906ee411aae6cc1506be5732b37d1ff0d0559b61bb8258acd7120c0ec81dd0d0559a663b8c1317262f7280ac73b11224052b33cca12b8e599647c8ad1173e322aad6c7372b5947861b891e09273126481185bb1c6e38ec3cb87eb0ffa24e437d80752c823292b30c2c115815906ae782c5105e20ccb16c58f114155de0ec93d4a09b328447d8ad11b5230347248c3a9273126471b8e3b0ffa20143d18797204616ec23c847306b2413437d8075058a0fb4417883312721b2470d504d88f211cc1ac85bb0dc2134437d807507da5904adc43ed87f20fb417f5023893216ecabb87970f4658b4ae7904d24f6408a826c01b15fe41340ee8014a047126437a8499204655dc22e8e3b0fd62014b07565fa70631e2b29c6c5105a17a445053238ca24c8a8c7c03b0555408eb1695770f2e1e8c24c85bb231e2bfc811927b8dea45c28c7c6c5127a20b2811d62d2aee1e5c24c85bb0dc213448118aff0df61bd437c80751c764c8c2b487eb100a463c304862f0d9220cc1618acb1dfe2b128c7d5cf08ba597cb3081d903a211dc1e9815b2c6a463c573927b11f6591cb2996639b7230c2b30d5cf2b6d597eadb89312cb54d4e3cb88ed20361fb467c888b2bfa4d4c3f24aff8c5a2bfab2ed3831595596e472904106ea0232811d62d2aee1e5cae784990c4e23bc4728aff2cb21944a33867f03b2031c811803c95ff00642c88afeacb338ec99185552b59595e7238bdeacab1bec03a565395a22b3c6bd8cd71d224c92b16d5e32c595946633860b18ed58fe46e837306ea411ab16c4992c7e0064316962ca4f730a4608841918ca30a45ed8c1101c20d8493d564f92f25722b26c1af03620e92b1fc4990dea58fab12c0952c49592e6068ed51849592660e8111178d5916a579554ac7f55dc3d18797093216ec71d932322e215543f588050ffa58fcb2256479836563c77f564588ba583ab21c223011d58fe37c963eac8332843048eff18c158fe2dd91710dc21174268963f01a2590c304895119463e04b205643ac52578436f8f61012e56dab20d64118ce3bfc6565641923a2b9c5768a5f12fe190c6318be9212230c2b1fc5bb2b5a1bec03a86e108ba1344651964311c6328447c964115a22b3c2058d7b19ae0e94b1f5643ac52328cadb845d063e0c6417f840b2c8324748c78ae6ac7f4c947488c0d0832306ab1ec5e9002955de24c874509321bd4abb5627991e32643b19626a0470b0c009877f204558ee8e383e2ac7310642098bfeac6f033c04656359856326c656914117f158ce6108db9186d463e505897911f230a45fb918f193158c6a5783a0ac5f1a0c9ec86deabd3005400995e8ac5b12fc57f562bac4e2c666c495c7163158a604a81d51ec21b7ab13cc8f195a4e3c6535625812e1212b0ecc5d2706323a54bca971a06361456b88f718ca3a4463a56199f022472abbce370c5a115c00c8aff95fe1b7aa7bcf6529ed540e6338c77270632b2a7bc91929eb55dc5734b199b5224646514aff834a07540c244998932540c57f8b190f2e1e8cae794f509ea577449d94f72c2a0244b0d54f792761884ae78d072956391404882c507e20fec41782ff1c3622f43e388a092771884a7b893d127620bc1fc88e4a9ef1884a558e45058a0fec41789391c3553d6a818b190f2e573c57f849929ea58640ee961529ee13bc56154f7ac32077457f950316321e5cae794f50932580cb0e85e929ed5866a7a950315fe1264877959d9a0e2b0aa7acb190f2e2bfca8194f5127a24ecb0e882f0d9e0fe470d54f595fe11eca818b190f2e573c3d1849908ba13448778d072b3a2b2c048803f007a01042c4960321e2358c8b88805278e2b3488d8a850c16366c6c7835d06be034489591e1a6d20e9258cd61929ea577457f8b1923c25854a8184992c4a13b45615625a31653e4b0e56198e4e2c628f0d4f50c422bfc1ed950309321344193846f08f20c7cae792f72c3258743b088e1030616248c584070aca4da432d80f300ea11048f08807101a564cb11c49d195547864b0880b2af52c66a7a862115fe540c24c90ef1a0e1b5c544918b15861264a818aff1a0e43bc04780912bba39141f8892b279a01042b283fb29560b1401f84d121e24f1c3b1962323c2340c56b8b18a3c347843c88839044a52c400e56238c4220bcb10c93911c953d657f95030932115cae093912b3a5864b0e893d0bd253d2b0fc8070fea2282b0ec82d1062237c1fe86dcac330c9c65c808eab3b1b5c36d88df07fa20ca57fcaff2b3a5774a8187972b9e5864242561b80222b0ab0cd59d2bba540c57f879709321c9cae78e45204a06140379425105e24d4242559daa062bfc3cb95cf0932567482681dd00220054ad0c72715855676a818aff0f2e573c24c845d21de509c2b28561100a13e440087fd2b4640945428ac5003a567489e95a108162b2447c8dcf2121409631790250021568e0ea808d0c5e1b62acec45d158e29d456288f715b625fc3af81e109422b24209848ea84f580cb0c84fe96df067c3af4aff95fe1264a818b6f2bba121424c950316de577439391898c421b5c36c918b2bc256ea57fc4992a062dbcaee862109a20c9c18f83192b9e568c65c91890ec21ddc2c4808f0aca15a432d95e101ea) (ReplayFast.packedGroup 6 0x140c22b80710aca15a436b86dd2d4e4f6438b87230e9e0554b73ccaf1aaf355c7128c7918d23a745ef56e5817a00f2b48c45f18615a261b383e8819b3af4b3d96890e4e1c943918f610dba5a9cb4885052dca01c40668184ad231d24b4856e58a0a140c03880730aca15a43fc8f3b030a4f6400b892b12b21d3c22981552adb0f645a740cd91e60332811cc0d11ee55b45684ebda0463af446f86210c5e38dc28285032baa115c03880730aca20b4419942f22f25a563949694a8670ef41d15179830a52642f486da9d7b49ec75e87292d0a1b642b2856124453af675e96e3286632bc2689178ad575b0c2c496a1105e0afcb5556c3905a0c844195433a0465b8cb7287251d7a49ecb6194331032159427b954f0eee223cb50882f057e5aac32d56e5a4f61b5c8c48456adc749ec39396850dae1b642b2856108ae1d7c0e69188a2f323dc5688ddf1dd3324c8bc8ee8adc30afcb6e808eadbf359c7a856dd84e2088ab6dc389181d3d460088f50adb3224cb6bd6a1011d3d469e693c700262a247a8801cadab090411156d38126228482156d181262282b67cc271daa303ab66c893057e20bab65c17f01195b2641c9396ad8f512461b54338ff2406c3bb96c323161404b42882d286601c444781d72cd95b16b628fbb91da3eeab62c77720361cf449990f111da20bc18e93c2ad871ddc80d8e370a0a115c0398833228e5264a175023a046188471b85050a06575422b80710aca18bcaf19694997b32f49cb56c1912e09d43f256b9927e5afc36b50239d7a5ae48118ca4ad6f09341cf562b8e463c12811c4d120461b842dd85010ff23d94b155023ad6e1c9c81156b9ad723292b5fc5e31ec15af639496bb8e4a004ab5ccebd10321594b5b927b2046552c32d873d2bc15ade71b96b588ae1262b59cc2d195e310c47b836708be2b44b58ca1507c13af64ab968d1d7a5ab646f862108ae40f2b54cc2d19623054b51c41907d13af64af8ebcad431dfca4c882e9d7b49ec75e569d8efe0b0c4194ebd9d7a59cc40585b10a065a14b5396938e92196aa3ad1470b12410c3948e44a08705d40bf96a100e93af64a6968d2d4a1fc42aa85690aca410ca3a914708ae209432d8ebd0e521b640d080bf27b20734341815b11e6596c07f5475a0865a34b52856528ea13dcb51865aa8eb115c8a35043ad1a5a943f8904310de21fca3a887d002644749e3911b151243161338d58a0875a34b5287f1129a58f42b283ed208613dc32d96a70b1e5aa4b56877f10565a74862827b00ea0d14194504389a2141422b80710dae1b7441690430ec202b4b4956a38e525a8ab57cd151ac15ab641796a929325aac15f90c527995aae03a82cf01e6023ab54c0fd01ea01d486c8ac2ad4f1b5cb4786dcad4b462c40a88791d594316008911d285a446c8958a892c724312b51c6d923121f8c05f96a1a1b20232b4fd5e107495a7603885050cb603f407993e52d372a2c5648a8514ea2b1422f8d9aad3331dc64d8e4f18a95a5e1f483eb2c72117c62053e586be4f92b4ac6db24460612b49cbc116762e046498c2d195e32745fd8c6906ce099c47e8ad115ae2b3c6ef8a371542335c3c8860f1d9a02ac1d9822912ce174caab5691aa9645d4b47c1d72bc15a364a68ca4ad1756a46c7526982ba2d4c9344cd999b23402b44c6d72046115ab43c6871bc55a168c585010b761b5ab41c235182559ee37f8e36acef1cec39e95e8acdb00440c2563d9856310422f9634a0471b5c8c480951ec1126639386d687f758e483043eda0460fb4b1e862d2c52130c25f83fb09323292518c7250bd51266316967b11ce59da1f6c3fb204612642dd8a97146259b43cb87a30fd2200c8b8862128ce0fb4b20566d893249ee2dd86f50a0928c624c85bb07f628c43cb87a324f559ae0098ac0ab730de4a7bc37715810fb623c847311ce0d641f688e4946312642dd83fb152e408c37084d10a0a140431086550dfe519c40687f5146253daa7acf6529e928c61b8936923c20e841238909146153deae383db29ee564aac5c3712cd92a5e3fd88070a0124e649a85ea87f724e454b84f509de1e8c811862d2c7a58a426184bf093216ec268966b0df601d4adc83fb2b163282b3ec31f06320bfaac5c6e12cbd0fee39186df07fa0fc41fd82ff11ca0c64478958b090556e6316967b0dbe0fecadc566b952e1e8c8118939097e12642dd86fb00ea1d1431686df07fa0fc4a584a97a04624e4b1e84990dea2a5ab1ec4c3097e18b441995cf19720ff436f81dd2c792a5e24c86f9152d58866308c712706328254bd023127218b4b1484990b76141c2b295d52cd6130c25e84bf0dc21344ae3967d0df601d4b108a9729ee32c254bd6210c5a1b7c1fd83f107fa59fc54b846f002a17acb40c7c711c92a5e241831905fe0894ae38c8b152e1e4ab3fc8f10cf5588631686df07f611e400a96210bd55876ae38a9718e21e34b0e567d994a59ee23c873b002959aeb3586f5093159de36f83fb11c959d61628832acd712642dd85070fe2408c49c84bf097a5754b3a8565098618b426896770dbe1bec1fe807519c659aab2fd65f18d159e62f58014acd70fec1f883fd12be239465088f31eca59ac645831905fe08946b45677a04624e425f84bd2baa59d426181dd194a573c65c887d002959d623c847b002a1cec44385ea9273))) (q (q (ReplayFast.packedGroup 6 0x4b7e31096f8a22b163c96f4343857e0d0c17f497bae1a033427d88050ac21594169879709a256a4b8d95832da61c5c39188f311ca0d7488a801118d257246578c7906022b3c712897aa22b0d7438b94bb18d2572463c837b159e004c7128301195e25ee305897b28de583c6c790d70cd244540e29710ada7560c06684fb05a61e5c36c96d32dfa23cc06588e4ae375c342b085652b52033427d82d30f461e5c471862f2e325c4c2c787252dfa1b6ab8cc62f15855b4e27c96d30c4e15542b287a30f2e1b64a59868311ba031401e9713a9325a5ab86c2d3019a2014b1e9707995e5a265e0970ca5af163c96b4a19ad861b4c0d98075057e0d0417f49a385a603343cb970713461fac3f6901b09a2286431984fd295e4f94ae48cb1195e2b4456b8da91bca2924b80840b123a4f9435891112e2a0664b8b4a1988161344b0184ff2bc620cc03885b70e52451cad482b70db6182431386af02be4f64251910b01a25a246148c6506ce0fa43208d8514315a2647b8d8f15a2306c50a968893475c1c16980cd0f2e13444d18dc509fa5c4ab8bd11f18295c4ea5786210c66560cb7c853522f223cc472970f1c8a1c5c65793e508161ac447b8ad115ae2b3c6d48de514925c04888971310de20bc1778075031632c4b8ac91b123a16b4378884105ce4c446075713993a31e462b85132335579e89d86f0a2f31c8c34395e69b8b580c27f9427105a20ccb618071002e45e404a88a093475c1c16980cd0f0613442b285550ac213ec40284f9295e56a4ae48caf27ca31a45688acf1bca3894b8096d918f223cc305946f234a363c6e288e32b065c3c36c87172c1e435c88a8669038a268c1bd801106025c465e08c9d0ed649024d1c4b70402004c4b8830113462f04920570f83463cea6e2c7971b8a2392b6cc7232bcd37163d187970c5e4c5c6e296d8ae1b2cec616970919555c2ea6383d8ae135124621570785a62582af3c6270db2579c34156d38c4e0254b6987390db15be6ac187292da61b62ac1c58f2b055b66b4b949905de5be2b4bc82f21a2590c45055a98e5247ea169c94305a54ae636c86dd0e763d8275ec9eb14f53a666378e9717a9336649f96bf0db50fee5ec95911ccd0b8e45982e311590b4e06687a30f2e0fb41fd80930e7a3af41698fbb19b2182446d88e30c42189c317893f011a21bc4a88e99257129ee1f48a7b07c94ae606687a30f2e134427f88172c0601c4ab7828110661b6cac082b702be4f9495c8b3316f22ee46148c53193231d46538c3f2d2e144c22f8a17148e529c2f78546a5734f9447b8ad1142a4ae4b4b8c2aa5732b3c7128ad715422af45688a151bca4f946ad8d8f25724694ad4969718322ff46118c172d9b387406d84231716258c90955a9a7ca309cb75963907c14ae660e96a318093a6640284f92ae620a416186db02ea01d266cc3ed07f61cf40668ebd05a64ae436c85b1208624b41fd873d0db205d495c85b100ea0b5c1f680cd1d7a0b4c821882910de074c0e6815f1f7602543d1879709a21ac4472965b06ba56a431984fb0a6a181c6b189510ebe115434f82ff06563a646158cad18ee31045ee88f908be336274cce99185231d461f8bdb2c72117c57e8d009d3323dc5688ad7159e2b646d48de5142a29245508e251bb24444b668c191846307474c8bc6ad9b5c04b1c83e51fc62474b75883f0de244ec0cc8195180a4be45e255a9ab52580a169c73d012602543d187971ec21b5c46d88e30c42189c317893f011a22743f587cb09fe088c03982d29d7b1cf404a83ed2512236c95c86d90b623d8443d904287f703343d1879707da3af431084fd0e4e39144a683fb19a641844a896d8a0c300440bc96cd00e90fee39395e102be5ae446e895120c20feab82c423182d41861d2840b20c15b66b6c9703a236004ca1693cd278a00745138a5928915c066aa8b0687f74f9465088f715a2285465183fb18494c9660e8c3308be4c9275ec0cd0f461e5c1f687271d7a236c317893f25122544b7f96fd0db6580c2f187eb100a4f1488e8013285a4f1c9e68413160a0072b7ec18500e2067c27f95a98aca15843af4ebd8e4e03343d1879709a23af436b86d90b62580caf085650ad2158440287fd0ebe25440cf81ff00ea06149ec8f3b0256056416b80ad11ca5bf465183d306fa0e9420595a91941356e5ce8b171836318c61896911ab556a647b96f315a22b6c6d4897f123a1bb437795a91b1e008c07289af12e602845ca906517215bfe47190552bbd5bf63cb8cd32bc613e436c892d2d4220bcb7d80752d9a59b2b7dc06f02f25be604782ceadef03846c756f598522fdc64c8ca7244e30fab79cb9d162e318c61896f1a892306aaf1d603284e5b0c0094ebd8e6e23bc36b94b32c05033675e967b019a188431785050a06575422b80710aca5a54af151d7a3ae2ff2b77cd690f1a20f4b76d4e704715bae22f8c3cadd3363c0cc8efea0c3328447b8ad1184a0d9c83055dbabb62fba830ca1520c1578e06686210a0a01cc03884570c5e237c75e967b2bc620b44199179285d578e75e80cd0c42115cb3d862f0a0a01c40c295e30db5488e9e1905316d5033675e967b019a451c8c585650ac21ca491186d8adc7045492040cd9d7a59ec06696e32dd224ac8c4840b0e9246fc06896a70b12002c4f78caeadd35b8c75e967b0a0a) (ReplayFast.packedGroup 6 0x2a240188a2714b22b1c5668763270623dc3058d690dde2b4456b8acf15b208cc4c78063146e2a847128a510afa4cd28f5c0bd07da35d4ada85030ad21414039807122ba57549c884d1102247acad2d587158554660c09518a3d75b4c9c88e0506e21c9c36b86db0ebe237c30488db0302254449f81ff078647acad282432bbe57bc44e55a59eca571c1e1886f11be5bfc9ce835701a20aac12f968b0f1a2a3c6818d3b15ae02acad2568b991e5a2c62e51eba02a5b0c8d491eb22362b2c0ac972981a2363aadac0bd07da35d43cb95b50ff61fa4b94566b87ee0b1c66c92532cd55ca69c889492e2a3292b93d5df05a156d63d18797017a0fb46ba93911c0a0dc4ada87eb09fe01c49cc971d2e455c9631387a30f2e57f4b9057238f4643244b055d1aba2004ab90c8db24465bfcb06571fad86553ab8ed20126c559ae39e8012a40323b49c8872724021b6c7dd941b030259aaadac0bd07da35d4ada894d194a4e44b8dd1a915854e661b8843324064e62b8bc87b209d56d605e8e0507da35d49c896f9102e3e94ada8960ae2b46a40489709905a5b0c45055b5817a0fb46ba93912df213fc03885b707da35d49c888170f460dc4ac08fa50f2e134439386d70db61d7c304818107ee07fc41995b527395be63d1837109f24da48f084011b921f8cb30c2c52cc135d61b885b108ae4da43d184011b9247840c187e3058a0b04aff40bd817a254c6ba4ed18c425a9c32d4d75817a5c54310970d24f61a748df8d750fea3b426bac0bd2e2a1a748df970d24f618846ba88071da135d605e97150d3a46fcb86927b0c4235d4768d18b2d4d35d605e970d1da2134440696f9192630b46588cab17f635d460a56f9817a5c5434e91bf01ea1884b86927b09ee3b4448097092df2560c820808f2a9d5c5605e970d0a061fd440384571c6e3b442688c93185a32c464e8cab0ec620e41b396d3134646d2b86c0bd12a65c32b88cc2d193a32ac5fd8b0518855c3605e895d017a200c3f487fb1da25c1ab84c6212d4e552c7b080952bc15c1e9148cb0ae0330ec64a8b0517e53b26b6191151d9148a66168c9d245232aa6bac8391ae95b6611a8df6ad670864472565990723c92af1ccd722f13b464a480bc82670e941cf83c70201033647186dd228e3cea05ec1330df204cc06680bd0fd63b42225c0112e0502f609980cd017a1ff476840bd889602f465753fb91c658fa05ec44b0266033405e8ed18dea38ea05ed3230b761b843d184d10aaa13ec402965f0c4e25847688723295e4feca598683035e237405e839f02820402768ccb10e461a0c08493e511f62b445678da919ae551c5f18ed11845551e76a8c14a7f7189c2dd87232bd62374a59532598624e0c619517984ce3df2809c91d1b8b58e4b828bfc92f75864651444b8266033426886f50e4e38ecb2c88050ffa112c4a886f518ca31d46568c290dc230fc454d3fb1b71112e26886f512a21b8447c8acf19ae58f46ad938326490b4e046970282670b4c6528133019a0b4c4bd892b20261e5c495840b12b2112c27e800b185a30541b095468897406cb0195e310661ca415b86db02be5aca099c0cd05a625ec49590130f2e1344b6c87ff1b8a13f465786211256112c88a853522f2002c2058c2d1956327462b8c79182a310c289836111f22c0c88f8ad7159e28b40688a49154238948ba854b0a8e1a7c5ef8133025e12544548f94adb324ac8098957102d404e20584d10aca15542b084fb0fd6201427c87fd0016112cb6c8caf11f22b6c4bf8acf1c4a2b446f28c6917822cec6168cab193a2fec63c89a3182a310c8af8d8f1eb60ce4231846101b6089c24a924103c2404c33456fd8d3e4dda865c1950929357e47b8d5f21955b4e31387230dad5aae20580d107495aa65e08b3b185a32acb848cb0acdb2684af35613818a00f2a8cc7290db536763138d9ca1db236c8a3497b92f60b4c652505983b6074c36d49a3a1da31a24bdd519019a1e5c4d182d312f61e8c82c5519819a268c27e942712f5416631091152a32188488a96a1105e553c56196ab057e196c3a4905902f23912a8cc87f2a9d509e3948e451176410a4d1c0cd12f61ff43cb9603207925ee16980cd0f461e5c1f689a312f61fac3f6901b284e13f4b7e96130fda406c3f596d30c422374b54882f2d424f0c18e966d2d56546472286730cb55aa6447954eac27406cb6986210c661ac447287c7105e5a8415b961327ca57246588caf15a236a46f28a152e024f945e08c2d182a5aa420c8ed5031e5c52b36d6fb00ea0d0cb365613ac262b0ab7ec0cd0f2e0b4c4d1897b0fda406c1f687eb284e13f426886210c661ac43948e45208605fc3e3808d11ca596cae48cb1195e2b4456b8da91bca2924888835d2e0230b460a96fd22763b52b69d7071961509eb0184ff284e578c41688332d3a16dc95782b712c2451c31395a90e5207d435786db0956057c1df92dfa7ca572450ccad1142a5aa24bdc2d3134603343d1879709a225ec40b8dc509fa188488a896125be5c34722872311e62394b6986210e4623cc472911529760dec009834300ea07ec50c80d1195e0d74b8b955319615c3631086330d62578499f964511e623940658f3b06f6062c65793e511ee2b4456b8da91bca2924b8091112dfb32c4aa99714ada70304008865b0e962862b07c0f9298d)) (q (ReplayFast.packedGroup 6 0x1884281880b0c5e13445628ab1151246ac54249b58abe188421c915d08ae575431788df017a0fb440889b515865c5444c95191462553c7df82c704e20a8c19449b58c42115c31788df09a226d48d496c3202a51cc56249b589a23d94b33455f8c4210e4282807322ba115caea85030c5e02f446487f10ff209744da892b0816157ca8c8d1d203646a497b911d158a2ac47feca89046a4c4268ed5190c5e236c46f8cd92e421c94a3d49b58872188428280731192140c3fc825d0fe215948ae84572baa18bc05e83ed09a226d468e91a91f072b145588a89158e007454288f71072430c5684d1d8c5e238c46d88df19b256d4b908ca10c4e1884392875f12c207f48114cd9811e0244046960c936b10e42afc62108ae02f41f69200887318bc31080bd07da10e42b296030abe26d49008ac2936b157c05e862108721594b0187a307da46a466c8ca48abf188421c85652c06189c317860911be13442af8ac5157e289c52c94a3159a144c47e8ad7159e29245508e250a8e393c7768ac10b9220b443792b68abf02f43d184390aca18842af9603136a54641f691a92e3e1884b0180bd23522324ad249b58c4e14dca8c862f11be255c4a18ffc887318bc31086091192134468e87ed0fd6014c27f8071020a3e0c4648d1d087218843f584ff0b6e580c3f387a30c5e189c05e83ed09a246a466c95192e465c94392875f03c207f48118c6518ea30445ed8dbb01c204444da547ba8f6238c46f86db0bd60fdcabc547b91c6237c3e585e90446442e1fb86da99b3238c46d88df19b255c47e4947b2ba110e631088c90c5e1fac27f8071020a1fb430480bd09a224ac21c95b3158a2b2c558803d1b1e0f4c070910b151956ce05e892b0c421fac27f85b72c061f9c3d1862f11c6237c1f691a92ae25464b9287250db60fdc11187d10f9628c2ab8c8e311b6237cb35840904461b443e5893e9a3b1e8c31786270c42182446f88c909a2347427f960300e20414ab895b3158a00ec5658ab1157e00f456394a3159a144c47e8ad115ae2b3c6bd8aa11c4a36ec5608eed151a20b40aa81fd10de078456487c108460ebc7b755b3817a1884b0184ff0b6e01cc03886270a6e23241f695b32cc359844af845aacc3546447188df1f92574445d8a30ab671884b0180bd2352546446484ff0b6e569631385370c12134440b82811f7e1c94518958910de25446068ca111ee2b4456b8de5157a2a846518c61193e2dc46278c952b6631c4b668c3aaae3188468e84ff0b6e189c29b96030f4618bc46f80bd12ae250ca8c8ffd902e5c5444c8a3115823efe47188df2e593476310862f0c12134468e8fbf158a5ca45654fbf900a15a431786091192134468e8f83958a2b2c558803d1b1e0384546815503fa0f4cad84d1d8ffa13e4402856111c602f41f68fbf1f061c9439486d11a3a004a7c1c56111c602f41f6875f2ae2129c0fd8f829f7f238c46d87270ebe24fc0f089511f7e46a436d817b00ea0b04200840b194223e456d897f193e30ec7fe8bf29f7f238cb5f86d51aeb0b3420448c9817a0fb41b88d75119216ec32a946726d23efc8f048c99aea232434e91bf01ea03f41f689490c4202f4b3096f923165692b7cc37109ee4da403a9479158559861b887970f4613f4472890926d54e661b884332b4d23266ba86211192159405e865327325a148c5914727221c94b7c87272cc21fccb528ca4acc3598440c56f987da35d431080bd1192159432993990d0e5bf48c593912d0a203cb8b95872d1b1c5cb4653998f4647ae27e91e09f0751e403a48c99aea188432d80f501a24ddc05e83ed23d64e647c187f10fe6462cb4291472da623245628abf151a2a1456696b58222376a464c72511925caa7c1c3ed017a35d49cc86210cb647ac07a8f8323162064b4291470e4e1c94b30cac306e21dec12182732ba14e66310865b23d603d49bb93991f06462c40a80512d0a451cb6987170e4a5984b46cac5157e2a345458acd02223e2ab30c3710486004c1638271069210041cc82aa9f07188432d80f501fa0dc427b8f82a73347ac07a80fd0c420dc440784f726d201d420082c505822b0c3939616a3d703d407e837109fa3e0e9b480752cc210026bac0bd07da35d42dd8e371c764da46e481832df135d61f680bd1aea0dc4702939123d6159428184ff0f2e1e8c03893991f061fa43f3971d12c13e0e8f585650a061e8c05e83ed1aea4e441b8968d122324443558f82ad1b0fb405e8d7523d6159428184ff00e21e8c03987970abe1344b4696b52e3f3294b8bc7272512236c36b56b5aa324e448d4971701225c7ab46d6d30d5e14dc9c8939906e2205c1e1939d01a20534b468ac12a325ad444c8a312e5b004c13895d0ad6b1c9c36b86092b655a368d496c3007e0d5c15551eb817a0fb46ba968d23d533660c0873d19b15a369c889492b4956d63bd809501260604876889f081208743f251ebab6a140c8f5850500e601c405e8e0507da35d49c883712d1a5ad4b96843308025cbc04782d0ae5f0dc421984012722085c9cc572d8fe22582b95c3710ef6004c13b82c7065210243e386d111c95ad690096b4ad1b02f41f68d7522ba4e44b62971aad172b14047809128e70234b6f51eb89a202f41f68d751c0a4e44ada85050b365b4ca8c91eb0a06202cb4686b1235251cc5628acb1516) (q (ReplayFast.packedGroup 6 0x1c9cabed7092a971b4ca398402a7df1e8c3cb8341093210e421780bd07da4fbcaa587fd2afa562e1bb82cd1f92088aabed1152afa4d4c2d886d32c06100c2028379058a01d4391960f2d1955f638b887b0e7a1cdc45e96a1159a2b145458a85157e144c47b8ad7159e2a847128e7111a2393aaa5c49927de10bc3cb9115068210e405e83ed0e4e5c2436984031aea2374aa553ef8f2e0d0424c842f017a0fb49f787fd0e4e55d42d886d32c0635d4a3995750da610241628075035a5a4aabac6dd07ee20ca9f7c7970682126421c842f017a0fb440b84f92912445439397090da64fbc6bac3771ae94fbeaa588dd08120b1403a843712c14ae60ed80ce917b1cf41bc8183005e58521a0c499087210bc05e83ed09a2341c36b86d9295255f42d8858f03020b141a088bd2ce64ae42008377158a023cb6f52b9858a06046838d1705f24ae4b4b877f15854ae60c093612dbe446a45ec3411192126405e842f29520b1436c81810dae163c21c83ed09a2204495c84011c22562c45e82fea573341c68b82f9075e1dfc831905500250ebe5628ab115122a2c54288f9046a5aba1a0c8c9093255f405e842f29520b1436c81810dae163c683843907da1e5c3d1882f10de4ae43ff88052c064fbc20082ff11ba0ddca0e832b06960d04af28ac515162b1c55f8ac9159a23e4211851315ae2b3c56d8aa11c4a25fc3e08ff5075e12329f7c2810dae163c36c818129520b1441790d110de0b5c683840b1a2e5b84b6a969722364f1c8958031157e4edc47c8acd15ae2b3c2899311154238947fa87bb022a258a95cc0bd093210bca5482c50f2e20bc3d186d70b1e10e495c82ff117a0c6c450895106b14ae624c80bd085e1b5c2c786d9030252a41628797105e43443d18d070872345c70d910b25721ff44969696a5731e5c4178817240321ec56144998932329256ec401058e5aea24cd201093210bc05e83ed25720604ace8add1016462caba801311120b1c138834906512b7605e9201093210e446483ed27de0ddcb3b82c715ba10029f7c0bd06ee10bc1f696b9256e236416093ef2b35567605e842f2402126421c83ed0e4e0ddc7b284d1256e0b0420084412ccd566e05e842f0e4e0ddc36b92b71ec20b04acf44998932329295bc6d70db216c40bd8074893302f42179201087223241f68499257205ec3cb837704021e8c3c184d10b623d8403a80970b860b5c160910b2ae6100412f8281100a102c21a8ca111f22b5c5678a4919ae30347de835f262200d41d9823b038a2734888899708ca30ea900c42f017a585c7c1d0bf2c0d10e605e83ed0872406c97b9201256e3e0c1bb82cd002656260c08408a56f1fc43f996a49f0710e495b8777085e02f41f68f832a961ddc46e87c71256527c41684430b6201d2abec42f017a52a4abcc44112553e0e21c92b7240202f47c187f92ae3462c9a94f8388724adc90080bd0eee10bc46483ed09a220642b28f832a9623743e39353105e16c422b86d3058a01d432d81ad0805552e56194a386f223927c1cd071f054ade80d83ed11da5b1444585551f4214ca900c4390eee10bc05e83ed24020ddc83187c71c3548062178439017a4bdc900901b07da4adc9a985b10da6528c46e840308120bbc03a81ad2a9e076cb1b54a39c3651ce1bc8ac2a6a74e4456152b7885e10e405e92f72b3a48061f688ed11163e849a94439885e10e405e92010fe25a1495b8ca495bb102c56e52b78fe2462c9c888ed2aea220439b95fd2cee414c0475201887210bc05e83ed2402552c0c0818315824adc3fc94732d0951ee2f285e90fc951ce139877b06ee1c940098fbf058e0a8cb408328a56f1dec1bb954b02f6206427b80750582100417c957d2215480621c842f017a2324282850308ae01cc3fc9391228e1b5c12e8ac10e4a46ae1bb8fbf8ef6574468ec277002510e621780bd0f2e1e8c3f38d1d2a9613f40c0818302f601d47df89b511ca1f3c21c910b8582088a21cc9b5012210e27dfc18329ee4d8a68ec7eb017a10bc3cb87e70f46580c9c891470dae1c9c4da8725087126d646e837719b110e647287cf2ba22b02217c0bd07b6232426886210c5e10e42af8d1d0a06115c403880d136a46a45588a8900622964a51801d150a33c421749b59a3a188446484390a0620342af80bd07b613444da8915192a322c6068bb116e210bc5f949b5a21618bc68e86210872157c28188071586141403988c9101a0974038915d08ae575405e83ed2a3226d47df510b929210e268ec6210872157c31788df017a1fec40096031a3a2524b8a4d1d8872254c68e50c3993a2fec62b8c791886122c5ef4d1d91be10e431087a322e216dc03980710c4e157c40085372c061fec05e88c907da582c4a488991a393efe47188df08063f2436895892ba1347647188df2a3228c4ae88fc9136b257422d455f8fd21fd428144398c42232421c8503136a24ac205855f2d5a202c56ecca1181a322cacd93108abf02f44da892b0abe188421c84570c5e237c56e882d10665c54499910a95bb157c21c8811017a18848ae84572baa18bc46483ed1582347444c951914623efc0098add05460a4c1944d1d928626d6310843908ae18bc05e89b5129a5c6c1f680bd0872157c4da86210a0a01cc464850310160974038915d08ae57547b296611a39408eb418bf89a3b) (ReplayFast.packedGroup 6 0xb544ae835905fe102cb88434f86821be42aa970d097a12fc7fe86c306821b841a7943f12a21344a81901518ca30a461f88a918e921ee4a89322869f1554b8684bf0c5a1b0c36f8019068206940c280950f2e55d42aa970d097e18b4361801906823ff425e801b0f461e5c7f986df034a061404985bb00ea1b8426882d510f64c8c1a782ff295e3ca2991d50319424056b238f15264921ee0d293d90ea21a0a2aac87b12921552444c8e30d9648b22aac87b0f2e3ff436183410b760fb426893230aca15542b084ef2b5a52c480a93610dc21bec03a96750d9a521c9168379111152c63709620a64721ec3cb8ffd0d860d042dd86e109a2580c27f862d097a1b7c0d280752cea588498fc7512b5921ee3d187971ffa1b0c1a085bb10f620048b896030c5a1b7c0d28887910e01d2826c9a3218540269b483710265231e47593f090f73ff436183410b761b841f684d110f601d40bd81b1263e4d6420188e306ee0de436f95ff0b22163c1659323208e222604688c690f70fb41a0879710f62224277959b1949231e88d80132cba5372444cffd2c061e5c443d675194921ee7fe86c3068216ec1f687fb0ffe1ff443d960309fe4a2400d84bd26b2221c13d81a50302005403a8889068a402243dc7a31ffa1b0c1a085bb0ffa580c27f80190c5a12f436f81a5030201d443d904d0882231c45d95b3296121ee3d191e106e24dac080814f10f6050434188f2a09b3ff41a085bb0ffa580c36184ff0c5a1b7c0d2879700ea59d4370895f209a328aafac26717d1232e31686df0302232cafa9009002957d62ff8a309197232c1a29678abcb09341d155e385ea0ca224cd1e106e20bb424c55b588be30aa443c887118e17aaacdd675058a1b342c79487245a566c20255b3857a59e2ad2c041007a1a0aad0c6df290e48b41bc95feab3f1fa43fa8506ab3b1fec4038506ab270bbc4195571a9261012361c6c3129255c2ac5c90d095555c6ab883410d8a49ec26193ef2d863292ab8c6c30fd21e5cab883410d8a1c94abad709194955c636183410b761fec40386f50a0d2f9e60c8be7189a45e4617554b828e12aaa7bc6e109a25882a7ad5e3159d1b0e7fe86c306821b8426887232c413ca64798f289ffb1bd41a046c38d86130c1a086c52d864fba363d65f195d1b0e1a083ed017a3ff42dd86c726b21b0ca7a850510f60de41bb95a0a9eb1b1ca339487245a0de4560548786ee0b042045479a9ee21ea7fec3410b760fb436380bd26b24c8c36286c30dc213447fe947911c20de44198ac5208e0b1456694672cb951e62dd86c726b21b0c204887b058a519c71b52d9a5b2204aa3ac69d240151ce6d495f519454fbe392872900294ade95b8c0ca62f0c6c18b9100a56f43045f9442f8c16360a1a0c341097e18b421786d6a45f4c5cb4f5201918e1d7a7dfce6317993e0e65195c719423d0647b8ad11b52375e7c0891a95bb24ac2789486885f1c9c2174a9791da5b02464c40b05fd12669b484008873182c727442f868212fc2618ca5075f18b48a391152d8600521a0c341085e02f41ed88c909a20ebc21c840b09321b5c36c9617256e345c2d88f6107ee563422082f9152e025c56e96852b8e2034ac994f52bb12b763cb8dd689330d044a980bd087210bc1d790bf0dba0fd40bd834107b623247c1958d0932239c4a3887b09a22b744069593181a2ec45b88c9519162fcc6788c9e95bb1404039894b08b521ee3cb88e489330ebc6524439875e10bc05e83ed0872585c95b837728f110e685f91471f060ddc56e43af868210bc05e83ed08720ebc68386d70db252a468b818105f21264473893f104a565224cc5b1152e163c05e8ac30efe3efcb8943af8682254c1f680bd1ffa0ebc21c834112920fb405e8ffd26a612641f680bd1ffa0d0421788c90b6217843698f4108ae462ca4985650fea196cacd81ad245e239224cc3ed017a3ff41a0842f11921e5c3f48801222a55d4b01959b0b621b4c2048e1b29260b14483922f035a36f21d7c439068210bc05e87fb100e462c36e83f7106221ec1d74439868210bc05e83ed1f5e10e424c8d070dae52a40478091058a38444a488a12c3e1fa48c54499868225241f680bd1f5e552c9a9443987da02f47d78341128e0ebe1a087fb017a201cab84341893210e421780bd07da0d049f78ffd075e4804a398f4127221b74047809107ee20c449988a0a8e71344aba85b129123ff495c88bd2d15480621c93ef075e0fb405e849906823ff426892011e8224ac9c8968aa40310e41d78499068210bc88a92012e1224cc4165201893210e49f783af07da02f41a08ffd09a21b4c495840306f25a2a1d7c3ed017a12641a08ffd085e562c1d796730b624e4436e83f7240220c21d7d58b07da02f424c83411ffa4fbc21c842f11920eba7fed1a90da635d21d7c40b075e3d049c88ac515623ff45424f4191c21b4c7a043af89a255d422b959d2aea1b4ca398409059620a41d794752c29562e1a08499017a0fb47d7958b2ce616c49c895a09f5f0ddc7d7558b88724fbc1a08499017a23241f684d12b16567645e83aeab1713449a986d308060de41d753ef8682126421c842f017a0fb43cb87a3222a4fbc3ff958b2aea16c439392b9aaea1b4c6ba91152b36102416282cb00ea06b456192b92c29566e1bc83f31e33023c78c558bab16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540cb40c5ad0f1959ee050809d04ce0a2ab3cc2c500e959de42785890dee1702497cadb12fe2b446d48427125e2472b39c039006e1efa95dc5890b810cce19992ba9ffb16ac48c4b9788562e5a75bc6210d363ff21a7c4d11d6e0d3a50fc2ed143d59b637792a3123952fe27188430f1952560e6819f03fd4ae603994be97372e6c4ac8caf17364a0c6218ca50ee2214c95c87ad185a0894b339495182959ae07a92c8accf599c12987032279599e17c88530ee2092c0058589285d597e1b396051cea06fc05a8cc4a06f02543948f6697372e6c6589037185a32bc94196a92cbe32943b8966704a20ef43d6965510aa493447194bb2c8a16440d796a6accf3054ae480a515a1597e81b8c2d06ce2e6c6578cb1195632745c08b3b1782205c5fd88f91b362b4423584691b52465cb2f8871132e4d6c8ce8c692cc31bbc376898aacbf32741338c2d06ce23e45678cd7076e2b5c5508d9b08d211ac59d8bc11f6e1f04284965f2dc631e2b2fc1090cfb189c391868f0cf955fe3b885912afe43bcb2ec6df034a4932a71c41329c559561288771241e1eb2b23c7a110aa4d92b1bc0f7074d58be3b487ba9def1a142ae867e814b37946d49397014a34f26cbc5131dee3fd25cdd03725061ffc3fe8ca50ee2212c6168bfb18ae365c3d6822504a6092ca1785890b2201d4a5d8ac30c5e05e407888e5019e042464e88f306ce099c08e8b9b008a2f7a6cbccb1185a212c3b89283182a0d8420c87ad195e30541128d96aa7f188407e953e8beb25d452b85f4ac0f071cb035627821252dab0fc41906c20f8ab0ec99b2c371dac92556158b5a59b2183c265060d581e0de81388beb152c2a685a30be957fe31086f52df94a0e3cf834ea06f4ae43d08ca510aa493481b817b06e24da4b2684071046581a81bd2b9194a493442b8855195e05ec81b9493262a57fcb0388230b1e1644ab88407250611bc1bb961aac0f4e4436e88e30c5a101c1668ac2abff52a436d88e31046101a81bc837206d57f621a82f1080157be34f80feab9b1a4c721503791f22b446588c43206e3052ad9d4671c89567e0bd845aaafb58546834f299e5257ba9c9c37708120ca40c0801284270de410953619c0a094c38152b9817a4e4c65287712afa5674561862f26c24b5c95c95cf03ba553aacec62d2afd566e9b48402aafb1dc41bb91a9059a55d42c4858f105e092403a88a102f6573c6ba52b9a5ae5c242c886d30d9e1b142c48d75257255f29b0c379030651e468386df2c82573c2c4858f00ea4d84008557f8b22133c41685e72e1155d68d482cd0446163c4178325114154fea33865ea9ef148426754b3a62a1b62a58c62d0db21b5c0bd858500e9521e98a86d6a8f3060c683922d262933266648090894f129c3af5393817a1ffc6528771202a4c8caa787290ee24054991954f030251e41b887ad04a6092c9c986270db2386c36f85890b2201d49ac9361158551e63b890152646553c0c094871aea51e2a43c45d2b9951e63d68505961a141412a543f877e54fa9b0c1d926c1446e008911aa7274e4c316862f01194e4e4798e1aa6c306bc06753258c163bb2991c87f25214c7ea5493158dee595296cc0870d0940562c7887d10593ff637a86569fe7094c8f04f298b16024271dc58b002936763b9877515812a2e6e48407063e0b42494c96b13d922a617c845a90f72ac45458ac52afe2a12361c6270dbe060c16082bd008214ac363450585f210121f6c7730eea00f21a0c3c1169d02f61a780bd068216ec37a959e86b31fdc3fa87e9113e4b6205ec34f0d860d042dd86e107da13442828fbb11da02f437f83592cf6141c31694b32c410d6628286c307da0d3c47680bd128a0d0449486ff0e063eec49f96bf112a4a24a0d87a30fd61fb471d835900361b1c98a40bd87da0d3c36185051f7623b449f96bf112a1f24a0d83410dc202f4454943f0dea134443d48a98d8e38dc31086df030257a205ec3ed069e1b0c2828fbb11da24fcb5f88950f92506c1a086e109a222a405e943f09ea21ea454c7eb0b7634843638e3b0c4251e2363c62d002a060436f4505869e1b0c1a085bb0dc222a48e18505017a006431684bf0dbe06949ec81851b3a1bd426886c68a0b3ff445483410b76470c1a786c30dc2134422b93930a0e14142b2862d2cfe1bec794807491530d0437a834f0fd61e5c36183410b761b84268960309fe006431684bd0dbe069445493d9030a1b1c6cec8f11b3922a603a862d0dbe59d40c09621110f59fc3498ae4869f0d0437c88a91292221c7fe83410b760d3c454959d0a0a18b400c939308ae1b0c36f86fb030a0254aba4b1991d652ca443cffd068216ec1a7939308ae1bec44348a99ffa0d3c1a085bb23861b8426888a9263e2c644a689512a064054b134b19868216ec7fe834f238622a498f8b189e5359d4b1048a9868216ec7fe834f0a0a18b436186fb08ae1b7c00c85070aca4e4c8e186e109a222a40c2962f012a3ca481e97089e533d94b0e895f26452c669c984570df601d4b3a94f6919730fc2118c1091530d042dd8ffd069e4e4c22b85050d861bec03a96750a0e470c37083ed11522c6465748a98036202c13d88bb119515564758684869f0d3c4a483410b761b0c7fe87a30aaa5c3431684bf069e5674401801b00321e5c36f81a5030a01d404a80932e12) (ReplayFast.packedGroup 6 0x58fc1a7928e93df310c37c80bd1d6e4aec6349693182a43545ef974f01c230b420689eea1ab32ac6218c9d0df202f495d9693182a23ec56d897f159e335c5688de51bbe3adc6348c9317022cec5e0812b2e9e30b41b0840d21aa51b44f780db2e9620ec4c689c51cba39d4ba9c1b903d15d46b5392c8ae9f1be405e92bb29155d2e3b18d3719b61e32778c4671de15cae1628212ae3b0c7410e827eae2f060c04856e78ec63a1ab66c0f9237d5b1666a892a924f5694493500d82f64034a08563fadce1c5c877963f06ea0dcc987563fa1de01c4b498451073e0e9414e80f103424c3c36d877f1046088aadec5810b0a14ea493c6f919aa02f4493892aab4b1aa41e180f703f24042493c6f90016249c95dc60125754a3e313868f0e462bec37c86d92da653dc2c4800b2d26216c66a87e302f20e9412195a49f472c84a554ee9995e23dc2be8cab1736324c6588839193a1d8c59d8bc10d622b446ef8ee91b8e4a3c6588b9b192632742be8cab15a2377c6e38ee910721d8c5c08b3b17821ac41be8fa3090e36a448d891905ca066c2d494270de155ee4c5898d14fe261438f804b2c0d54e66d4891b175628dc212898f040e274411c528f982a08dc6d4891b123210ac1bf85a9251e1bc2a13cda91236246417286ef085a509c4c54fa38afa25827c5c3830f213b5e34b951b1dae13b4b1f4ed7aa3654d4a9c95a69cff1d7c2b08eb694fb09c4a8346f380c629f43794e7b859a088a6d1c1a703520e8257dc8dd1f4658fa40acbc7179236e45ee457d92ae15f44058c5719623b5c38b8b9b192632bc64e872318f23e2c6348e7f185a2bec47e86f50c42202c62b8c9d0e4631e4289871715a22b3c6f28e251c9e19bc46a8109102a305420c8e7b07122f7c068869f1b4539fe2be8ed70e4a1ca4aa78349101632bc39187171736324c64e876315f623f42378c57193a31e42898ad7159e2a848cd8e7f10de097c19482cb19493e2e4be843895f715f476b880b18ae32743918c79195e32c438b8b9b19261d8c62195bd1f1623dc5688acf1bbe38941a78e4f0c1223544d18815182a108caa1481598f25bf4919457d92be2bec6168cb11736205476b8c93193a1d8c6578c432c9e23e42098ae715a22b5c5678ad9123a246c6ef8aa11c4a21141a787231d6e31e46168c9d17022cec5e086b118d2268c2be4afb92be2bea97ecad715423b3257dcb9b102a3b5c6498c9d0ec632bc47c8ad11bbe0d3c65788f915a2310c6588eb70e4a1ca4aa7872318f2324c3b18c69194a59dc57d93692d892bee6498ddf297e37946bd8bfb17022cec5e08c152af62bec31d92fcad8b0dc4b3b82cb080e5044369817b2e8156f639287292a9e1b1437d93152e823292a9ac6a326ed39ee1b084190dea188464e876317022cec5e088fd15a2377c6f28a37069e39eca3691f31cbe34f41c4898b045e03444b286590c2a1a1c63c457d8ec628dc1b6836f1bbe52fc377898b149a509c2be8964a9eb42c4a9a89649daf257c76b421b84ae086c10b96de9daf255c76b542789b618d451b836f06da259276bcb9b192632bc64e8cb12c9e2b9ca13840b194a3b5cab794f508aa247448d86210dc220dc87786d7017a52ecade92c92cd621bc4148825073a2b0cb628222a2170ddc8854ed79dae22fc65290ef1a0e2b0c166877f117620ba76bced71961509eb278ae71962310c5cd96cd185a4e7c41b8ca529ea02f4a13971ca9eb2e6c6498cb11886593c5738c2d273e21144218413142e32743b18caf17022cec5e086b118d22eac4c5898f136e2744a7a881518ae0a042708ee111ee2b445678d7b2e2e5cac11c571780060db410283e307d2118c0b754f59886202c5fd94f511f15b36b278ae72d9a329468390ef15860b341bb8faf080e07540bd90012e2d5b366588c430dc232946dc8c2d0df64c54800974b058a5b3443e887f0426553c56181812e9b0ddc203574b858a5b3486c974984262b0aba3c31f08055d1617d93649d171b5c74586daae870af42005741a00221fc83446399bbe379431c8a36ae7f0ef412682aaae272614b89573d8706363ab9dc40d09195ce637a96d323161bd43109204ae6f028c04e8ba10a261532b9ac51320b95ccea499678ae630f0c5ed572f8ba6172ca0a572d9cf62344492572b972e08bc4c590b1134e0e0c3205677909e02f4b3b572584da02aab5fc8512d7d5c8e21d824d06e20e7ab90c5b50dad5c7e9cf8c3aae3b1884b8dd4672b661b5c2c487e325915c5e3bf90152e2e004a791c2251e45539600d877d29c95c5e43f96a0a84f188403986f51b2243bca1395e1286d090612082c305fd5c4e023854eae1b1df42c88b20adf3308c6dc8c38acc7598c60d54798b1246a29fcc37928f24fe400856dfa822162441956cd8efa164480a93230d8d50461b8941100e95b1612f8d58ad83237c3649674acef180cb3b56bf88760d34162824d05fd5aee1af89bead73060c1bc94791b6e102439c82cb0021418e3bf837720c55abe8d48faf2d5b1624a4956a986f251e2a55d467295556161619584a9ef1df42c894f6ab77519c310953f01fa56eab52c09f0142124aadece4521de59ac96490432b794476008911cad2f171c3dd5693801624aa8ccc6ef23315a369b483712cf3100c200817b2cf15a0e0de8492978721145e14b318efa2cc2a81cc6709c6)) (q (ReplayFast.packedGroup 6 0x25fcbac8c2717c62ff460b842321211576448858f28524c542ae449f9bf62014b1f964b0ee24a0c1a786b12dde4c5487790250a6a573424f8ca9193631546338c7711ee144c3058ad7159e52dc55e8aa119ae3894b4c81c72c86563c43788930f824f3412f96b111c618bc5638245044620743d656b1a62a267436b5643a62a43bc46d86d70db216244ce807502f22544b58558f98562ef45be893f08ba5dbc41b906b04da496478f449f869e37ec3b892832dde201498a90ef2c7e592c812958f11c618bc24f88932c86023412287ad249a206cb81c1750db5590e3b8942d11ee2b44052912b231e5c0a24fd58f0c5e238c46d834f1bf61dc494196ef100a4c54877963f2c96409424f893f08ba5dbc3d088f7159e335cb2195c1011a208c111825f053a591c9f283b2ac871dc46f4847d063e590aac7c34f1bf61dc494196ef100a4c54877963f2c96409429a95cd0dae1b642c4899d2bc2181c03a818b02f2067c0d189510ebe1abcb58958f11265c0aac7c805127e5dbcac787a12eb95ac63b888dd2e06023c12294992db9563e47b8ad714925dac56d897f159e389455e8ad11b5235ec22e976f106e5d645858b511846309c60c8c1b183a563ca169761182e24949928301038e4964a028998ab9b4c5431388ef2da61a14ad6899d2b9a23929ffc6930245409687787712506025404b85c31122560c2c793ff28da409430488e30c4e20d436d8e8b127e20dc3d0853712a20adc0af818b08ba48bc2f585ed2f1630ac47b8c1318820d84568840d2d615e2e47b8ad115ae2b3c56d8d7b1b522af4712897f2eb22c2c5a88c23184e2e4460c8c1b183a5d8460b88b5264a24940e3940506622662b25d283233a5c6c40b54418bce5102a21c52128853a160628e8511931b7c2d986d88f33237c47087990dbe1b5caf086e1123a102c1d2964a8f2b093c47b8ad11b52540c48e87951191492e6a988f7159e335c56b8aa115a235ec5a88be318364634a3792a324955e264148222a497492c4c757878ee2189ca7b8ef711ca4f540e98121007a1b7c10c881b0f5958d60da8bf91856326c5de8b3711ca0d7447d963515ae2b3c1338dbf08d22a8466b87c1076e1dacb715785983a0294602576d85da338ab2ec59121de5974a72571b8c425c6cb77c24f21994ffe46d8095012e334ca3693ff2499540e48c88370f5a0944b25546d8ee25db2830d6a120c2023a8c7c3bd2ca9127e49f847708ea127c24d976f1bd2004c00887a1231d50a62c78b209d034934bb74e7f881a447a6fdc8f71bf6326c6488763069e25446208e7f18ce30ac5de8b7d166e58fc65488110502203c3588ad115ae2b3c56d8ddf1af637945508cd71c4a25fc7408c772a06182c6a6836708be51b41b39428a8db4a9400384db27065bbca3686f29d032b3c66b8ad71542326c31388ef0d1e56b433f850902121eec437893f08ba3a026fdc34f12a258fc6fd8c97191230e46118839284f362c9cf4dfb869e254473f963f10220a04358942711de37ec47c445999d20bbc22c4dfbaa722b4456b8aa11b52377c6fd5427869e254473f963f10220a04bc3942711ed5b1e0e881d902b5509e5688ad71542509ca9ccb2317523234b638c20a84f36a46ef86b11bf71d8c6fd97852ce654e483a88391b8e4f4c9cf93970b522e54a138c30aa7336a4bc28c27182e333c3b18da91bbe309c5c893db1b8e246ca9c93d2af0f58fc407834f0c4e1a3c77b95ad0ab24d2c37088f915a236a4b19d7852c654d2e36c934b0ebd5e1648c891d27b620e42098c3ca4bf0044009925f151158c61de8243074d494e1de9630a0eb56bc83a4cfd8b1233f273fd63f101e1bd46c8869b24a6073473f52538dea46225b7c34b095515762fd80950bd6494c745855d16dd5e0e613939f18795e06477940a8cb3578432c577f80e216fc745577d98ce31dc72a8c12aef745e464c4a0da2f22834738577988f65aa40465777839a5782bbac5b30dbd5dce37a8e44ad3f237c3cc969f0db15dc637096189c8b391496481d52bc15dbe3b895cf2edb20bc98987ac9f47163c7d15015a00240527d0c8ef1f4144d62098da9142a4e7c1f1883722694ace6308c7111ee4acc6124b63959e335c56b8aa115a2099c1b38b62aed72eb4b9b8b98aa7316a4172819b085a1bc431a9538aed3004c00a8a88aecf00642ca57658f7e0eb44d3576384d60ecabb0cc23183a3064ac78e4eaebf18ec3c8575d87860e9a4bdc8f715a236a44bd52d991de3bdc96c53ff834a1b7c2c793cd00264ffabadc47920c6023ababcad11b525d5cbacd63912355d5e5688da917fa333460b5189a3125d5631086d92bc2197aaddc011002a56eaba7c2c52e950ebe3be8591075d3d1e46f81831e8e084aba5c82f11c21022b1fc94d069d54fe037953eab774354563547791ba0e8295dc8dd01ee57ca598c62d16614a3e39e95a2a1ab29d46dc8ac89dd3047401e4cdb881624749e64b9b926e51dc36f4b2595422af443980ab060a22ba4f7c83b13164bec1c590b10f161902493c2c52e56338c561457d81b6336a1a7cee912b232945cd8c93193a1d8c2be8caf17022f04774880f13de20dc66a818b124e305447d8ad11bbe0d3c75b8c692e960d9459249279dd22e6c2be880f195e27bc42d8cd5106e1be46498c9d0ec6204449395bb11f63a1c56882251bbe) (ReplayFast.packedGroup 6 0x37f61e094af1bf956b61b08235134e2a3c69c4f238df604126fec4e11bfa0d744d38a8f14b634e479186409bfb13841d0839f01a208946fe558f842a00fa506ca0d1885560600c8122828702e440487fb100e50f40a194758c421bd46c8869d28ea5ddc32d4143828631c2a1ec8eb0d2249763138de30cf6021c5824143992a3d946308c4f184a182c289814317e5441604a80710dee16047454e8186ce1d8c30589a511ae46d455084e309b61eec3de8fb70a3209b468880d91981050e1b391051ce102e60a180b919412c1636b943d0dbd1c0e209925d1d2502e605c9283028630a4b1f8ca719320d3c3b8958110a625143d68c3f2cce30442068703160a2fda381c77110a61eb4b7782450e065394562942f0c5e16247405581ab020d3c4a895ccab0302e494195810ee2050c316862f158a09143d6924d031620dc4028c530c4e31d43108c650c1230a464c963f069e1ac44a88513195a329c5dc8b79166630fcafb939f157a2b9c52f8a6b124a393c33681c724b21c7c5408a87131a25d44398b8aab03563c05c928302860d3cac088911126446cad690ef0db21b5c0bf81750b122b1403a8249219956060a18c3f195a02e43b88c29069e56b48778cd30db21b5c0af8589125220dcac055ad81724a0cad695cd828632b4b1f96f4ab5b5bbc98a40b98172563e4a8834e942f1c0c364885b2d3902e650b8143187e326464787632c7e30a46538cad10724e7c2098ae715c2540c5498a131b8e02e43c6457d81c615f267dc11501b633eaac0d04320c2446a83fd39f20fe2b9a67ec8df0d9233f45af550f9252254461f492986ce104c9cf845f2a1d02e65bc8b3306ce117c1f283e3137e081488b84b3017224a2a81c33110e62adaa7bc86304921eb2a59c2530f5951066188bff1d622f22994c5e30b294b6664b8c3d22f22fd2959cc95187645e45f950e79b6224ac3d682f908a540966388d0117ad39be22f8e6e9fbb51bc6194f3b812a00642c581850dbd3a0689e86d91bf70be40d180748287050c50bc943069d25be77b8a1702424f52181c48d091e0c0c0db896e942f53dc01e8ef68f3316a4b40479598121d8c60542d588be4f120a1c14305aa328a24fcc9f17e6426461d444baade165216ac34f12a258fc0a182d5184a327c7c0970085ab37ec0a192832c7e0b54742844b11b2236c46e8c251946285c812444b8286328cb1f814305aa3a146fd9283069e127c46f88e30c5e112c1288799245e5bfc36d85e31139112e61289510c5a237cb05844b048a3f7224fcdfb250658fc0a182d51d0a20143ca88e51d023094812825106e60dd43d68f7f113a14e4190831b011e133c2c2886900de3cec24f86d89eff179c2f184cf01213a061a7963f02860b54742879511ca37ec4028e809d0b0254049889c8f2b050c6fd8805069e0b546ce8e850ec24a0c3ca92b29d0b51047428eab0d090b560a18ca31bf6050c94182d511b2236c46e8c25204a09443cc87ad0dae20dc2da9365077a3dfc7f14a1784a21eb43cc86d70b6a1b6450b9767245d409647b8ad1014a303250bc2510f5a1e6436b86d90b02578443482fd07491e663708d8b2a051e5637a975485ab37ec0a19283069e24fc4a89773142e1e6481281d505aa238c316862f184a023412287ad106e112c3ca95c10b6a3d9a3cad3150df60bf4ac0444b96062b9cbac42d583aa024c6fd928308ba050c47286d9184a1b8498a844b049e0dcc3d682d505ee1e52812cdfb069e254450b8799028637a481288e321ce0c7caef82450445439e31680132c1540966fd8805069e254450b8799250611740a1963f11ca11f418f83191d0214e4612844b04a20dcc1ba87ad011e133c2c2886900de3cec24f8f669d033a0437d87511e7656b404386de9d031b5c36c808725b2032c9ff95ac8f3337ec22e814311be1dcc3ba8c2508961e640ea95a30dbe1bdc2ca47998ee6238422e83670f32165437b956f2d3d1e6646f87990dbe2b840af8a132c11285e1a789510abb0254b00449f8dc21e52225cb03181a58e450b8ae7123a439c7094143869e3a044968dfb1d020d3c3b8963f093e205c2ae889308964f3492592830f5a4c4c671886f2c965e1c63b96350c5e050c1258ac688970d3c740892d069e3a04449886f1bf61dc4b1f849f102e1574b2592832f0e112c812862d0c5e023492587ad0496050a925d24d10361becb8141438c5a18bc046889310de1dc43d682252626092441993150b121b5403a81ef12a224d447c845503be2b4456b81b31bca2af4068932902861d7c9f285ed0716303c5f0909917fd40963b888e52d620d7416b8857219a0bb410c825319c602340bf88fb0db22b44370978512a223ec56b8abd15a236a4b6791b3123220fc48e96f92c72492a225c951002a112a740c34f1bf6127c8128e8112a258f2812c7712506024ca3687a1249a215c37d81752d6243bc36d88e30c5e208cab9808c9d030d3c6fd87712c7e127c40b855d25063a0446d88dd204a20dc3d0924d0df61b64af081a3074a23e44a89756a04b1dc43d6882d105e51b42c4859105da4184a594e81869e37ec3b8963f093e205c2ae9283127e254422e976f1d0237a441b87a10df643bc812958f11c618bc91786db11f2208c56882231b5229d49cf8ac8ab1f43bc47286d906ba032c820969aa04b23e45688adb1b52))) (q (q (ReplayFast.packedGroup 6 0x2f32473c8e718290dee7e18c5880db02e467d88eb0d2225244ae891312b601b41e2970680db33ec31388eb0d2219fc03680b912924fc46528771287a2394063837b04321eac3d4855110ae4c549a55591894a0ad2abfd36704a20ad4158834704fd4efe2da87a69cf3185c73c536784964d9a95ec25128ae1eac27794ba99f7257467d95aea4f74af49df4ef384ce3bcc7574cfb817201b467d894912b63294b838771078a49eca2b86a711ba3732aadc36118d20a245ef4cfb92b6252403693d7185a310c64e8cfb18f13f363d48dfd844a3b0267dcc1501724f943588c690c161dc4b1c828928da236c7458905195648a49188bdf19f637f441b87a70f520914127931500ea50bc36c81f92c063f44aaf8fcc9bfb58e4bac93a512522b9c5708aed01c626fc509897f0ed637f41f1546da4522f7c3558c50a7af252465253bf8ee2212c8aac7a70f52580c8aa527b8ee249ea95ec77110961e9c3d49603049e0914a1752b9ac061e9a144c0e1247a0a249d25283849634ba93dc25128ae487c69788e310ae597292ed60323135b0c9898832a0ff0f1c35650758aba24fa6fed4050605201e1e786ac80db56bc4ae89490a76324c036862711d61a4433f810912b62524655883918864e7c1b38dfd15cd01b64ae959100da14ee4a48c2c80db41d44ad853b100e2c9c5b68bad192e30e46378c4d1072182c2708f63273e1bbc3768ae71526297c86d878d0c82234c3b28767273e2b84509841308be24a41f180b100d9201e29d895b1292201a29dc53b0d4e256c05c89492e0e013481983cf1cee244a819c755206615d273bc8db0dae1b6422b955f0d4e01347e2875d0ae914ee4ad853b192e30e46378bd51072104c48d8ae7141637ee1b38e768a7714ec4a48c788a771d8c353907512b602e429d8949120a41fc6bb97068a771a9c83a895b0172252483f89130172236c46e8dfb0db21b7c3aa84570ad613142ef853aa0ff182c9f289bf15ce5d6441c8caaa0eb2524634503f839e07fa819c573097a49ea75fd255199d37f65058e749bf704041d083a32ade37ea687c2f900e9040605f81a1020131461e7891295fb0d7446a8d0f0741050e22381af28ed02e60a189530171158619c8de6828756b464e80b91292050a225cafd2655050e05c8143100637f20a1c0b90286112c37a8eb70ac249bc6c881cd23112dde22f965e8897050c05c86210dea2c648c4918b228d050ead6814286830044544414381722ddc406844b0682050c05c8ebf19624f9481f8c51206540fe6498763107231a462b89a309c246d2628cc7318c63234628876309c241d4aad81fd0bda49ba75fc8eb0c4e1b6436b80872c212dde1a08143196230b46558c9317f62ddc60a444b8896050c1a086e101722034a1e895d19261d8c75f8cb0a06730b44038c929e771aac3ab81569e130254b684ef78ec6324a75fcc2d20262b9c5498acd06c2268c4df4acda7ae3022546d77d17b924262df886c920f315c7b18c7888970d04370844b1829239e6348c7914c62f7a225ccb1185a324cb6c8bfa868302e41a0844b25062c622b4c775207d112ead680b908960d040a18ef701720f144068621028615a48c59685017a1b5c278886d0caa51322b4c0b9101a57341e28621028654fc2b488e715861dfc1b990410486566448386570dfa519ca5793652dc25a74b16845891cf59ac1ba80f52bca519a2b4cb311e7614e2225c3410172050c409890908963bdc473862120822c6426880bd09ee13b42b4883710da0bf417d92691d7e2b345448a85151a29d43b1878d02220d9c13392bd151d24261a080b90286242477bc781017a2c62484c1431026188405c8ef7017a13dc276886d05fa0bec75f8ac306e6410448493649def02e458cc6210dea252e34e8656868356b41a04555802657c21a0cca501720d0440092830286252c3b888eb0c4e4974abf965b11ca1a64a998e430aa9252e05c81430682200c400928312962c6442b924d262a43bc5a7904d29760f04b234da386e64efa5a7c3c70d5603dc0fc9558929702e43b888031002014c94188db11ba2424483957f2572591c3d6824b285e163c2c4894b00ea024c0478da301e205e49bc8127019d2c663b887ad2b3a094c125942f0b1e252caef8f09011d252e450946c868341fc1a0844b817223ac225880d12164972225c627017223ac0a188130d2a3bdc7858afb160a149429088e5129624344b7877f089640ca4b7d6e5169d0d0605c8341101a50f483f435b89c2315a1a0c14320fe32944098627017223ac34a867b0a42149457d8ef7163241044728b0512de09ecb72882510560d0423f832906b6571617982f5074941fe05c907f2b5f252465855ad929202e283fc0b920fe56464a48c92a0ff02e44a4907ea8eb0cdc55b5075984e31ccad7959117b2399c83a8a68900f32ac41c8c6918ae201c621507f828630b405c907f101a1d8c655883918d2268c62b84e12b893a2e03880730b121bdcb588e8aa0ff02e44a4907e95373a4c54d8eaea0ff02e46fec143141b2574b83494780225da2404c83920fd201eaeb8f36828702e40a189471939050e05c947501721fec0a1894719261d8c616880718ae20245fd8c692cee50f44d18a0d2b5a3052506cc790a26268c6348c930ec62fec6fe8a0ca4d303ec1e386a524d15736475868b24b9) (ReplayFast.packedGroup 6 0x5df62b884c327915de612787aeaeef06b408357738c4e19ec33f84c52ed347fc36f425d85f20972bb3c6270cf6021c36b576186360acabaec2fd08b55d6e17e8d1aaeaf16f42834ec98ee23b24ba086dca2df45bc48e573f8b1e57b436e5653ae7e594aba0c17b2499594e3b888550b12594caf69708ae7f2154a3c570f86d625aab81c18311be3d1cb7f86deae0303b408d80ceac7f00bc00995c32c7d5bfe2c493689a3721b44848d1aadf71cf4bbc56e390ba3e42b6cc0712db15b863d487ab0b7a4024b6cc06f10d15b463b88371049639eab67c06f04a634c2b66c3c72d3d594e3b888550b125b0cb848ec92ca615fc36f81832e295a8e40183c528ad5a7e1b8936926d60e8412980f700e95a6e42a9410a6c31dc442993612d2b1eb405e87a8973720d4af68b9aad0348b4168562f8a2e58bab3bc4652481597e0bd8408ac9736a49835647866222bab21d3cd28db11ecb1f4341868258fc4a3802fa8da0de40c1802eac7f06046ba963e868311e4ae1847b002a0d02b1fc0930e7a556cbbc560988f211ec9e24c51901a3142aadc5910d8d51b644982cb2c121df42c88834a57b14242b542858efa0a1294cd6bb15cd48a61af93e0a44f1644166808c9cab045cb71480980da1c9c616806d0e4e489c40489531caa327277bc803243d395603687271caa1d84652895b2e0e0f144019157243e515c95e8051249a23745a74e5580da1c9c6348c790e2e256c65297070ee20d9c1e28803257a3952404c06d0e4e32744a9806d0e4e31e403687271dee48a4305806d0e4e256c6558c4319622024649527ba4aa246a914c06d0e4e31a2913c06d0e4e30528abc25126ce4422892d24311c9442615a82b1062e09fa85ac77122ad3a9e1b9808e941f3a5c5078dfa95fb35ec6d48a371d4e2bf280bcc33244e2faa3e1c7c305121c9c6574cf599ae3894579932b0cd209ac92042898f861c9c67a828918593f362d688d6851325741444ea991362f7a3fdc1fd0d564de2144c95305111ece85a8c9285131c9c64e86b10e2e1c9c1be876305121fec6348c79170232ac59d8bc1188632c462b84390f6629a46d48baa8ff7324c65287fb24f50a263b1872718d2234c3b0872912b61a9c63c8c431962324c20688012ab60a24a369229120a01343a7937899eb1f0c3938c9d0f861c9c61689530f861c9c38b895d19e939563058ea90a26315a67acc6918f2182c1b0837d196210644e089a713962b844fd84392eb220dc62b895b194a32ac41c8c9310021dc47e64aeb9caa2f7a55fce9717bd22c600880151161286e008801500262afa458c01315951f0e03687c312a232ba3e1c7c300da250c65747c380da1f0c65688b1187d26e627c8074916301b464c8c2918ea31943058b7917722ccc3588a1b194e1ecc07186ef15d62eaa3d9c76b0ed2182c67a8841066e465c5738ae915c229ac55e8a130f6619b433489b90baa172445849b9838e1c7c5408a87137225d489284612c091ece3d98b8a99eb33d4376901699eb10341b0860b1c922b9c5708a5f14d6284c67a896b137627b453d912502de070c3355017881a0d8430588d712e6262c4fd89ff137a27ac4b28a131c4a2b9c53d912522124c14b214a1b80da58fa4d2c6a90c0a405a46bc98b253225923e1c06d187e01b46328c29195a0d8463a860b146e29a44d28aa111ae286c4d38ae1081a32645bc8bb916661ac448d8db9175616b4b2392cf12e6262c4de89eb2c96590c28c85d5260a1f0c89295f1041629eab21c40d123636e42d683612c86070cb2ec4632c09592e1b0860b146e29a446b8a1b21ae449422f9604ac8f01b4b1f8ca6ac871c7c5408a87131a25d42309132ac7f2534657563981c618fab1ac83d046e34da9add19726b54b161af92c4910f18a444349b586f226d2a6dc8f129b540b6223902c99cf0ddc673552587865492a5ac60d296952b69a694acaacb0ed408b81152ac9500699b940093df20f44f740d9a1ea03628c3d337230d468605191a09ea300547a8500da01a01d29fcc18327f15566a8c969492771dc449d4f8da66e3e32578d33715e140ce3a89032910f14bc44349b591c226d2545c371151554864789520a9b74f54a6d4ced859a33b2a67c1af299d1ab63569558a7db208c9f6545384ce514a816c06f2059339e1668ce6a4430dc491042698ed609a292fc01524bd492e394924a999357b4664449980e61262ad1c1dd2b4558464759610aba30ddcae8552b803654aaa92c61f2a4950ee00d943aa863004ca1853a586c24e92b16c35f1ce92bee4718afaac571a7cb66560b80de5d0276bc61f1dad5826449975aac030d2cb9f48bd917a341aafbc17b2df557c61b096a2abcb1a1cb154aff95fe43baaccc3732b31419e4779066a95b0bf4a564ccb91e2332aa05c61f2815504e3b79412aa3f198ca8f541b91da506a6a3c8f11a8d41463bf9050a9ef1dd4a7b555191be5bfa339c5e50ce553e63969550a9870dcca61541f812e507a9b8c65526e1477e3b791de87eb0fd4b87493d927a53e2a0ec37128394c6e25f931aa69b0bf49a655d7931a262c660826912c9573608b90d6ab5f027c0508494ab5b214c879426990e609a43de559d90e23302a1ec76319754fc60588a7a9fbb3f7461f534b8ee2214c3d3925da4ba1ea2036c95300d93f0e46f862d1a5d33ee62c8c311bf6)) (q (ReplayFast.packedGroup 6 0x5b64bae4cc9999213bc04855bd90021a9c39481812d5204940ef87570eba40dca8c84f92b7356f42b54acdab42553c3928accab431ca4bd5531992a6041c40086a726325684adc80972cbe56c400c837903065d1c916840908b601c498a85952e4d56c66ce97a906ee0b1c20084092b6205ecbae87a8acbf025c3b882cb2cbe0c94bd397a91c070de470157a7af4e3ebabd4d0a109de023ab2fc2cb0ee23e3c1bc965eaf4f0ddcad895d0acbf0b2c3b89063106a428425f808eab7309f440086a712a65684aa787252d522ebc566c58f159a1bec9c09314975f3674bd395b9175e13bc27c87a52cbe02425d7c7ab21422c345d755b98f4e1ea42778b0d2b721002bd3d7a70f561e9cb6c88a8af4f13bc27c95b9012256c43d4965fa21621a2ad8cb0d2cbe22a2ad0c72903025eac0f996a90ea6367498a88892b4233f298cc8010d4e01341e7931901264de43a796a9025256c298cd4d504fe09147e493190569041e4ad8106ae4f0b1c1fb97270db95e969b483f1269a16d436d413386e23724200817b0306287c099574f91ba2364ba5c2cb1f1d5d060bd975ca0130bec804442f98ee319c6488c5518262fe42178bdcae2b4cb488e894729ba286c458842f22555b0617d825aaaeb4c54a584ec991b64d6436c4ea98126025c19090d108121004157817b115133d600d90a0901331a463c8ea918291fee68382c7057a52c4047410791ea041c144c28912ba2022083c95d020d0f361e687fa8d8b07ec0d94107820e1c5c67a86f90d8a3b22ab0c3712e8d1b1667a9315020e1bec36293ed994a4e063b882c5249a20ca67accf5020e1c5c4a98ec998d232c464e8c791346315c6558c931c9e4e0479b4cf5994a4fb446e88db11b2041c39487172ca63b24b0186d32f4a1174241831f0602573cba3924d08164da4a1581a9193a31a463c89a316762f046218c1519ea4b145ef4cf591b21aac482890102ae1eac0948225015a33d44fd8ec0a7db3294083872927da386c8a78ec906f2164456153ed8c5a18bc36886cf15863b0c3188d74a7d3014415a504d99fa1e9c2da80749eff0f340fe86ab02ad3d1e1af8e46820f25740834acda1de341c3b897152e821b6a083c953020e2b347a38ca511ba236c46c8f7f0dee4c54162904d0c62120cb2097a127da2d7a826c8dd11b259e49ac934d0d9a20ca7bfcd070dae560ca548f7f0026339c9af82f92ae93d1e4a98acd020e236446d88dd194a3d1c24195cf10ae4c7a7a3d6532d5259e4b468f19158635d40bd924d115245c278cc59121de4c549a69674959b041c4a98f19194a31a456688df11c618b43178ac3059a3d1c3188483106a33b436a97469e8f18bc31688df1aea418c36a886f2e2a20dc8264acd9962453c7bf837903065aa468388e508ba1b847a3970308165d3c06880cf021224745738a93141639845664f7f95861df42c890ef0dee141c5af8b311efe14e2826cc9d18f2315c9f48c929e3332943b88f190df64c5492696c12cea0b14b2093b90b1e1b342c8974b2d52023c4504f198ee2341c8778f19209a05ec36a924d2e29413678c88e32ca643bc27f8771020e1b6c2c786072f4a558424182cb2b9e577cba38223249a09140d4875f0d564132bd2c7711aea5a349168409104633ca78cd0ef1a0e1dc4ac186d929524ee470d83ff10ae3c62083c181020e236446d88dd0db21bdc98a9359194a5e86b2082c52b834d342034cfd8f560bec3d34107820e32923a9c1812f4e5462083c753012a024c45089532ab65eacbd095a319fa1bdc37d9315229e0b14561821327f24da408355a3aab6060468395c10db2568c91388e319da101abd0c9532f56556c3a98cb1012a024c45086ab233e1b8467e9315229e0b14561821327f203b420580d12e9d467e0e880952b82467c3af574f923a2b9c5498acd2c530d7c8b74753af4a5d3cbd48753209a060404a88032f421bdc98a824f1f8658a23a9c1812d5204940ef87532a321b6481b96030b0a238c2da808d0812085c9a857a9af4a594caad84ff2f524132bd6c3791c355eaeaad81812d5235d404657a9aab61dc44018d2f2dde091498a8d070119556e04980952ab55d3ebd2974f209a060404a88032f421d5c37b93151a42093c0928fc303be58a636f96290b2a1dcc3d557a18302546436c90372c06237c9df574f812a024c45081812ca65e840f781d1249a5d3c03a57a5812a1aac0f997a12f46014cbd296c703b20f1c0aa94cf020a341c37b8d20af4b1aac0f981812d52077c6ce97a511c648b498a90592f4f1d7c2d79036af4b1aacbd180530db21b7c47293b90df6580c1b88105214224340ae57a3879e40babd0c095012622840c087712ca6181c3af86fb262a493416296412e955e7e655979d9072324abcdc07100de21b2bccc32510695e5e62784e118c15e565958b7117622662bc9cb2316d22ea44cc57918b7e21a2bc7c041007a1a12a2ac27f05650e66313837111ca453c02081832e061ce4a2a8011019e0e64ba353b98eea4ee2ba3d747080d0fb633f867b023a14841f693b9208d584626684c92c215bfeb7f8830ac23189cb0886deaf1b0d24159514f86ee453abc2c063147a139abb9c6270cf619fcbb985252f095da6313867b0cfe021cbb452d9a5b2309a7d3c3c71f4d5e2e1e78fa6af0f3a34a6a5785a3fe4f8e36f93e30db1) (q (ReplayFast.packedGroup 6 0x88cbd2843b043510be0368953020e2b24166837711d22a143138d2308e20604203840b1e5a147c21797a528f24da2217c06d11d2348c0e881d908ba006c00b8289085e158460a8c931956310c9328bfa8d9336a47cd456199522fe46098c911882408c1af8560885f3f1444d428983a2076422e806d0512014c21786ab233e3c8c0aa442f901210ba28fc06d11d22b2469181d10c4e006c00b851f24961a9c8d487a90f4e1b2410a875f0aa21f82796c2cd06ee23a45648d230302101c0e8862700363b0c3ed87dd19da1b2429982151c6a1a9c78cc5510ebd2b26bd58f2c950b55ec083c1070c5a5c621e6c62d0c5e02345428a892bbe189c47180531e322b24b9983cd00e65c5412b90309e3320e4939833922562adc2058132820f01b478c87f50fd21fdc4a988e9020e4c7c9c8806f29465684082955b2b3e223c3e494eb118e3dfcb8a55a19a0e5cac008934d25ed567eaad886f111e44ac9e693c5002a447492f92730039556e5b5859116bd528eaad808d06f2565278cc95300da23a4a088107263e528c69196a91e324efc42b8591002a223c5af54a380da23a4a08955b29460232690c1831a42341a814c071205154662c79518aaf70ddcac6806caa33223476154ff812e025424154df8582101a690d7751a4152a6621909117f550ee316862f19b15046316862f277d348e56f8de91a461f729fcd74727f14fb6193889ea77f00fc02087e0a7271b5c36c818115be13140204cc78a5a331a9c8c3711a494c661bb958ca4530054009978ea44f436c627503786be30226c1cc6918ae30545fd8bdf1b06324a78cd6a92f564bdc00a801300823c62804c7e10fb60c9444f4f2da0c6223c0094f19a9fe488a73bc523287538863ee8277043a5624a344cc991d24404911821d2b112b7e3f090d10fb50a263fb88e90a662b7c1444baf8fd21dbc47496e10496336228fc76f0a66147c6974acd8bc6177c3ed4a958fba179c3f049b5936a23923aec4f92911147eac787e089931b6c7b385b1277d0a26299803f0fc101b64a4806c820f01cc37b94a880db041c391806d11d6189c463828906e223942648ca506e22394820970315850a26083872300da23ac31386910cfe231c6348c1505121494290851f19491b0e1bb93930802102417a959e8a3f0424313914f15865b94b5c8379030604749fc835f08ba5d1c1da840b14123794b2b4289994a041c391806d0c4e231c04386df030623ac3489767262a1b0c1448c690a12453c561961119c620d441b886f193a315c7108c928513189c39188c70d2223ac9dc828907da1484bb997ad00810a2631388eb0e46231c3489767010e1bec9f69314820f23d4144895d12b6147c0838ca512a62a543ae8acd26d221b4037972b20112b3637b85892a324e4431884831d860c7c561877d10691d761b8875d0efe1df456181832e061c94394954f0c620c7cb7f9746952b1dc4b29875d10ae4c54a0882cb10465464241475dab9e590454a96df09064c5431792272a31041e083851f06e21d740999369194a1bdc2c49391159a20dc64e8cab1886324c5fd8763153621bc8318ac321de0a14ba793ee959b16249c89479075e2b0a3aec51f194a594cb4641078a3e0dc408386a7101a37341e288d911b65a8c4a9875d194a0dc454a8acd064e0c64191831f055a20d4126858910d92b3624180950e52060445095a32f425ac254ad5cf2c82120c98a8a638e5252a23aec51f020e32941b886a71b9a2364b51880d11b65a34ad080730dee18042c494a92b065c2438b954f0b7a5d3c2b5886f0a12327463c89a31e5a324a28fc51f08ba254c3ae8a319962280e64e8cab188630545fd84230672099c225475d92a6041c28f845d0eba226e4048cb08ea71ca40e88752901331a463c8c43182a2f7c21192c484275d1c1098377011d1d76353804d079e5b1c24180970eb9147e1ed880912a62ebc40481070a3e254c634853d0d620a0464e8c7916762f046558c43192632c460a8bdf1072108c1af923d14c63d1c44d84e30dde28045018d03157a3764b1a92592af5147e28f8093012e20241ed810712a62ebc3aec6a7101a01341e792390eba4de228fc80907b6041c4a9851f101a2eba28fc107159a254c40486a7152a2264664954f0e4a17ecb54851f15860ddc51884030802525416093150ebd28c6ae38f6529be1d7c37089a3196248a460a451f8bf6147c71d8a3099931a9c04a872903025aa409281df0eae1d7436d90371ec256e254acacd12a65684aa787250b1e5aa454a8ac31f5e35d4ba091a8952b163c392810712a6202428f877d21de2cc478c86e10dee4c5426896792cea0d7441b8a951886305421188e6952b326c6488a8d0ec62a52566c80907b6041c4a98acd175f588c6584acd8d4e203402683cf2066244ca6a8e772d7a09fa404c1070d4e20044a993191012013c56680970126597c91c87550e9a341cad84acd90124c644a9810710022b3413e95bd2a9e1c94b548bae90134c644a98107100233240498127101218bc1bc8183019e5ddcba3480990125d763b98775011d202604980971012023c13882452ba120262778cfd262a52c438b8c431962305421188089993041c98c895310022b34ade954f0e4a5aa4bd38cc92eba0914b6c97270f563f2427c910b00e95e9e3b9877501215d767b98cc8ae4f) (ReplayFast.packedGroup 6 0x5ecaf743f587ea252440c8727079a188437a8d910dae341c0c091fd1c7623b4560851f04e6225496a4fbf8ede13d49dc8fbf11c90fd639383cd11da188437a83f51b213efe1bc93be87eb1b5c68381811c760fd4566877b1e510fd647683f515813cce0f88f329f37108c88f4f7f84ea545a79dd49308013cb6291856a9e472c142ca93e300e24f62754c2750fbd388607a91fc9c3f0dc48f0843b05da101a701c93f03aa4f8c36f8db5898a40d2690c5330fb5345e44a907496a72d4c8fe4ced884658a266cc6a52f4533266628fbc972718845c94baf81a21b8432d4b938e7622442c78fa30dbe1df4b8b4ab18022005401d489b805e5bec558912b0306226a5a2c77128452bae10280b106050b5616a942c95935e1c8689760950b157423e8de926852976077865c936b2b8c5044911a31620c4473d18b0f3620d2454c3c52e45222644488d50915226e39d8db49113144c1338111247e39c2404c3751a491d4e44793408da314cc56f46cb91d24582363cd2f2142095403984fe8ac3223c41a455fa0d6309a28fc01b002614cc44b9052885f3a3402090f115810fde1e38b4487eb1dec1bb80132b86225c71043cd88f2506a1acc949043701b410d877719490b1e71e8012843725744ad821a858317942f487da8437254c10d810500da23a416088e30c5a189c3688359058e024c0ee84091aea087444f9260858f23a400982c70812348c19387f50a66414a1acc2c10c5e18b410d806d11d2577ca088cd916d62b1c046801d0fee1fa43fa886f09060f32160c06d263201b416087e90fee4e4410d810511d232941ac92f7111e0b2c41a86d30b225d6c10943598e524fbc00893c522564f0c9e6911d003a21bc92f9272862f5a0420442c180da086c08288e90e522b7c69182c1194a223c16588351c06164402042c18e524fbc00893be84bb0c6c18b87dc84b30c7419087dc8437041403688e9012e51ec2f285e90fb61fdc9618097012a238caf686d114b904164ae806d020a1ddc46f821b1a4247f210dc06d020a1dec3bc8095012e024424196a8820b256c4ae810482a331e460a8b9317bd04ce4449314820b0fd410d801b00da041412c8097012a254c0a887f70fd2157c3c0842f04ba0b049b4848302650b062c08e1e84bb01b40828095012e086c1fa842f12a609640a887e90f02006c2af87f50fee0ddc24183590582097411183f70db6177c2f1910085830ddc2008403058205ec36a8e1f00e90d661ac8fc8885f4c54241888882a30fd410d83770036005c036810504b2025c04a895311d22a545668273042a087424184091f921b2c0a88baf2e4e1ea20a8c78102a2140c1ac8e1f26d10d6620595c71946246c5738a9306b1054647486a70a4e17ec48993c90ebe054402743f5aaf6086a1acc42f18c1086e03681052bda09644a988e904361fa43c080bd198e26d210dc95300da0414af69391012e02544748a95159a1b5c36f86f7262a060c7e88091043614b426787db0bba09e447484d10dc2097c09488e507ea0d7465883590a0e093c3d4883712322b9c52f8a0b0a3e3a4463c451f9f7e31621acc6a70ae60a6c48942a599563a4c5fd428998d22bac63c4259aa32163c44694292bda521a082c95b0209041e1628851105d04164ae82890c4e04141bb801b020e01b415287f50a6609641ac91ab0126060444f8407043a44021acc377042a085c1ac910084b30a243138105003601b415287f50a66041c4a987e92b8e1fdc1bb8017081609648d58093113e33246308ca312362b9c549842f26d2244437b8752885f322c1ad92b684b3102c03682a50fea254c08387e92b8e0894651825912350a960828377020e01b447482a5085e46ac0498181113e101c10e87dc885f0ddc10a82170fba0d669f68400854b0a2403688e90c4e041400d8107201214cc3538913002e254c1ac82a526d210f41cb93570dee18048d595591ec215d2152d5c7081623a41bb82a504ba46ac049889f1c4211742b0891b15da25fca548caa854b0ddc1398163113e0c6c82a93ed054a3aa21acc6a70036005c4a9806d175e5c9c3d487a7049222a42a8931503521d7a144d57b020909665738a9318c2489c6454105820e01b4474943b0209086ea8288c6820b254c03688e9020e348466c81050fee1fa49c882590f02571c3fa821b085e328c1ac818107fe583428f86e10512246228fd4b10dae0bfc262931686b323a46908cd90fee1fa49c8825912a61e0436f86d9098a4c541ac82bd2cfa101210dc95300da4e4408387e92b8e1fd43fb840b085e086c68b442f9a4a01b210dc6e1085d0416083895300da23a4a08900927223484a828041272612f426285230dc21bec98a86c70dbe04140498d230a3e33f44ae89530f02571c03688e90fba0c6c98a82bd0df61b84a0893910436100417f835d044a0964aaf83f511ce32c448c8ae713fe51042118c0c87eb0f3c79d421b80da23a43ee886f01264e4420583f51152086c18d8ea9055a0f3c028451f857a4e4418b82752142571c3c0825905fe102c217cca3123a0a265738a9319165e5c95b421bab8e31846518cab18e23e4caed8f63189d041e03688e9020e005c00d842f0fea4c6431385330436004c4479222843701b4083842f2632189c3fa87e90fee254c56482cd06ee006c00b818108e2101c67687cb0512))))) (q (q (q (ReplayFast.packedGroup 6 0x5272708c0c50c421bd4393869b1b2246744a186d70f0237c47b080bd012a17ec2ef875f0ae625440cf81ff028e46fa6f8ceb7018933c61ba83a099931fac3b78cfc9727177c26293e2958b0f248134ac184964d42558c4792e8524ee23d8181245922f63b79362913732a46078419184d21ee2ab82ae8abf226c64d417f8a46133a065c7790ef6023a062c94d0dea0314393855f0172032c66489490c4222f40bf887a917b332439386210abe3a2c37a8cd31292032c4a18cad1b22057c8778c292236224c43d877120c220dca87487b9292032c3938943195a36440af8ca70abe30a464788392a1d05fe87786d70db216240ba817f00ea49345d18ac48abf032c6648949005e2e4c1a0d46d2235032e4a68cc90e4e1bd48778d91018a18841a080cb0abe02e443d86f50abe188466487270dae16248778cd31b225d5449d8893117924ee3108cc90dea334c39390ef12862524008801312a20b4a45ec77120c249343d281791d4e48ba2afccc90c421c9c36b858929565a3442b893a81970d0466487270dea43bc6c880c50c42157c05c80cb10f75ac40bf885717460232065c0c50e4e157c05c8cc906821dc431086f50dae334c4a180cb1126206c9e6942d22561ea447d822513fa2b42065c6210e4e1bd436b855f1b2257848df869f06824cfc06280b912863324669858921de18cc358887b019623dc5688ad715b236a46f28a491bb25dac45e8011002650b4895801d232e3b54b0a9396917b23dc5678e2519ae2b5c5508ad11b521dc4830883712a25d645858c19184e30745e38e45182d21ee6158c7717ba23dc5678cd712a22b022afc9490e4e33241a087710dea43bc3108cd31b220314a55802f117a0604b1f82c510ae4f549e38a1b14b2289c4178daf11f221bca6e8ad7159e144c5248aa11c4a466c7ca87c12c5e365c688887b0b923f6cb8d43418c42332437a8cd30e4e43bc4a18d91018a5ce41a08093036a51b4b58817f05ae02344a8820105861dfc47b8ad7159e29245508cd72ed62ac41be904106e6091c49682232ae60fd4417825f050220dc67895390ec63a1c0558def2ce608e42e989cd132e21cc189855e99e3315463b8df119212ac6393862119921bd466986d70b12181c6c88341039a1d7c34f90ef2d0a409244dcc971816308cb648c88868318843938cc90dea43bcb4280c52e721b5c2c48cd3068257fcb35916111ee00bcb1f968d15ae2b3c9e38a1b29ba4cb400e8a59144e11cc791960886831c9c31086f506824404664434192920314407973919921c9c37a90ef0c42334c4a183db295600bc7fa88bd2c7e226c1a082c51d1a4f1c50d8ab129ba497c52c8a27006200741af876311ee33c47438ad115ae2b3c88e82251bbe2a8466b82af1ea23bf417a82f709aa21bc4388e1108ba55928c2d0ef0dae1b642c481752002410a8b0c621220343bcb429754a19b094c8664ff58e4e3324a55802f17263fd4b215075906e487a5c9c8910b1e3b0c5c950258c424612804d3971daa20dc370882d21de1b642c490428197325c6058c231936032c9888fe3044a20dc41c90f319113fd637f885b2af13f4661c8c9b1252308a7e4d19724ce50121facc9707ea308a7e2c1ad164d332639380c50c421bd436b8087199223bcaf24cc992a225246648ca09f4730945958bb1193e512461d4cc9989e03144a68cc92bfe32545958bb118e2327c61d8bd711ee2b5c5678f239542335c7128e458a26044473391f51fea234446a861710e21efc6808e3b88ce3312664ce03018a32545958bb118e2313c64f8c0d187623ec211835f15a22b5c567911f1bca2a8466b8e2501a22bcc8df869f204a2f5c6cb811123e621c48fa8cc89c07250c6514d2daef637ecb988bf69a2f0d3412682b48e771cec6094ba38eea09243d44b279b6201d449582f90f51220620595d88e7b03ec1d34737974623da32cc3c328ad0fd65938bad1872512464d40cb9816106464d40c5819603141fa87370cb21bd47dd877711da188466986d91c8a075445f8d228cb3031406587371f760fd457f88ed0c425a1437a96871b221a1c0ec865887eb222c3bb8737079a3e8c68594da818b032c39b88ed0c425a1c6c895e5018a074c298852f1a5a010479195c31f41032e31080cb0dea1c9c6c88cd321de3eec0ea85331bd243c2065c3f511da188439380cb1a2e1cf437a89431bae1b5a39ec8810e79375e3b78acd1ec21e9cb6c904c9a2f1c9c1fa89491b22250c0af894d12a2571ca398ad111f225ee6568c29125230fa39ec94f0e7a23b449f8d1712f61de4691497b91da24fc23e8d17064614cc3ef473d91da025470145858ef21dec04640cb8dea1cf445f88ed0c421dbc47287ed0fce1c9c1fa89490dae1b640658e452eaa4b2432b893f02ea21bc4bd808d0b0a01d44a189510d3e03fc12987ad106e375c6538cad17ee30a4a718c3e9baf23dc5688ad71b522af46eb8cc799522fe47498c40958337ec620497b8036086499485b50f5922fe3cf80bc8e7b1c9c1fa88ed12921cf44a09289117e02f472286e1129e25ec650473d92920fd44a189511f051cee615960518810fd647683f50eee222c017873b1f463eec23d93c28e7723b439d873d27850fd64a683f48a3f1de4663801487eb23b4310872707ea1dbc9dc86f511da1884472837106f2585c36c92c90cae) (ReplayFast.packedGroup 6 0x25444a68e0302663e8a6ebc5f3115924ee1978996919349647c388ac8267380c0998c95018a3184638894d193e23dc5678e2519ae2b5c5508ad11b52254461d8bb116e22cac73683ad875a135e41f92c6875b36a45d5860b131e3bc499a88d30a2e0eb2264c117077104ce09988950e4e23b449f845d0b8602544a8894d018a380c3618c6116562dc45d88c9f18e230ec30588fb15a22b6c6bd8da912fe4a9426b86e111921dbca4784c9124a313a464c9152b8e246226bc8fb15a235ec44a872711da24fc22e8adb12fe4a945678cd71b52182c2e180952afa3ca48fe8201093e044408a84c9107e1bb426b8e4b260e4202264c8fb15b625fca028acf19ae26344e284c8913b46847a944c9ad4a127c08b81111d724e2224fd2cb1c5a0ee2099c94d0d861c9c099889d2bd211ec0c088c9127d04ce63880c51c0625344a886c32bd211ec0c08c610e4e5aa42c288ed127e21bc47d8ad115ae36a455e893b026613243f587ed0dc21d5c627849f2c42077c29f96269277254461d894d122a571c6eb86e1262a4c1c49d83711819375e0c087270db2238c7ce93dc91933b2446d88c882671c9c4768943129a13246eb81330dbd38a619c8263228a124a5c9ca371c520eca361c6c31941220647786270e4e1b645c987510cf51b0e361894312a225344408ca315623f365958bb127252ac63138d89184e5bac6d48a1515613e0e58b8b9d2de12ac63938c27247e30f2496c76f2a65220636188ef0c4e03144a18951129a024c3938479079a5aa47d0886f0ff614246518c6116562dc45d88c9f1876325447c8ad115ae35bc6d48de5157a1d8446987690ed62eac5c58f1d181a108c7248fcd19991fee47786270e4e358c9ff867a8d873284062894312a2253436187fb16362e8460e8c731866512463b47fb98c2328c47b8ad11af6370c5d89393193d1b0e63880c5129a25444a18f8318c21b0c496872710de1fec23c96a92eba220447d8acf1c4a4b8c5688d7b1b86335c56b8aa1157a379430583011c0632545d88c9f187630341af8af31f36434cb178fb71716036c4b58f672482266c41f92592335220678e95df049655423fdd2d511ee2b446d48ddf1eca571c65187fb110228123fdc35d06e22ec46458c3b181a3a1c3c684230afa447a361d41b08f21c9c49f88dd11b6250cb54894d0d860c7420087fb15624d3417e972110d12ac646c96948ff71c9cac78ab12ae91b0e23c8727127e23744a196a912a2025c8b08ab12aea4c5404787fb04961b0a558c2f915613bc6305946f0ed21dac7b380811de1506e701894d12863e0c39384792d52571c47b8ad11b52322c7b284790e4e24fc46e8e87044a458418e88810801458623c8727127e237446c8093012e5744047957515620af4af14f83928625444a68093012e1c9c47683cd112e506c1919161225e3e0a84ec4c50a6533ee62c8c1b06f6427467d5473939619b2a2dc85f119d4a8608f92a0a8530f0c1565229802248a27edc58f11b2236ca1488351fb6005c1675443a32e59849ad531986ce3edcb178e79263225941368469022a0eeaa20c8732e4950ee1b3943ca82f23ec1b3913515a14f8e10e8278a7870d9c1da811512da3d9c4de816f05b12e6e4768fbb11161ddc23d93c30b1e5464a148b9a95a72b4c47d4f67931e262c4b59319022a47da264c6d909921b6c7b388e3117e16d418b90b308114f760c0847b08054e4e61d944918494d4617682d0a68709449a0c3c3073d4cfe8d98dc3115e22b49538eb8a6530d7ca3752e3807200d49718b60a633265c4b2811526094c5ea0483e2a5ab00e401a94b716c14b0e068800ea56f13846c7528998a6138464752658032510a91fc367247d4986a0383b2a4bf36a450a923f88265362911c76f282d46c67b0904c875b4b2c1d687be87c3145c28c8e3b1a2219aa16cc40f091a0b641f0519f881e26328b0c0190ef21f9431684c527b944be3b79484a20314cc3f2504390e602aa804ce8d21e257a2217c011002610ba7e8c7770fee1d4a72ac60b15a22b3c51b8e250ed6458c72a90d6955f25ac5574f23a73e306a71dc61711aa38ecab24ea98ff23aa275bc4c30a0538461af911e818b25340624df18126025c4768fbb0eee348a696c8c5062a20ba669c179225d32f66148d2d187d2e4e5c986de92f70134157489b90ca3c1a2afc3d302ad06165c691b11711031639380c51b221a6c0c280bf237d061670886210e4e1bd436b8589129203148ce89431b22057c8778cd30abe3adc268818528da0234aee90411f7624b44a89043106e3f444bd856391f22b446ef93d3220106160c28f228abf38443938d91018a46744a186210dea334c877818512921a6c6f884d11e460234aee81cd1f761d7c2b187271286188470886f519a651b4062869b1b2207344a884550ebe17b44a4919d197a074cb5886d70b1243bca1b80d122864f940ad88f907a62b4456b8ddf1b52379455e855f201221bc40d8241065622cc44d96da9e473a34009804121e25a2a0c2c09311260614047877f1e454406a9c8c90997b329c6478cad107232f2804c77f21b220dc9e98c0918424024648506187ae12aa65ecc111852323c6568c99197a4f4a813d34d28b53fd66488df319353f6e04a858f27b93d461ea82ac830b024c01781849e4701c40378b5f10da1644b6b4ea7900a)) (q (ReplayFast.packedGroup 6 0x30fc37087511b72055c57380d114be3a22458c1b50826329c4378a45191e51d44584a45a49625de3b8921e916332646538bb916f22ccc64788391d0120961a0802f12a204cc3938fbb24a24f7c412862725d2378a412c0b5128600bc6148951187e32b44a68ca702660d9c22f888b0ff628ac9d18bf714120d043938fbb24a22bfc3bb911b18ea37ec5ed88250fba097c139932b28222dac60883752e01209605a8c750266250c01787271f762bfc656894d194e031463287f90fda314c2998c8f1ec643c43708273251d0d0605a8943005e30a41b38951187e117c65680c5129a329c09987270126224c49f87fb1bd20c645048a2b148a4e8c5fb83410172209406c81091ce9209664c8c29187e319463a87c31bf630445ed8cbd28522a141288043009a4a246a58c52868302d44a1802f1852254461f8cad129a329c09980c506ce117c44987fb14564e8c5fb8727127e2bfc0498de90602104c6328b7916661ddc6f88a972a2e573c3fc8c8f251220dc29989291236189c0af8ae715c21b645498a5f14261b843c9878d07c608244688765222e190c4f880b112e100be05a8133005e0d0223ec2530f5102d6099872712a202d404a809711221cec7ed847d25511fee36188df22691cee2c788910e4e3b0caf6931f0dbe5c34b8b4555802a155216cc33705ce22ba05ac0c5128625444a6813311620b6405a8c271952318c5da8b75165e325c61e96eb06ce2ac463988fb15a22b3c4978da9142a335c7128db922661bb477840b58d620314393894d12a2250c45880b50c4e0364582859102121cec6208c1706ce1fec9ea88931f4211744bb47fb91de189c39381d3024223e436c978f15a21b846d48ed51d9e2ffc2b48c368e771ac4062894d12a2250c45880b501b20424313873b0ff60d9c22f8e750d8628223fdc0c5129a25444a188b10d6202d406c81090e763e0c477862716162e4461188f915a22b5c5678adb1bbe36a45508cd712fe1fec1ae835f06d2135c5d588250772501413396ed1b8e386ca9c482591a611741d48e7d1f411fee3138727160a164408488ef076a0edc22e825f04ce3e845f18893104a20a4a16899d023e074c0908bc70db25e3c97087512daa4fec5fe473b9856127e47c83671cdd036647787271bc6358c347875121de14d205ac49f016a30cc60b8b9518622d545878c390c160d9c47b8ad1159e2b6c6d48a3719ae38948cb944309ae1da43b58965022a52dc06c93050ff502d67c180b506ce1cea05ac8fb15b625fc5678cd715a228545cd841308be3f247bd8e75125e0f8c1f2820b016a0c0a5cdcf830e772c2c5a88b91183a0eb4611449f993631dc6208c67177a2cdc5be8c2b0c1623dc22f836715a22b5c5678adb1af6285455e8aa119ae38944bf92a5267a0ed4136826b022e045492091631e3e388c92c962f278616ac2d6938285b304cc4a68951128622c43938fbb11161ddc22e82d9184e32a4a0b8c3c85b304cc24f894d12a2250c45882d90e4e3eec57f86271d16031466584ff11161cec60b8b9518622c3c617836711ee2b446d48a152886465c4f58b9b106e20e4bb78c369737305c0628c310e4e3eec57f845d11da5d6448c86e10db2057c0ea925107d637a418082b9222e43c41088ee1125a30da39dc6270eee23b47bc82d90e4e3eec22e877711161cec89a8d888e770314393862719960b647c18fbb15fe11743bb88ed12a22c2c5a88b91183223ec5688acf15b6377c6bd8da919ae25fc1d983b5280a097c08490f11bc61a4c3a88bc70db22eac970810b24a22ff4ae7892d106e3084728972d24e10b66393862719963eec57f845d0eee23b44a18951018a31046338c2b18aa0d9c47b8ad115ae2b3c56d8ddf142a292466b897f267a39d412f810921e2378c349875117ba1b64085815f24a20b64ae788370a1230ac5be8b37177a31041f2873b082224b46488e5109be49c224fc0c5026625444a1894d11621c9c7dd845d15fe2e6c3bb888b11da380c60b849f18613b263f6921e893f30cc3058367161e2d545ca8fdd11f62b445678da919ae510c835849f04be0454897927f186d380e3938fbb08ba1ddc44588ed018a380c46a836706be0dac1b493e518362c2c5a88b91183a23ec7368ad1159e2b6c4978d7b1b52335c4bf84d7093e26344c5898f022e04444e28965135a07a407284930c820ce426884db17c635fc6104e039c063b2458d8ba128923072764c7271f762bfc22e8777111623b430588fb15a22b5c5678adb157a335c712897f093e0ecc680811704be44d48d296a521e244bc9ed94030fba142429986690ff249647148be29c070314b794b9b8eee222c4768c771882319c5de8b7d1856182c1b388fb15a22b5c5678adb1af62af466b8e2512fe37ec99e8e75254a097c08b90f10fba142429986690ff22fe47148e230b924262458c727018a00bc5cd963f28da4f34458801527aa00449e393c514b2289c018801d0082358ca6e83ad9cda0eb2440c5ed1ea504ce0998ca08ff71edcaab83ba8d871c9c92f43ad91f62b3c7128cd715ae2a845688da9075904ce70186c3129a25440998c9f1f9a253464f80c518c2220447786270e4e060c0c092291d9232543fd85e70a56177c292804111f23e84b698c4f15a22b3c22e87511bbe335c33f8f370212322c730856918193b2629887fa8267) (ReplayFast.packedGroup 6 0x32c4b9688390f1a1e4c46887670eca08dc66f8640817b108c4ff8ec1044a0d7c1c480d11d022f7c29e8bc116763a2c63c861f0f62108c4ff8bdf23e60a041af838901a23b045058bc117022cec34e80bd190e469c3a286e1286a19744638d331c920b5c705810915c2258c2e18e611f7a269c233861919893a2e54f8a6b14163912740c80319b21a9446c88db0cb61ea4a1a8857194939d65d180749c6f097c7de4e33993a099c7de4e03846a20e490b4de393fe3d1c63440bd8c42196c38080bd249a329205ec9f70c42197445f865b28ce1b848ba8cb1017a1ea4616822504a632d66fb8c14817b188432e865b017a13d4a3387a905da2e8c17c974894fb14342888cc2913334dc4578bbf05be0a0cb7645f7a4fe211a2edcc1d125230ca2ebcacd0b2915be7ec9798892f31a44d1864088eb148c277856e8237238447184ce807b1aa401e804d1c6500f64ac8de30bae380c08f811d023632d4406834f0d5238dc0c383c9009a11d424b85f7068e0c8c1559601048601d401e84eb0b0e14842ed84ce8bef4f54242852508660dc420382c5059a01d401e84eb2041125e08f811d079218a401e824314fa480c242447588ea4f54292873f1cea2bec3148497293600f22ebcde30d5232d408d8e03100a3b5c08f811d10160f2402687810bae00f42fb82432baa457422b8a7d27aa254444c93489ceb1cfc78545d78d5238dc7018ed7023632d4406834f100a013400d85210c52176c2eb856d09d652bc03a824d2c0259f413f4e37879203dc0fb90108baf575426785af0bae165a2edce030c52148408f86a9009a236447084c324ca15b42ed8de92c021804a1f4de39c06047c08e86a9079201346f185f70a4215b430086a9079238dc80881f71ac538de1e480f7027a39d22fbd3fb007a090c53e93d50a4a15b42fb94af073d378e701811f023a046c35483c9009a378c09e81f71c6e4f546b184eb007a090c53e4e37812e38dc00d84eb04fe580403a4e37a7f6518a6f1ce031dae32d4402915d023e1aa41e4804d202203dc73a84eb2dca090c53e93d50e56378a701c6a9079238dc68680fb28ca07c432e9535025216ec7014e378d520f240268e3703fa4de21a7c02f069d38de65a880d0d5204241e4804d03e2404407b8e370a12254473ecc69195e52dc63c4e3783b239d471b96e509d618042b64e3783b239d40ed88050036378a6f8c60d0c1631aa6f1c6010ada38dc3af4cb582361aa41e4804d196a025408f81f12afe34346f1801b2795378e35483c9196a07c480880f7023e046c026809524724424126860100e932d635483c9196a07f48084cb582361aa41e4804d01f603b407b813d196a5b946f185710a4204a265ac01b04864d9c65a8013025214949e44de3adca13aca578075069637c208dc6a9079201343fc953d1cde046c9ea85271bc615cc2b880fb01da5b942ee84ef2efa37ac094411b8ff20f24026953d0d52046c0ec81f1011a404429180f70ae615c42db8e75a95e2dbc03a4e6f84ea0d1c1594e2795ce297caa04e0386ea494a6f8d455012e024c1a382b31bd212aa6f1c3c9009a40442b9857103ee16dc6b1d4af2a4601d26a5c019025134661b293b0997b1dbc3f587a6972308948c487610f212d56059819719b91ad607e86b50d4213ec7138e390496247a35ac0fd00de32f434e86b5074a092ca1a8b54923f188c48f4b558cc2196c27a891f8c4a2b0a35acb5517222f7c68c8c43197a1a7407e806f00e2102c0059369036236f46588c2d24623db446f86090c461894310836718f25a8c8618ac3190e34043f4824b1412283c3d48da9142a20dc1f286b5123d32f607e806f1979346607e806f0782417c65ec8e3297613d4a1a865e96ab236446e96a317362d541e0905e97372004350945096ab2d5458a4b9199b22d5602981ab81fa0f1c35281ab02b92c5662b8c4317be2fec47488eb193a430c63c88d111112c161338d1895ff18346434ab1879e3d7a542c67f023e48a2522c21b1ebe01b210dc3cb150a086c9188c43078a305463483cf17be30b420692c5148a31e2542c3c5182a31a41e78bdf01c20f2c6218c8712a632c421186e52c51291660a835f18862f7c63488eb043630b42068e4713f6335cb1681091bc527de3b88ca492670dc41d0936b01fa0bec03a430584060c1416f826f13ee0cea458c8e90ede1fa454a912e904b238c88347fb88460ce458a848c843f087c46e88e311c22a543ee888f1036451c00947c398524e94608473b926624d40ef47279e161a0439f8741018e00f49ea88931e711b0e448888b0a690d6e3b8924d0f5a094c125942f0b6601d21a0d76d29c904ce3b7900a81b306ec8a940c598d20d6c64940b9a512319205acca5005f25243938133005e025404b88910e763f6cadb893e805f031405a8c650e4e25344a88943194e30fc656802f1852104c06c88d911b6237447688ef1ed2326405c96f50f86182c608845f06ce1b0c5048cbd28ae323c3b1883924f5036605a8943195a00bc6148951187e04cc22f8367104a0d0431380d90d8604245048e748683253405a8943005e32b44a888252dea1c9c05c8341223630a41b38c3f08be0314632813318ea1f0c60888b1127e1fec57f925127be07445048dfb197a2f6c52286d9251e237c4718243073e4e740d68458948b31d44a18cad12a2))) (q (q (ReplayFast.packedGroup 6 0x2b2ca1893cd27f64f147ac911b11ee2b446d4833d1b5e53743098a271fc610947e3892f14b22464374898f13a2377c140896d95e228da19ed3fb278a3f1c7ac911b28624f3447b954f005e2e9c4978011002600544b68adb12fe2b3c66b8ad715422b44140804114b2289c0188e8d1086098441c898f13162634af489f521e24f1c3b1833d122e2b1c1b49762958f1d8c55589d1146a08e48578d69146e0dac4b284af09621efc3dd86b904da175443a433d891a0cf489b83090f7925b656d897f15a237946d48a59144e00c41af8a731dde108c666892f0dd20e1c999898f11af08bc8578a3686af0bdc1ab4881aa9e004c00a8011005e2e9c44086e52259220600a80110026220453a83672a9e00bc5d393fb1eb2446c86a860d1f8e2964513803111f62b445678d7b1b5228d451b8cd70c7a56ec35e86b90ec210bc25a906b0aee167c9e3820f0ec641f44a395e905ae214ca174881a7f64f147ac911b21aa553c0178ba70c1a0a0400a80130022289c01883db11020d7c1b583691c9623ec0688ad115b235ec6d48a351bb218f446b86bd0d722a240c684b109c24cd44b68965137626bc4c1816d01ca012c0f281bf0271220600a8881283a44ac7ac911b21aa553c0178ba70c1a004c0088e4b11f603445688acf1af636a4712863d11ae2a242708a1b19b62b1c21f95f3265a3a5ca0d4cdb8c1a1e1246bc015283a44ac128800f19b60e92440cf5922364fec9e288811dde4f32440d54f11022454aa783db27f64f147ac911b21aa00bc5d3860d1f8e0054009801114b2289c018944b21a623ec5688adb1dfe28d451b897f0d7212d43b58a730b3e518c46b50d58026005400890d528a1506ea0d94dca8c7392c0cb88fb15a235ec31e8acf19ae296451380310862262c1af932b21be28dc10784b512c94356aa7802f174e18347ac911b27f64f1400a80130022296451388f715a235ec6d48a35162218f45d58db91232247417485ab131626dc52692d10962411a7e3d54f005e2e9c9fd93c51eb2446c00a801300222964513803108ba50c49e688f715a235ec6d48a351f8e2b2c30686e5166a2eac77790d5123218f42058425225616ac6e4898b08ca119c0af899723ba173ca5a4fc7aa9e3f1ca2ad4dd27aa36ba7e3c015002600447e39451a8622b1aa25cf591a26446a7e3d3fb05aa4fec9e2845d08ca119ca2595e8862f005400980112256507418b818700de10f47e3544ba7f64f147ac911b2a9e23dc5678e2515a228d46f28da9005e2e9c3098013002a00440208a59144e00c474690f1278e35244cb94452256512c2058425084e37244c5815f0dd2168635f85a11231512e0088013002a3d6488d93fb278a553c0178ba711ee2b446d48de5288a44ac52c8a27123a3f8c37586e9106e262c73688450aaa251c3ff8976a88b29645138e4906be108c66686eb0dd20e1c173898aa873389466b8d01022223541b58369248219b2a16c015002600441af83672256369c53a541b80260054008804127aa1a3ca7c8682a82f18144058572a81f35243098e4f0a263bb438d90baa7ff42ec3b49764a7f72544aa7497d92fa3bb24cfc7f3133d4f761af8eb09eb32524aa74b9b9eb21f02444c3b707720dac1b49676910310bc9e3456d910215b2217c015085d122e44488d109152cb65cd8b2ca7a3117499553cb81f207e40aa50398c0240e29e4c7090cb54f0e3ef88f2a7671a6c384910ea76301bc1629444a72723649c4c857281d4de62f285252ed14d4e34785290d0542ee08a8d110f821efc43990baa6931a7c8834fb58e0e3ed29a3c8f10a524f24bbe801b098240d43f08ccb064a46da99ed33d06ce30aa33cc8f10cf2076c56f52e9a99212aa7bcc3731c8654147bc52e38ee231fa963d44b20c94aa6474876f211a4a3ea1c87e0a513013c2ba50ffa1d643fc08f94e8a4f7237446c83bd28ad49c646e88db01fa4d1a92fc8dd2b35494606880fb0c7e31a20d8d34d03621df42dd84bf2b2601d291fc62309ea197c9a687aca46f0ef4b91522d875e4d4a914cba51e7b00bc5e045f79b5235ec3068b35123218f417481970b56262c4b98063135e28f455492291e7a03941c085f7146d3cf600280b31e7948a66bd860d0c7a16ac2708846a3fb001405894b523ba411e2e7857a86b7187c694856911ca3c7482384f506b620928f1c8bf1631467e34e91bea2c332940178c7ea2bb10448cf4db5985a0d646434d21a16e21e4a10882c8b0b4ecc53440cb9b6a032c5668d2081971dec2c280cb012251a28a9c6211a490cb619684929347268c0178f96a28b101c20081d50c6144d622e840124613e5e7cb8df118b142068359649077141ee7e78c6aa0432c443208fdd98aa1384648437b86f60ee2507cc4318f2268c5ef8a0f18593f6e3728c609f2f37c47cb4fcd98821b9461845db8bb631da7d1d07b20d53e8639786910cfd382e79b8e0b012a2a62288c2670a2221c43e04f9da74a5c145b94f7ba45a4f442014f7983b619ea794cc43182a2edc658425b8c3e1a0433d81db1e5103fe038807301fe005c12d4f6986ee537a79cd6b700e93cde345861f11d6478c6994f299532048c32d80190e22140252ec6a50c4a2972778d237190d337e66f964e813720ec04d4cdf92b6337a740c95d1885337e29e80c518d2324c52f8a9317822e0459d8cab12a6) (ReplayFast.packedGroup 6 0xd3462187f310f21ddc5e08b81167601c48278c87052a236c4789007105a31e464985b10b06184c32b855511f631a40f98ad10dca392c5ef8d7b1b52493c66d80df016655041b4925a852b0d243f988790eee3f1c3ed8273052e20b42d88587159a15d42aa8533039e53b433f412186920d3443c8777089601d40908ff90aa904861a688790eee112c8278c8700ea1fcc04a8121133e1f7428488f1105a31e42d885870c2614cc7bd92cb009a48ca090c34d10f21ddc225904f190e01d41a4832b188632c43f9825f04e60a541478297140e20b461685b10b0e00fc0be837914de1f6c01f809511f62b446bd8f7b29da46dc090867f019e1a1c06887d89ef7142463c85330c2615d43549233259529be12f8cb111e231e447d8ad1159e35ec6f28cd7225a0e8c06880f50fb32c44634444b869a0cac6218cb10fe621e43bb807114de02547bd8173105e20b4166906504be0a5414787d9216e236c9b5899d182a321c98d835f0846112c22e93591dde550c8a6c6e518d141963f988790eee267c3ee88db22553dee1a6832b188630b49188367082641945038a2b04be28548a6915a94df0cac6218cb11ef629bc6164f7b8692155480d8c87090601c46588c430fe621e43bb90631a4220b446d88dd284216344cf803f052a0a3c0bb936b21924d647bd8c15286e486663491e78dca3bba8d1cad3196144b660a8f291f7a0344084811102a62f7a503d065140e3e8a3ecc7d92259456e3f988790eee267c3ee88db225620d2896c77728425044895c99d284144760fe911c93df066c4f7511d8d522b1288dcc6921bb1b9464350c598ca1b946415049910a220c2aa50159b6e163c39a86270dae0694446877720362c8480a8cd51211403e2939048a01316947a94fc78eee479a7a8cc23187237ec5ea497b92f63d421aac2eb06a93d3e64b90c517e9130e261801b00e616f4a174e8d81fa01d26eac69b221d36761b388ad115e17bc7ea9557259a33025d3c6a9009a505a5aac1091b5d2b2e07d8ac78d3e4f22557c60d27c12a9e4b390f5095e1902544cfd9106919661e1804d100a094432c936722ae38d446e837509de4efa53ac02f14ea20bc416942500e6508253ac02f10aa215ca10942510692966017831f2b9e20d442a9420944f519cba84a1b91c613d4a8549f5806a00dc7de4947900a37e2490c9e514923a8c807854a8beb200459684fb26ae15d43aa915b0cc2237c7a745cf914e125218bc67f0d2a3aaa16ac7a50cc1007632b865b0b7a1f8a00ac371030e5d1c2418dc88023004c00a8011008200749e38e8d2a9e43c4017845d062e0b522aad54f002600540088041003a40249e342d389ae263201dc0450be9007600e954e80631a6c91d401d9eb2446c9ea8015002600440178ba711fa2b4400e86130c1a53746d78aca803b3d6488d8d41002a004c00882d315121d8c4a193cd146e377c01d911d144e00c44f28aa1003a35846e3876304ce3abc1b58369260637bc2e984af155e21d200ec015002600441698a890ec600bc5d38943279a28dc6ef803b223a44c46d48d7b14b2289c018822504521554565801d002a0044009836714ea0d7c895835d005e50b4219932e8aab1b9458894bf0c7a136c3c58b5512410b4e0098015002244b47ac911b00764474009801500220b4c56588f7159e335c5688a351b5235ec0178ba70c1a296451380310dca2c4459a89191dfe065c17485ab131a155453a826720d60f74aab94b50b9e1af22aac013002a00441698acb005e2e9c7ac911b0076447447b8ad11b522cd46bd8b11032e1b9448c82e9144e29643068eff0b56264c553898b149a26dc4c78a3b15ae2a8451a878307b64b4425884e7108e14442bd42d392864f344a8801d85a600ec7ac8015278a0074205855508460894895941d28fd155601d911d04ce3d6488d88f715ae27941438339129a155200ec03b223a3d6488d88f715b625fc5678e2515a236a40178ba7002a004c0088a59144e00c49ea8dad12361ba43758daf129a537400e8d491102210484888732432262a169c0150022004c53a8f59223623dc0178ba70076447452c8a2700624f541698acf19ae099c835846908d60d9c7128d492c3a2d8a440cacf19ae099c56b8aa10f7a234c1db83b3038a1da43e0918d1c4a27946cb8111022a49044b291a3060d0cf66bd90dd146d00ee009801500220104746954f067a251c3ff803b278d1ffe476842e80773d6488d88fb0076004c00a801111022b2ca2a954e85a736bca6e403b959e335c01d8fc727f64f14995826d1c4a2b446f28da92a9e00540098011005e2e9c52c803115e635244cb9445225900ee009801500222204565833d128e553c0178ba71eb2446c89582510076236446e88ed11de4e849e394dd265a184c088897d1baa286a01dc013002a0044aa7912d1d1a004c00a801100820cf44a3842f278e44ac12888811596553c9fd93c51eb2446c52c8a27122a23dc56b8acf1542335c712803b0ffe201400e82d3143650749d0932d1c8a5374a3e93b71c36367201dcadb12fe2b3c66b833d128e44ac1288013002a00444408acb1f8e553c9fd93c514b200ec51393d51d1a0ac415783c306564cb424981e51b5e5374088943904da0ee2217c7ed0ede1f8219ec33d2a9e10bc3b193c6867b553c0178ba727aa004c00a80111102)) (q (ReplayFast.packedGroup 6 0xe7a461c2fb04860a4c436808d11b616d42674285851e03b4016803d12b2180c92697570eee0ef441b881b1116223c2aa828511b62374267839f04860232142c777077a0a141cf88e30236596a142c0ed007a1ddc1128243072a023447282850c122574473467788e21002151c88d0543223c2aa428f83fa0ef44ac86031ac616d41d38225249a51344849477005a00f4bab8777106e230c1a382a3051e0a843ee87e1152a054c0ae888b0aaa416433b91e914c73e5c473c7cd11cd230e1de8cf111850a4e3ed82930fc9281e6538c8f218a3d24629499f8dca31aa461c3bd095658c401e88c307410c7ea12831f128b11c42aa48e7995a31546488c6711ee345486d48c3811a1ddc1b880cd02365094a8288351f2e222c4ae87d199621f366578c8718d20314973460380e201bc22380f72aaa21b214cc27505323ccc2aa44a591e2238c1b995050d011286317862d0119058e0ee8f6a811f1dbca2b402d805a0244047894510b23292047c02d012216f42df87cd1afe0ef441b808f0816180c13982430ef64e8411187d10f0220740b188db0fba1fe402884a50555058e0b184a08fa31fcc1a882ac8f9b03d4312865e8c07023c205802d012216f46bf85b5077a02343bc862302fe180c07d839d00a21f343e887f325011f4641b8781094333e425047cd877a1fdcac844a1995e112e47b8ad11b520eee48d8cb0811f00b404885bd0b6a0ef41d0839f01ea090c04687790c46133c1dd87cd11c90236046808e877700b43bc86231a4a00b431180910b7a35fc1de92490b6a1de40bf85bf074203d41cf8243099e54140288e6f0a5a15544af878119f2142447290ed195e2f7c6438c790222184c9654091877a417ca578f38805b0ef447088dd06e60dd401693bf0896256404884f50b7a491c6b180fb072a1282048c959005a112c46e837506e623849df88e3077a35fc3c08351012216d42df817f0cbe03ec1ca93e881232564016844b1afe1e0492388dd06ea0dcc47093bf077a358c03a80fb1a2e014429188b70fb500b604889590ff21fb42de85010fe61e0499c8b7f005a1f2c07d80512c0102463f687f90fe60dd41b988dd11c623841dd80730b6a16fc32f80fb072a01444ac87810b5e046cb2d808f8122023c2aa45af8fda1fcc3c083bd0fa21f24155834726750eee3f687f3077625643c043bba95e1fdc3fc837506e60ef441b802d01fa03ec66a807500a20d2cb00825f04ea1f4401f811b0b1a15542d7895111c6195c343835d03ea12ac22e8caf11ee2b3c66b8c7917be04441dd45af8dc22544ae48ad11b520a5a225c02d072a0dcc46e88e301fa335407d80f50eee0ef49df84a1089601d41a582b500a2148c0bf881b0fb512862de84ed00ea014469f444b91ba1ddc3a988e300e616d499d84cf02fe1f5c02882b0805b1ddc22585af0c0623743a9802d28b21282301c3bd0742494c9a685bd0cbd16be46d88e30c4a188ca198243277d12861de944d2c8a494c4368879267500b622583bd289a1ddc4298cd5005a21647c48e31074e51dcb18893311c60dd498793130cbe13b425e88e70fc2223414790d103da06cc242c1d50955112e1de944d0b5e1284225894519aa00b442c8f89074e06cc49982a309560754242444b8b5e1fb43f983bd289a1ddc484886d089616f444687c70cbe155469488e30c4650cc121808c8b5f1fb43fc87f3077a51343bb8097111e09d42d7890910da16f432f88db0c46187c88045afa89a1ddc01688591f1238c4a3b88e30fca470c32f44a183ea0ef42aa888d0896335401684a11c62067cb188dc906ea4c3c2c6904a88971fb43f983bd289a1ddc484886d267616f4a19865f0486236c312862316d50a5e48c8cb0852b01c400592ba824316bc41640418fe621e465781210082213c30188ce808332bc4ab812119621fcc3bb8295261a3f1c139844b106e0a5c5698040852f32c4a08891f190e06a60338c688083257c621895719621fcc7e3825f02421ddc9868273089620dc4668c2d10a2400443c87db1186155424195830a5a01040bb837903520a5a461d12b118523367d19173273d230e2f581ef04e61ddc41a82cf02e60a5a2f5c1750db9112e43c8777119e1d543a685ff0aaa112ca08918488971ddc6904295995e255c65887f310f21ddc46d88f1052a1d543a68759118617fc302882f105a23ec5688d7b0896461487796a10db257dc2aa82bf00e9112e643931b216a195c63480c50dca550214ac8db195e255c090895f188632c43f98879119e20dc800885111f62b446d49257273e30b414a817303de298c14bc8fb15a236a46588c871fc6333448c840b182a1b940d980fd18d10a564ab8cb1195e048443c87f3119e20dc4af8c4311b623c442888fb15a236a49cf8c2d24ae37943bb82950aaa09d44cf82cb0ac25084262900d0a6630544bd835f08463ea214acc43012e120c800884b106e23c463c88dd11b632c443c877711f62b445678da91c4a495c9cf9583185a321c7c786131fc6333448c88230816305437292bb080631a455f81a1286e1c5c29685ea835332c40d4819f0806509c616412192be310c4ab8cb10fe61ddc46688c5069a0d24090874f0eae1d6c14a807503de07e40d4819f0aaa120c5ef8a91203631e46438613022223ec9658acf0a12335c85b8d9f11ba100c61642958692) (q (ReplayFast.packedGroup 6 0x28046588ff90dfe45d47e2913c94031dc43d48225077630b45008bdf1bee1b8432d80f901de2b0a500cc2d08321dc43d48225017a2fec1dd86a118ae0d841c38a0113ca219e4ad895d19562e3c62140bd87761dc431980bd0f4e1ea427e84f5049e091403a808d01e638c432d40bd87761a8462b8c2d0f0620dc3d9884b10ae32c46559397017a2b9a350c6a1168902f650589ff1962219c4748c9d017a3a02433ccb119b2219c34e902e90cf30b420c836106fa0f2c1c4923101a20544a1a8f6c877730b43b888db0c3e247c63c886719b209145ef95ad0f521eac65888370c8e10641dd891315ce0f2c5058dfb1885219e616862106fa219c6588ff9109632ac41b8bfb12ba3c946214ff98ee21e9c3d49189161a26d698d85e3105d219e3b888532b5a1e9c8c48b0d2636178c433449b86fa241464989b51f52188448f8ff909361ecc658449b86fa24147d48621123e3fe450d869d09353fe616687710f4e1a2c98d91a89437310c2118837109649346558ccd15da25fca54845d1f5e068c6ba49b586fa24146498cd907962f7c4da914f1c360de4046869d143526d6621877111c6187c48f8c79059a091408895ad0f52088c658883704be108c4da8fbc9f531dc48a78e1b21420de427a808c81d304e409d80af01d133d654a87e1211e57e467a4f7b8036005cac787cb0f5121f643e887f0aa93de64ce91469eeb128c09949ef91f62b446f28d7b01c220f47ba8d8f1c1a23544f74f7581c24bec3c58d19071a066c92d4f6ba392246279cc8712d2e22b2799c7630ece09ba152c8a3054a2fec2e58f5285a728b4573940517560b4a26cc96709b22632753c371080d39d61af8ef08d17237c18bc82f0bc620ca0b1c88d203d005673a8371002a058c3bb8d250c3e128c53782cd02023ccc1d040159cea23ac1b8809705965d1c200832723fe00541d283a10906453c472831704ae0a643be868b00e641a41ac85928907237c3148627073320bc41a85b50b250c5e04b8371229e2394340825705321df41cc80730b2641a200ac3712e8e0b2c20091ff08f2024c05f81a1020200543918d3282c70dc40b1839f0742287c200840703aa3a9c2aa41639cea23ac1b88f33143e0b341d284a311ca1df404696e5017e100c241855503ba0c5c0b1448391d60254241873f121e19fa799c8eb0802101c69f81d523fe155439f8891121e19fc34188df0bbe20d2753c8eb017e068408081870d161cd48024e7591d60dc481884330782287c1d084010cee101c2378555017e068408091ff030e187c3458681202a4de2251c62b0c52023224dc9130936128c7d74e6f8d4a0f1c07d81589c631c2c6344ac38cae441c27e924d1cea2b0a6c9c90f0435083610687630dc61b9c44c925b1b261e4244cd635107a22626c9c20d06be5bb2034c37900d134fe203840103aa120a690c47b08f2155268ac7410aa9341e20195fd034a01d2682c69d068e196c8838cf781e60232678d0ef1a0e023266dc06d1886321c5ef8423166a378c5734b6b80e240a497a840295bf32746218bfb22f230b2564c76f1c6a1ea42de936480571834588863d124a037c06a802a951318b46c94a6f859a5d32531c7692155281e111840104be4f42461d4d501262b223e8c6250c46023446f87cd89f63a9a33cc52309da15aa194c55504ee526444783288c071cbc8fd45af8ef609dc82a87dc8a3f1de429784a5acfe1cac1f4d5670cf259fa1a3d43529a10c7e0e7875e85b71ea43d3825309fa01d2158c0fd0e16196a142c8f10ede04cc6948284853f1dbc3f5828e85330bec12b428f85822b7a047c7ed011d0a167bc84a48237238c99040cd8eee222c54490f08173257401f94af0b6a10cc9a6840b005a00f44ac8603249a20dc08d80cd0171053699b8b22817320dc0a6828505320a3c48d96a715ce182452f89790c8223dc05c4299995a32447ee8a6f11ee23446824285906e0534068828f195a315464888f715a2377c142428f906e053448d8ae7152625e447b8c8f18a60a1686d82252865046e21994af0b36102c01e837d0502046c011814d050a23dc5688ad71bbe36a450a8abd12362ef45be8ca918aa32446428fdd1856394486d860d2dd2234c3b287672dda0b6c16f83e307d222bc45a816902d60c4c2f78cc2850b32b4641860d140d046e205803d023605343068c831fc6321208dc11b14de3f8c632414d98ca3f8c633403f877a0a3c076803f011a0dcca4d403f807e0a3c016803d12b2180c92697570eee20dc29784c7098a053417d8395121233e41428cf711d220d414c91472d4e0b2c28f4299844a298a142c7770fa623920a6c03f0a5a1314263852f051e2564301924d007a00b41de88e7050a222c44787c90fae155415882ad029a0d2c6bb8909228e3e5c3e84285877a239c01f828f0eee0a143ee8299073d046e08d8a6e85331314296801b0eee25641de8371106a2c84825831f0b5e0d1caa54285807e131400d827526fe0dc4825411b940e23dc6c78ad11af62c445b5403f851e03b4016803d12b2180c92697570eee0ef4142888d1186239c3f28273007e163408d839e850b0a3c07680d1005a00f44ac8603249a5d5c3bb83bd050a230c47387db0fca1fdc13a8273053e00fc14c85552d8e2cc423b86931f2e1f345374b6b9eea31ea537ccad18ce3f746c748e791ba) (ReplayFast.packedGroup 6 0x15820d2c0cf10ae4c5492687710c42560c10985eb034a004a109c857262a1884ac1924d2c564674067801b0ee22674411881b002609dc10986572a7e40943438673225e1f7c46e87a10445084e3b888bf0f4a087c11140cf90ae4c54082924d0ee2084c310919d2c56560c1e0808d02f203cc36e8d912592469c4ce88bf0da2411446e80ce878318842c884f5144d084e0658857262a041492687710426023431690ef0b224fbc38b87232d4e1b742b7888f02be068c1e08b31117e1f7a1e0c10510ae1dc42c88561005e214c42588550a120f0465788370afe096446e88fb1aae50fc22a457f906e1e8447b83a71aae0efc22ac5db0206356c63343c1820a1dc42c88561005e214c65793e5056e286447d421390ae4c54317924d02f21b64065802f10a620dc657802f0e461c5c0bc88f915a236a4658891b0816355c0fc90188287040c63341258a1232bc6348c790207182c78940cb90ae4c54082924d10a61dc406580170c5e05e436c8d0500da23a440488e5018225743a784550365032e42b93150ee2032c046862d21de16449f78d0500da23a43f482590ac1032e082802f249a215408180cb06e6092c9b283c7078211fc092806d01fa467a092c24b06e61dc44748d250fd216bc7cf86210afe3f0c0928e2f03de077a081c857262a041492688550ee21f8c0ba919f00da23a43f4821f11ca1b54109888d294a2a52065c857262a49343b8810311b61884313806d0fd215fc36d858f1036032c78d908d02861a9c10a80131c6a07bc78c457f8e521c9436782139eb20696a4c85608207215c98a924d0dba1b64ac1899d10361c8c2aa814300da58ac081919e8287006c13b88b08207041401781030d3a478c05ec0bd1829041642b924d02f6050c08283590c42519cb15919f1a0a03cc9938a6e820b041438b8143249a05ec01788570ee21c8c98a87290e4a155416581a50d9e164440d837904263e3ca15840b1bd232bc60a8c790bca02340678109024e3a842bf8c688bcb4ebcae8457f8d3e46fa0d2c1a52bbe1b720d2cd7529e63b0a082d24d02f60694537802f10a6212c42b95b3020a2154a498960834b49340bd8a8906f2215c67881a5011a4d340d7862f27f1050e926817b10ae21549b4924914de208c0a186df151218bc046414390ae492440e924d02f621549b48a6f06e25d1c01789e90aaa57b46db857f2e7e179470d8fa50286593493183c10f424f0a924c7712d365b7a2bfc771005e4b5c42a94ff2d19069667895ed0b1e1b7c0d2818300ea15fc046437986ee0de2796c4ef1e593b1e0fe86a90ebd38be2aa888d1c5d18d646889190c6a1e32066c77716420332737d4fd2a5d343e56b8acf11022a8466b8e2528a639c408b88d111a6586c7118fed1335297628484f1099d1a660168ec886eb21bc9f341cf8c461c447c4885b2d3a0b0c3458592835703ec1e386a500a606ac7638e6f039e297434c812924d20dd427e92491a1e0e8a34cc61f0d31297673783c70d4a3b1c0e78a5d2a3604a291dc0d119d92dfe8c58b7f263a20b2919cc81005e32aa2bcc57925a1337635e86b9031a12c466e522b8d5640ba08ec11d29991a661e3869926ee1d5c76341dd83ba348a908d0490fbd2ac63528ab08d971b2c6f5510791c20dcc88351e991d24d728e4c52f2069114e0d682f9073a114a8bac32304f9336e16688e311be336a315c95d0c55336e11187a10d1518ae315895b236d2dae08f872f0d051ece2aa811f0d0518ae4a987b3129230544a484a30c52187c66d869922ea1ec445184a317f632c46218ca52e0e380c1668c9314362dac345872f0c5545d68ba8949182a32c462b8c4319be48ac64947b399b647a43d991c8a3d3254c4ae91e923f7252460a51e9a3d225245fd51e992b646dc30f86270c52237c8e4894918d2321c6218cb10dca108c7018e4919262b9c3f48d2f13fe37f28e4c949193946de4a48caaa30b53fc2414e03999e108c7018ae6a2eb200c8954cdb92ba336a315c6270c56128c8ab94f31aea51747d74cdba2ea254c4a4861f18d2305466d8cb0a2eb1a444a4861f11d645d44898d9307a145d63fb86091292187c3f48d82a0271b943fd4b6b8c4e18ac31484a311c6237c16691a9105e1a2c043859311420c9c5b586829ca732c46348bdf21ba404c5738a5f1ca630528adc763242137fe2118dfea2af128ca4c8482a25b2244449855493cf36144f3512b8eea54a26a3c2731a8d441e1ba950520b1096e33d868104b6076c54c865ca20331e43098c86a18b033c04650ab985a0d8460a4aff95fe31a2847c3c507411b2e34a87f50a521b2c2f483e8a0cb1ff4b714d079b5228d448e86bd0816057c20245bf8b7e4d346835059a51e1f6a827c3c32c6d412e4378ce8a02b01444ae876f078a094476482b505ee405280fd06309454056128927ca01b14bc4964ff980361dd49414fc589e61eb2792c4f300e93b9e3b78ee69c630dcc1ba808c81e30dd407883a499b303c4046486390c611f2399c5512ad51cc63988732968b0f1c35591029587236446e96a2940323ac2518f1c8acf200c8ab902f0f56159c02847b38fee5e2a399c7330aa9084e109974704420de61bc808c8dff51cc4e043bb80361dec84740bd877630b41b08783017a20dc3d98857196210649cb8ae713fe3f4ca6240bd817a1dc41be87a709fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18346208bbd16fa2cdc926818b106e24fc22e869317ba1c9c91288af0bde0cdc75c81e50fc7123c3f18c1301c22d04b7b47e3966e2ef44c68acf19ae2b5c55e8b7d106e0df46ce84308e4f214c6208bdd1096117456d897f19521f8c0f28493091e0ce439347e390a6212c654887110e62f7422e8adb12fe2b5c4f28c41177a2df459b924d0316330475c898d091a02645c7872780d22fe2091c60d0dc6137477f4069881623bc5678cd710a6215c42a87710e3a342c23c80690246419c0468379048a29bc16687e3140e0e94609471d959e335c56b8aa1188230ac99e8d9f0f721ed4bb240f190a62f74477893f08ba198c5de8b7d166e49340c588550e3a06f40e3848f026a102c06880e1182609448f083a501e2247c99846c387c21a1c1f0861f10120074009924d10aa214c42587711c7213ec27a896111de4edc39386470a6a1b0c48f873f29a5247e00988550ee2508453a8221106915b630686e30b463bfa1f0c85318ee007465683e117ba004c6428613109632a464d924d106e45445688ad7159e35ec55e8cd7196238946a48e97022225f438d866d18aa15b44a88c408adb14245ee8111177a2df459b818b0ada222463387b9267d15b63858dd509f61f4434d8bf9009e15b21f0c8530026321400e8cad1096493440483e0917f343c47e480990a62544658466781f21c2c71543e183f231dc3098c9b031620dc1f080f90e161a7c33084fb18aa144c333810912f9199e07c869f0e16198426893cb008635ca1f0cc41195231dc64d88f7159e38946a48cd715ae2a8455e8ad11af6319c3098bbd16fa2cdc316933f10e6266c4c383e10cce52dc3dc88888ccf38946a486130cce4ffa1f0cc9b11ee2b3c7128cd715ae2794633812b18ee2ef459b90d708725a64334810900921aa428483e11d462fe402691f102aa1344b94462d8e36573200ec01310a620dc3b880110da2007440489491962200c4ae8c15116208943d584d1190e31a462186e50c5922c66438c6918861b946ff48098da2200c00e89490d22086c6bc464786f2386a00ec6470da2200c0088857249a1c2c34e85510cb600744a481ad14de02f2323c9490da2200c46d87710c4a188c04682450f56191c81780110f0630543d0c49b01791a8640187d10d411d2e0688b108da32574357c853002625240088857249a212c41b86a5146248c460a8cb11436247c2a846a599561a946588b8116762f0464e8c15190e2fec6218aff18d21b941af8ced08ce49cc23293e101b621c485e46a5996230546438bfb1886404c634467395da25fca54462f8c7a279c143462d9c4e4c1a2f5caed01a225fc35685e583c212522edce4f189115fe0b98d748ad303e435281548acf1b84330455b9d3219ac7278111179515463858d0488d331dc637901718390f063b8824b2da2418cae9827c85ab092c11141059a5240ec0464011929225743b8810506e25a8c42a96cd009e4da41be801310ae4934429883703de280416a8f970782117489a8dc905961f8c0b9801123c21e943d0844b21851156487875e88971a9c2fd8574878332c464e8c69190e2fec5ef8c790222099c37283b922e6246216ac0fd0e161a7416a91e083df0dc43b882cd04963ebcae98d3e820b0414429884b0ee22574b8383c504a248ac2b3417990ce2f7a0a7d55d18bd0416429884b15862832079c7531c5d004e01780cb195e215c98a801310a6493408283c1005e20dc0a7808d02f203cc6c891bf0e96334c205844a829f214c017883703de004c3108771029e23920f7c1ef19610b2698a8f78833f3f7c8d94013802600bc6348c79106e212c429924d031600bc08280cb019e067c65586b1195e182c47d8ad115ae2b3c6bd8da9157a38946e18c2d196248a464e84d7232e510c4c68a7f14aa115492c871f038e19b499282c888ab458c21c851905931ee46eb419f805e212c0cf8caa8027215c98a924d0c4e5b4c39180130db2164410fc1790119067e0cf80cf005e32720cfc02f18d220dc42986b1005e0414065819e84274d9c66c83a0833f30b46588b81195e48a459d88f906ce2b4456b819f1b522a8423584692886265c4389225034b171c3e0419f8766284456d95c8829f004c065802f019e23ca092cdc51fc5004e06580cf10ae4c54082802f249a2154429884b106e1dc431396d30e46560c4ce88230db2004c3f181a3033e25840a788dd034a084c10f824b0249087e11195eb22ea52e48304213848a5b720d2c961287e04920a7c627005e15a4092ccb1195e30b494d8c14819f214c01780cb10ae493442a88370ee2033c0d282130b1e208c40d814f002609dc09288f10fba32c43d08223195e07beaa98fe2824b004c13b801b002e00bc98a912f11b6237411181290f4232bc63487df18f2182c2848533024a4b2c38b86d90fc6067c0888bdf0d521d7c2ad8154829f084c40d858f034a033c00d80cb10ae4c54082802f249a2154429884b106e1dc40ba81ef0e52267446d88e30c4e44bc12f8273042a52e40a78d2f1c6a1f6c2a885530ebd053e3f586070ebe2584357943f196232bc9f288f7159e3f8c66b840b03660ecc0a78d2a8427033c00b8853005e032c42b9315020a1dc4b698213043e20d415b93131fb2088416480950e4a1b6c0af922f25bd0b2600d801321da44ba10fc0cf111a492c00942138592) (ReplayFast.packedGroup 6 0x14c44ae8f6d028a034407c80ef0e5e0d1c2aa8ba3049220dc2d791ab06ba30547ce8cb088ab1abc47586912f4628c43b7851f0c561b1cb598d2e828b1a44475867f028a1152518c8eb0d22254c4ae862b12925c1c51887232ece1bd40364a3194621a9441b8ca50ee24552518cfa919491abe47586912f46014c31589490fd2254c4ae890d1626042489a8eab23c61abca5696d91462404c1a3845d24620bc42024eab8fd218ac34888eb129232c489a8c152e0e329462187710c8e386c211835f104a13d43708eab0f5944d64a487e9196230544a4806d18862fec6438c6908461b9448e91731c652c4e589867ea2571bac4c7512390e656724cac115132943b61939576a1ab20e49cf50bd9d162b9a303ce410c0d42ee3728db887f70fec6395093a12633d2015c6e5005531366268ed4a12b184c38d810f0cd517de37285f6a11b109c3758daca0ef1caca05506791ee144c56b8acf15423894bb28eeca0c31efc18887ba9a2b1cfc68a4fef8dd63fba815cca5129a40aa7f5c8f11fd5415e30684e125cd413e0889122a05f2cd46305025a09237a43ef50198e721cd42aa501791e232dc340411d91e232dcab3867b023e04741474cb791e2237c65b84a2a027404c0e98016a027584c0e980189297236c4a54feb8d0e14c433d4fdf9316026c11b87929f8716ec2804f9f80c216b42d284d921825c4a7bcc4e111a235a47288235046e08bc8588983131616b42d386450a9e03840234f3991ee36ac5cb4f1986be10ac7f58dac9e271a7c3304ef58ec6377c6d48a371b8e0dfc48d4eb588462cd2756c78925193aae1128eda9d331f44a114e3b8f520b6c129824b0aa138be23381e5092538ae820808c9c4f16dc5444255842a0952692ce311a492486022876f13ca248484a8b8e9bff14a431387232cfd36766ce8c1e9baf20046fc435b8ee20d6a6dbc773011936760178c2c8f6f234c3db83b68c7308bc31c92089b2338c41d24d738dc24e6a34ac69511d637340278eb50fea14a42b893470e9a52826adc60d0d7a1ae48fe816d010215ea696c24f0e1934ae82b824b01e934a6397811f26a534163778cef81be392a66ec83d083e08dc90a45f79af617dc588463991a2235431c49db93b609ba26cd0f70f1e1e3411784d88f8b1f147554cd3a49a0b6a626d1c72c3d2d2e27386429683076ca754b318d3e2a6e32d937d01dd2a2630385d90e563c12543d6732bad29660118cdc948b045c85d489980c22262513c6151c752866469961a8ab7198c2ad4a178ec63ce2506c02f2459281e3b18a9a924f00bc4934a0181ea34124f3c621144d25be718896e933b00bcb84455181ea1542066c88b019925f600d912a923f00bc5224809863634b2312c62924c90b561b982d4839f18940e7451f8c52147a3f1c61f2f011d064458eac8c4b285c2504187805e41da07ac623030d023607a808c82ef05dc046417182e202320bec17d011903ae075808c81df03bc04640ed81da02320c1c18301190306060808c818f031c04640c3818602320c3c625011902fe05f808c8193032404640ad815a023200cc019030d062600c8188802f005c0c34129802e04a2393cbf117aa313464b8b8f18711c767e68c3480cb019459a46c3a49a1a2a2fdc8ef0d061a043a0873f22ad167e2f6856d83c21d7a1f0c77111de296449f406990a6007465688091882326c1f086c30e4e004c6428c670c1a212c3318ca9177a2df441b88f715ae2af403486e30ada048c77f8f53116a22b462a84d117f20cc44378cb110e22014078872d0b3e17ec38e81b512ea2a1c390471d8ee243548ab8a591e1517ee2fd85250ad5167e47b860d0dc63bfc2cf8cef15a103c665888ef0e3901a6429884b195200746568c9b0d86319c40488f715ae2af41f08727106e32c447780f1115e01a422e871d8e5a3ee2034c853109632a464d8ad7157a20dc40488af10e221cc56d897f159e335c9268c41177a2df459b818b092612340348c13083e2d2c7304069881621bc1f088ef10a649344048013190a1b0c633860d19361dc438e8f1d0946418c1e0824b209e01a238ec71d193503c64298cad196203c442988ef11ee2b3c66b8013190a18343968fb908ba1f8c28487b90d0604241dc47e390a623bc7dc845d0e3a2b3c66b8ad715422b4477a88ef0ee2097c3da8a3706be304c78e86c1ada2128a078c853109632a45de8b7d166e49340c58c410f0620dc6568013190a0cdc4c786c11d7223dc56b8abd115a17b40318a5714a232c456d897f15b237645688a351af618343f18717038617cc48f80f103f21d7c3708eff12fa1afa078c71710a6212c654833917f20cdc19880f08fc7214c4258ca9177a2df459b924d031631043c18837195a004c6428337131e1b0447b8ad7157a22b42f6806314ae294465888ef15b625fc56c8dd90c1a17cc396891f127e11744ce86e10ebe07840fc87e317b9267647b8ad1146a183477f86b912fb134c2bd46c191ee2b5c55e88ad14762b4451a860d0bde49642e285c71ade1dac3b486c109ce25ac0588d8e8e4f214c658868f10a6212c6548cad18ce23dc56b8abd1882004c6428bbd16fa2cdc926818b106e3154091891f0e5a1c9a48fc86f1126224445688af0aaa17bc0da8eb88e4f214c6568013190a212c6548c55024623bc47b8adb12fe2b646ec8ad7157a)) (q (ReplayFast.packedGroup 6 0x7be5fd895b195625746218339194a1ddc35387f511d2254c658849b182a17d42ab883710aa4b1c29d936906e207bc191881d04b24b6a2abcc6911d241fc5ef87f5197a1ea4268824b255214242948c79134604443368a6914e235ec508863d1bf61b946da449b8fea254c658895d1886108c5fd895b19560ce4652877709360d7c29d9231258e3b646f3449b92b632943bb86a70fea23a44a98cb106fa2574621849d0f06440c24d83d118d20d6464388b10dca089467687a90f56034450d924d09de4aa40fc86470aae03240aa515b905e20cc2f18592a2af415445043238802451469f83230fb9455604b80930e85454e6558e93188544d604b95f88b0b16148b150eb8ede487a842c08d0741398e7318c789a3b237c25187db0fba14c468e503f8c2631c20e5c0ef02a9043e08781caa063089481847978f2e19727d4c02f196230b447c8acf19ae2b446d48ddf005e3b3c8cb8839029a246c9cb841d193a0d9c6e388710ec62e045e08799131a263caab89d124c13e9e6168c93195623e456b8abd23662a845688da91bbe2cec6588c9d288e3b3c8cb88390ec651043cc88af12363abca784f6d8fd2421279bc879105d342668497470db21b742f085549a1306046844eab812e09c4ae84e0b885246449094dbd91c6195a5c1c3bf170536de51882531b7a19741d08d3389ea38c2518c3a314620e9a5b5c0e700064fc25a7c50b096a47d4097854a96271c6438d899a95cb454c1ac4a99844a3582532c379117928c6470923f1c6119567c4844f0ca9231e3ba8db68cab1c4c7c48db104a619541d2888991c238c4409c4f50f5919567c482530e2636c432a87ad29ee36da3e2cd1307191d5e039886114c91c2e47890eb0d2e047c14f967e8e071c5c7dd46af8ef62392356c35d1c350cb660a832d0bf7250c609432d97c247ec608802b18162f1447c86af159e389466b8bff1822099c5c68b07065a3014088861325964254444432d865a1cb460a432d95ae2a845678cd70bf60434085810917fe2b6c4bf8ad11af6099c5c68b07169a1ab449783b311a60da43df8eaf0a12174c341832d0d0e300a196c3330dca2c4487c812d06591ab65ff8b8d160e2d3422e8c1508ca23bc49f886f0f823edc2848a7d0d5a1a0a2fdc26707720edc22e8c1511a623bc3968fb91d5d00ae60a8bff178a47ec60886af0e061d5c60988f90e1630145688da900562ff46e28d9f166a04246d78c0280572ffc5e291fb18221abc3ab8c130e0623e43858c050e5a2b6c4bf8ad11af600ac08487c480570f344788bc517c22e345838b4d181a222c3bb8fbb1a1611742aa8ae50666058c298837904f217ec9db82010d1e300c0158c008f8b30443858c050e5a30341e688f111161ddc7dd8d0b08ba15541dc825f02c51c2e5678e250222184c9658edf0a121c5c60a870b08ba3eec606470b82221c2c1dc475792863052385c25f21e23032381d1fb1b323042357cc07005e3052356c68f180116de3728f488657093c15740ff8c3e0514348832b01fe1d14383870b1a6652848ed91c10cb903fe195895312ba187c0a2805111d625249a791a701a2450c2db84bd0a0201c403980ff20524eacb728f371f42538435687f71fa209d4ae382af253a2b54202853b19624e9460a46ad8656254c4a4867392ba127460a45b7828a469c30f869111d6231c34085af8e5e2a6224eccb11886324c24e8caa8a6b38c4472432b8d22187c0a288eb0656231c340872f0e8a2a648d3432b92a61a44475895d028a25241958d770a6a16bc383970727ae4da400a45afa69e382c8d345358d220cac30f851f1c6216bc29a91a68b5f1a4428f8e310c3e1c1c280865d0a6b563404643c188aa32aa195c6910c3e05141e095090cba195c58c870728421a4430f82b1286a254c4a4890d11d625740289005012a024c3e285af102614d4454824d003614ec13f82ab065616dc450835715aa20c22dbd5c719624b1c62145af8c3e14bc71895948783187c0a291c3097a1c1c2db8e3107821cac3e2959487831a4430f82b112ba34cc81f926e828b1a444758145078e3e9c1e0861f26ee546c07d87570e8a1c1c35691c329410f060a2869111d6254c4ae89490b5e5e8c5a28b4f2e0e2d1447586912f462524652837111d61dc470d84a304960b341e090550d862282315cfdb18fd16be0a2895d129216bc3158ca51f4e1a444a48673111e22343e48b6b0aa919ce3bb939109460b348c290628c5716bc1ac8953236e252463486079962324c64e80c5190e1d8c372938e8b5f254c8db89490a7616bc0368c6906ce32c46498c57193a321c41c915a8b5f14ec0a289531f4e25748db89490fee11566588c43192659645fd414592a611540a2895d236e25242d787f7182a0d7c6588c431926315c64e8423107233343b18ae716e62a4c66f80d10f1a134403545af9292051465891b71886324c60a849d9c062fea22ac94912a632c44a486910c5605144ae8953236e5e2c22a83db093a329428f84a58eee59c222ad1b70a7648c46588dc50ce65e74bac41458c5646dc34888eb12925e8c357895d12a628c43b784a50a3e14c43038455028a1b843a294350cfe047c77485551746092413b883723563c6c29d886f0b5e310c5fd92310ff632c22d7cbff17c21c0c609414591d6254c4a4869112261dbc28f862b094a) (ReplayFast.packedGroup 6 0x80400a8bc116762e0464e806d190e2bfc3728b351ca61fec8b78df715ce0514230846301b6038c1188a5f14d631e46a490f8854b228c65281ab1926254c4ae8179017a1dc417686d1054a2c34b838219235220bc2f188a1064e4d7c91a8d7485db305464987e90f42440a152c0bd003632940d58c930ee25a543d684fd054a0b348ad42a58356324c4518ca50ee21ea43f4895d12a65c1a0bcc0bd003625744518ca50356324c4a98771002a033c12583730f521eb43f48901121a530c1cf81790c9e191cb8341798ee21eb400d91712c0646a4ab740bd994a06ac6498771017a033c152817906b25a5403684a106823492152c0f50d6a38ec1a3890d04a636dc3d684f5011905e664388a3194a06ac6498953017a25746588771002a31a457f86e502f21fa448082a52186128c78e9706854b25744518953002a0514152417998d2033c4ae88a3194a06ac64989530ee2005462b8bfb0f4e1ea4268822502f205145a282a482f30fdc0bc40cf92ba310c65281ab1926254c658801518ae2fec41b86d1249a033c47487e9168a1ad46438bdf18d21b94490938c817b2fec4ae8c43067232940d58c9312a632c43b88015182a108c05e88370da2493442b88e90fd2154436390a11f2612f44379034817b25746218bfb067232940d58c9312a632c43b880bd05da0f041f383c7190e0d641f9919e87cf228c65281ab19261dc44a98bfb12ba310c19c8c15017a0bb41e08015028a32c4029923b07cd0fce1ac86f5075e03ba1f3c42306721fec724845d15da25fc24a81e102ba0554486955f0a0a1ea21e0ccb112ba310c60a842321560f043d496951202243464383c71c9217ac8b743c78dc21b9463480f509ea03bc32d43c1844a48c46f342ed914600540d58c93017a051463c812b194a254c4ae8c4317f60ce43b88c571eda33cc3d68c9d05f20bb411285132e0e327460a8c4319622fec59d8b81124e20bc643886f14062c14133846707821f0205ecca50356324c4a98cb112ba310c60a842317f60ce43b8801518ae2f7c05e8cf30f5a0be4176822510ce27844f28de5014a28bc1c3853b091a0d7467240bd97be32940d58c9312a632c44ae8c43182a108c00a80bd00ca03d427a8b150c8d0196634835901c2019464340bd89a2254c658895d1886305421180150a7642ac05e8c692c06038491e8d8122de31e464386e12da502f64ae88a3194a06ac6498953017a1fa4b8343c188462a745518da9142225fc7248a19092a1bac1bac9c703d10a966348cb100da321c3728c5718f2327428989a317f6228c5e08b3b1702310cb8382a506e20f1c1ba83c1141235ec6d4925117650f064698267143233fc233846513362c4c4388b9a86eb39c457e8a9c854b2fec62188a318d232c40368c870dca32744d18c7917822cec5c08c150d4a33b4724883f1082038c573898f14162864b5d41ab835607be4a98cb083c713443c18ca518ae23644748b7f06ea32720d5c1ab0a76228c48a878312ba0f020d5c0151146315c3c18ca503c606ac474877703de31e415c83e7111e0a921f3cca5122a1e0c58c83e706e217d4082903b00e201bc166886d22b50f9e48a87830ce506ae1ed8915002a228c1f38b1901fe4404b11801512ba06ac86142a583c600544518c5717f620e448a878310de0a9464e88a10bd2179c1f38b192942440463c8efd153a2a7c6ef8ef51576371c60a903122a50f9e63483590c0d0a9600a8c57194a23a43bb81ef18f20a9415ccc6906b243747b142a590de228c6528bfb054a30541b8895d020a310c1668339156e102c8a242a5922a1e0c22a41ef8f06228c62b80ff18d20d6457f85b7190d078e652801518ae24543c1918b03c631a41ac8aff0c0e3adcbab8503190e23a4b61882d09821b9444693911ec615546c18c79023e3e820f1c4d11146329400a8c57107224543c180ff18f205840f181ef193a4f4c2898a8f1a763b320f7cca5059a03d41aa801501fe23a43bb8b7f272223944468c1504f20fe41f995f90aaa12743f081f52b15078e00a8ca50f0603fc63c918b09a2315c488886f27ce32743bb8833263a188c9c8867282c313443c18c5705962444437888f27ce327200ac95b1956126c6498953196220e44ae8c4317f614f459d80151a06377c5748ab9054a227200ac1ef193a126c4ad895312ba127460a8b8116762f045fd853d192632c46218cab194a05841b888390ec61a9c6e391310f1a089426881e31236102c1cf8905121a0f1c9ab844b0ae2005472d912483c72fec6558c43067232c441c8c9d17822cec5c08ae915da2af44bf9153116a0a9443985a30be6294c52a8997131a078c213849482c30ce441c87630a76104c9cf94e32a062b9c5748ae110e22a4c55e8a131b8e44c43c688b50452168c2f98a5314aa27ac4cb898d0572118c0b083e68beb0dc408290630aae075400b455786e204141668ce914dd126e40081ef193a2fec4a9895d12b632c46218cab194a0ce43b886d10f4e375c3d484d100da31a41128c8715fe1b94133862e87ef54544f041ef83de0fdc4ad895308ab257424e43f792b632ac5fd8c930fea23a44a98cb1107232943bb8c1507ee257434a8bdf1886115419c853b06e23c74572849b020a0b34191840b087a412c55b449b990e182463c8111196231a477d86e520b20a5c28491d315cd))) (q (q (ReplayFast.packedGroup 6 0x1adc0008a7a80fb27f46d4939705ce106448e85ad004a01f43638de516ae44ec8b240a593fa36a49cb82e7083224742d680250d8e02948954289ac261a120b7c15302ae1aa4029407d9bca10647ad82c1142a36a420c828900fa4b3c48e93970b5a1b1c3758025132627c4186816b0d6e274c4b989af044a05bc31988391bca0d8451b86cb195e2e04649910d071223e425b84b301a22dac56b84151492452462b42c182de18cc6d48419123a4e5c2d692cf0d8e37944fe80252bcd07063b8969482df0b0403e8c6913fa00946d484190d8e28546f28361288626dc4f5830d071236a45cb8419123a4e5c50a83610c6e036c51b816f0382587c709886905b90b066d4841900fa0b02052cda90832247437593970b5a1b1c50a83611206243a03ec6c7142a37946d48419122a0d841ed802f129a25449cb891d0b5a02946aa8d3d071244ec1738973132626f44f8807d0e3a0c3405884e902de2cd4b7944e980fe118c88b961e80fb37941b08da9129a25446aa8419123a44ec36393970b5a34f417380631552263c31986f100fa2dd461e88d7108d01f66d48419123a379489d86c706c235549cb85ad1a7a0b9c4c989f1142a01f4186c41906c20f94af8830d222d01f66d493971bca029469e82e70832247489d8a1506c235542d686c712e626bc4c989f1071218cc5b588390de2274c0318a3d0d6e28dc3658209124241f4274803300f9248620c8de51b52254405293971a7a0b9c48e913b142a0d846aa85ad0d8e25cc4d7899313e20e243198b6b23e624844e986cb11f62b5c524883901a208942599149289230dc20a8c2e924336a49cb8de51a7a0b9c20c891d227616b436383611aaa264c4e986cb007212dc88640a58512254461f845f0149243e4338a36814b36a44a68289005e4e5c6538839191e32843b88837142a587c15b882f1066224498d80a4921b318c41c8c5c92171d8c636490796f22ccc6614905a86a45fa481c6b7215e0814af848d79bca10641b08e592666235a144c9490511219e17394e70d950a261448da919264e5c41c80bc85832cd463442899bca0a2401782c1194a106400e877110ce5a52160c289005e00544018de50ede34f41128ca500261ea20eec2c103b90a2648189491af6321c34e86910d5631a43728288920737946d4841906c2240c9cb891d1a7a0e2441b86e1044a03443d488df0ede1dc432d806d0c55240e40189028f2f237c3cb490392920052434c07f02dd219e1128f5a90031ddc79b46c78d8e1fee5dc878792922f02363cde508320d847e986c68ea320e42f546c79b5220045d28de500b2015403c807b00ae01dc3a897930d8e2e741b08d3d0f0e28dc30987fb17411e1e3c3939690031b1c5ce8da90832188448e86e10cb64b2426888fb15ae292434d91108ea301ec03c807700b2015402b87510ee25e523fdd1cb234d1d463638b9d014a134427d88f90da32b5c52491108d8f36a43638ed48d971e1c8ea46c78dca48a220ac4fb0d36197433088df0dc24afc3d6407d88320d841c480d11c8e47cc5ab8e5f082a44344e28b5d16d223f403e803500722b5c56c8a491bb204e42a58b5909f607ac34d85678ace3922259c4b321c117d6039806f0e2916de0178cab0df232c401782f9192616dc7938cae8b6f1bd40178015123e31a44ad8cab05f2324c37086f90d4e1a444838cb0893740ec04642f9805e092424d82f90df232c224dc02f069e1b1c00a42f9805e27dc017824905f2126c0368ca50b6e519a24dc02f0dc232bc47c931515a2093c6d48f552d290be601786e1002a32bc47c931515a236a47aa8ca52d2a2e8c112825305f2249c24d4249805e092462186f90d9632bc2fa8c150dc200bc7778cb08d971dbc01786cb0029092612485f58ede00bc98a82530be9112e97b8554849300bc36880150ede57245688da9005e1b8498a86f91962112c21a8ca500260924b4a46d1805e1dbc365d315194a16de12785b68d8f200c1a745f58bea5a52352c8e31bea128a339c6730c761e4a34ac6a3170519ce1128bc1170203441d383bd077e2feca778bde8c5f11bcb6185892e65092612489268beb004c65245eb91ee359445a45e38f4e33f443445b780265a52282c76706db0db44d3450393a608ea24ec973131e26f44b584b125a1126e65a8c2c88ab03bc32e444baa8e30b21fbc2f9035a01d21f9cbd9187a37ec63943e78c0213e42ba43c78ee256b44298b0d0f4e26d441943c1894623921acc7712b5a214c8c487a7263613e427780972626456a1a0c37911c90a963fa861f0d9508c673b8e308357092403a41798c46196c32b80f919aa2b720a2c0fb1b6d033e66f8ae6802b005405ec95b1955005600a8c5717f632940d58c930ee2254c658895d188602f448186910d3a1aac48787490ea2242c4d18c6917be430c4908a61028a033c6d187a709a2580c31e86e5190e128436b414598f2305467a8dbb09a2427a05ec95d188632940d58c9312a632c43b8801517f602f400d8179182a0a940a288370da2215447487e909fe427c939886f1e3505161528179017a006c4ae88a3194a06ac64989530ee200540a2835906ee0b348d4882f22b6580c2f190291eda4d7c4504145854a32940d58c930ee200540a287e924ba3db20a2c1792156228c4a9853b054a31a4658895d188630542118bfb017a) (ReplayFast.packedGroup 6 0x305407fc0011b1100562438011195e2cec5e080ff106e004c649801511c2238c1b88379182a16440e086e10dae1b740bd83ff200220d4655886f11f24fbc9128ad115ae0c042b085a51bbe379455e8c9d2c6a3aec78c8969115d0706008801d9d8a32ba00ac0ff002a237c3be877f103e20840c195c10db9005607f8837002232bc00a82cb08de3f94200401581fe0054250801d0b7e5ccc67885890dba4fbc0c1401d802a128407f8837122a004465784712a9e163c00e883507de0ff48d18d0882c3362c14b401d8b1e128407f88b7127a1b7c98f81c10305005607f80131926004465782cd02c23b0c43781e32a9e21f4a8c85e9195632743b180151b7e2fec2db95830db618241f8801d03df090c9bf401581fe004c6498837002232bc2df84012bfa5b4c21994ab182a0054aa641e388e256220b0c81b0b1e251483140ff81fe0ddc3bf96af235218bc238858f2a9d03fe0b084a101fe4c541bc818305825ab468441c18b225c34afe893d0b6e1b5a0b0c435124d03fe3be8591075e59d498a40cf877a3782065c839017b257c65540b5816a1bac3748992816b247448c84271086264a044c69b11b6374a032c075286a374200ec011182a57244c08ace802b31a40088caf18f22c0c573891b06fe51ba008c01500221a9c4ae880d12a6310c6588065084601b4634891f0196321c6528b3515c2022446c88e91162260464e82250ec6324c00e87a881130044353806d002a25746218953196201942118c69123e321c59a8ae71bc631445ef406d802a00444ae8c4312a632c4032842306fa1a9c1408b3b1702256c6558ca50d420d7c649883900da31445ef8ccd16e62b9c06880d3141646fc0448c9d0eee0a9463c815102223bc423283b721ee275c799408980ca0054008895d1886254c658895b195632943508c93107233345738a9306be108c5b980d10d4e1d8c9e9816109a245b2036c011002a256c65286a1192623a464e876311d631e44a98cb1195620e44ae8c4300ca0d7c21186a7199a2dcc57380d1237e3bc2032c0150022254c658895d188620343538c15078a37348f48eb311b623745618c9d18f2256c6498763195620e403282b100da5c8c1268c2d274210645ef8cd71bf501b6a1a807509ee252a032c015002220343538c15078a256c8f48c9d1b9a2b0c6498cab12a632c441c87631d6631e446e8b3b17022f04634891f0196321c20c86e51a76269c9c7891928820dac1b484e309b62ba44b58abd149e2c4c50b857b1ed5004600a80b51006256c652877100ca305477b8011168a4052032c0b5194a1dc44ae8089002a200c6c98953196201945ef86ab123e3d7c458801d214501964ae8c43016a254c658842306fa022400a88031b2635e463c8c6901c2019461690ab256a4e9491e8c87106e13447b6806c816b02246348015018a02d41e283cf04360f2c60a8bdf0d22310c1af8c79247a108c0f740b592a602f405a80ff1829032e00a8aff13461a4448f40b5996202246498839019e014400a80b5114632940658fd10fee315c8f4895d0d22310ca6a8c7904be0ae44668c2c81ff022462b8cb11926337c5738ccf1d01033e00a80b50112315c355895d23d2310c60a80cf1999032e47480b5811201b4634895b12a6181c6554089802a02d44ad8cab194a02244a98cb101fe236447588e9120231e464e81e31926032c41c81c11829078e3d387a909fa0914127855100e903fe4ae8c4312a632c44ad8ca519561a7400a81e31aee244c60a80ff199e1e8464940ff802a1a740f18d77182a257462189531962256c652808915ce27fc9de822521e6254c65880150d3a078c48983cf17be35dc60a835f15ce27fc06e895d1886108c8f993bd15d22af45058a93016a256c655828116762e045e08c9301fe20e411b84d918f2440494989d702225aec7998fbc83c725746218953196202d44ad8cab002a200c3fb8c9301fe32743b1883918f2070460a82af15ce078c5498ef117be371c1ae80fb044a4e72157c95b195620e46528015123643542058c2d2b320dc481d808d211d078e4ad8015100603fc63c8c5719561fdc64e895d18862cec5e090bc819723a464e8c930ec6256c6558c5711d631e428980b52202236c34e801512a632c441c82ed03c60d9c32b8c2d115250d2044c08918ae02d4065878301fe31e488082af182a0c3464e4419951e2b843c7891b044a102cacb430d81961d8c2898cab0f0620dc34e801516762f041768367185a254c4548cb1121221b42de86570cc203d407d895d2b322f7c621840b1d1649b2176c9a7236a270454784d113961e3c733822517be03ec9d088e30cb90abe0658c9d106e07063b1895312ba32c46218ccd1cea2b9a0b0c95d12a6310c658929919990226065878301fe31e441b869d002a23a455887f723d21ddc3a9895d12a62f7c0288c1518860d5c658811106be33340448ae7044a282c71b82ae81971a746498ca5249a007435a82ec816b02d46498161019632920b0c0150dea05840e08ca482c309141278a00816b2c6431086f50d3a1e0c05a918b2b063b448a396d31eb231e40b08837058346a450640a58c4243bc36b8e310b12024203ec86510be583a000cde51b52106448e807d22760d8436389fd004a36a420c891d272e16b44338a3705ce264c4f88a151bca0e2431b86f1014a)) (q (ReplayFast.packedGroup 6 0x28404e80a300da097c14589e31576254c8e78bbc80db04ec5dc805700b201dc03c807b00aa0294bc987f50fde2ed40368a47157605bc4a98bbc82df028405191ce80db2e6404e80a3222215342708509173a43c4036413b91f22b5c4f2805700b201dc03c807b00aa0294bc988f502de0a04050809d030a0a2c874825f044a04ec47e8ad714920b045da881905920e9420582b8859338c429190f117810b063bb809d014621e43f891390fc90ae605080a304362e5422487511779086e47c8dcf2b5d07be276865c83db1ddc0f6413ba1d20294140818500ae016403b807900f60154bc981ef027638c20f6c52f0fca19ec5a086808277034404e809f11fa2b4456c8ddf1af6376409d8b8501f62e740f688370f16191432086e10c1a0ebc5d241ef81a243a404e80a50502061402b805900ee01e403d80552f2605bc3bb809f11fa2b4456c8ddf1af6376409d8b8501f62e740f6878b1dba19020f6c0a10146007c5cc87f1038317ac5da416f80ae016403b807900f6015405297930eee0a0405080a311b6237447487c711e22ee45d081c117321fc45da88f915a22b5c56c8adb1af62af44f28dd912fe46cc45a818521d220dc41c878b044a2ef40f683a512561b84068816f0c8a2e720f6c09f081611242e78b948383015c02c807700f201ec02a97930502027405188fd15ae2b644f28a491bb20614874854f044a13442708b9d02de0e9432f934d2c9a20b441785b305de01d20b7c09f01a203ec97c8b84814b1fa43f58b990fce2ed45dc87770142027405188fd15ae2af44f28a4921d2153c11284d11c021eb200acd510a99004e0088caf002a004c0e0816f014a237c47087710efe324c0f68d89075e30b46ef8001182a024404685892866197c2688b9083db2f0459d8011195e0054616816f050202943b88c930eee327463488f7159e2b446ef8da900021d84a5f80cb123634dc31a841d08361414b7640a5843605bc00981c1075e005405281ed049a46242c494af057107b60e08013014a128488a816f077a0ebc178954f2d861624a5783a70686336403a40a582de004c0e0801504860ebc71880a503da0b02052c243075e38c41de8011195e1ca40f780a5088a31a4164860902365a54a19803d01a203146c742c1ad424154aa7416f8026070400a8c2d122a0044657895f195603fc60a816f069e0bb418682c105f10c360088915195632bc3b882f999263ea47d342ed82de32740088caf17f621bc17687611b7d0bb60b7895f002a004c0e08011195e30b407f8c151e1207b4450831b06420ebc718899d0b1252bc17682ff20aa0ae2176c011195e0054616895f195603fc60a816f0026070478481ed133a1624a5788a1064243441a78c9d075e089417c82ed19260abc15c42ed844a05bc4af8011195e32ac1768c9c85f3004465782d519260bb63b1954c83db0ebc718858f2b061c9436d88df220a57848c495ea82df004c0e083af002232bc00a8c2d17f6257c65580ff182a38c43bb901b03da223c2aa81b502de0bb416482f1048e088c3ea88e485db21bc0088caf01fe305459d8b811782182431084a10c4e31a463c88f715a22b5c5678da9157a3894a2182bf1072324c7bd82d4857f22bc464893a82df00444af8013203607b444785550e521ddc6578015185a32ac07f8c15038220a498986d72d2a324c41c816e83db004c80d8777002232bc00a8c2d12be03fc60a81c1075e20b44178589295e0bb40f688db043a0bc4aa782bf05710bc6b6587290db1087686c82c9293107b63bb882d0b1220bc80d83af1c62239425086cf21b2526410b821d00ea07b4b4a8b7b0fca533c2ac95a885db00446578015185a257c65580ff182a1ddc009882d0b1252bc41781c1075e38c42438b3b17020b046498a1f107255241cf80d1077e23e47678bdf06ce05bc5688acf15b223946ef8da919ae38946ec88f11236398c63c819b04be2efc680811125f21f7c23581eb0a12270c73c866c858320b42c494af105e0ebc3d482af042e0ae603a8cd9043e1b120f6c075295e05d40f681b2855f1dc423e42a59c6202420e0c95f038107d63bb928a83830be464986e1002207d46574013906e004c37081c081732b9c4bc80b883eb3b3c65540b980225722009c95f0026324c41b8015185a004448a8cab043602e40b795830dba1b6468d85890b22208c40f87170e521c8c17d8e310aaa07d4a1b88e5011a4fac47941f59c620bec0088caf1aae0efc9b2416f86ce004465786b116762e045e086090c4212843138c69040231e447b8ad1159e3b3c65d8ddf1b52389437786ed0eca246ca21840b14fe2594339811521ae4c1405d81c30e3d02e600a8c2d06ce086c0088caf0026324c655883716762e045e0815f0172182431084a10c4e31a41008c7911ee2b4456c8ecf1976377c6d486ef0dda1d9448d9443081625943398994817300546168367043600446578013122a2cec5e0958303ea21b416480710b125dfc2de95e10aaa4f64b698717060231e44f38c691aae23dc72a83bf03fa327405c816e83eb005410d8011195e01bc17d82f1088a07d41de83bf11f22f7c5678cd7054a0abc9d39548855f075c8779548854b30b41b396a72bc20e3c2c8881f01262394b65822304be09f44788e6283eb0bdc222944d2bc207d4242421b802232bc00a81e3985a) (q (ReplayFast.packedGroup 6 0x52bc0f780130a7a257c1df88fb06b20f3eb4f83c7990e32c41d7cc691956324c3728ece86b32b4463c80151b522cec6438cb118d232ac61686e5166a135c9c191971d9e0d9c20e84b32f09004e0098959196108567d583150955004e0098ca484274a8ca3841ef8072569a094c6010dee1d7a064c6a903fa0efc1cf83a104a6092c076943f09461dcc27585210c02133c2d9875e814307f476b80fb2b4e1a5422281db1a96531c09480c8806f38c447186a3006d00e671888e3006f03ec0f740359c62084a019c035007200ca01ac21516f236641ac8b6d006e00d41db835d170233e45b84039842a2de4a3e8609014100ce5c08b5d042a2de41ac8b6d006e00cc01a802f16ca183401c8b49075e2d341e783c716b223f46a78ad1159e08946bd8da919ae18f431f83b709a21384068835d06ce2da45a8876f0f5a003c1d288371e9a2df21e3c3c716c20d645b6852916ba0ebc5a683cf007200bc5b2860d11da08545bc83e916d21dbc3f5905904963c3c71a43e996ba08545bc803916920ebc5a683cf005e2d943068037006600d447c8ad1159e353c6bd8cd7044a18f431f83b70f1603441b38b51001e3b145be43af93ea08546cc8b78807308545bc8039075e2d321e5c5290ff232dc665411d8ff214a434b811c80730f1c5b0835916da00e43fc952d16e100e65ae83cf005e2d94306803300722d641e58d7c879f00bc5b286e512862df21e3c3c716b90f2e1ac8b6d09a213846bf8b68878f198c10a92d516f10d6601b803500720d6456b8acf1542335c1db88d30f7d0f16344916a875f23e45678cd713e90d6610a9118859338e41a3421ba226093c7c4421592922e020b9c9490021029607d8d0d058201341e181f31c62352c0ac40a391be1dd43b98454814323f474f91a4813f03ec32e87970cc2238c3d69027286902763f5876f11e214a46f587e10ad638d410a85dd09460fa203dc3692e1d01e66368e6717a501de16682c502fa05cc2c3807480db1eac25e8d2e80b33454a9040578dda41c202ac015004200cc4cc40158ff6029402b805900ee01e403d8055002a5e4c47c8ad7157a028405188b510720d6200ac015075e2ed4164806d17621dc447c8ad7157a46cc437971d105d01b604e806d17121dbc16488f915ae29243f6937b222102760368b890ede0b247648b8d013a027c8948b9d04362e1447d80e11bb9086e0368b890ede0b247648b8d06be005412f88fb159e2b6c66b897f076e042488e8b9504360d665e0894317790bc625185290e150b2641b83af176a028405185ea833f1a2427d87d11c71005600a80a5875e2ed200ac8ff15b625fc56b8abd002a2e8405280a1013e46cc4378bc10e5a254449f8f2f172900561788b9900f601e403b805900aa015c3318015215a3544b9b401585e22e6404e80a3002a0b2446f80a500da2e2428487e50fc221bc3f9819f17690b261788b990cc602940368b89013a01ec03c807700b201540518057078a5e4c16488fb15ae2b645248dd922225dac2a6835909a214245c2869f078e1fcc5da819f10de1f943bb8bb0878f0eec3f0877908a90f161788b99014a027405188fb15ae29242a6806d17121424289842f17590d0e32a865f09fa13d40058d9085e30bc41a183af929a2f021a1cb9500da2e2405080a3176a0ebc5de88f915ae2b6c55e897f116a086c41b883906862e321d7c94317810eae3e8910e871f231c32f434397622ea4402897683832014128839f11c2368471840a5814a07041788b94838323ec6e796a4814b26cc0528a1c82ef05dc03a40a580f601e403b805900aa015c6c28a4b13962f0491488ef11da2e848568359170a07044a18bbd2ed6184c0368b8900f601e403b805900aa015c1a197930ec6029465d8bb50756202c73489a4868723640368b89128e20145ce87a70dca3c0a17cc6e51d21070630988d900da2e2459f807b00f201dc02c8af700aa015c41b81c111a60d7c1b483ab06d62e343368eed0a2e2e644b8865913a60d0cbc941c1906e0284051943d17520be40e04359813a027c7e0434380da015c47e8ad11976377c578431b91b61a7ca6380f9068d0c3637091a685f3212c5d842c185da0b02178c95117810bb69d0824301e90b265ce8b9911ee138436842c181f64e8412694c680db1e1c5dc88f715ae279403642b981c21c1210dc4232b5d01b603b807900ae01ec02a805900da59ec856406d80f601e403b805900aa015c0369794827713b432b40a58142028c3a8406d80da1ddc3c38bb9014a2ea410d8bb510964324112813a84370284051813b11f2089456b87a9157a3802052c787177202945de80a1014623e456b8abd0436473c5da421b81421e1c5dc809d00da23e456b89e50516097c10d8fc6843b20dc2f5421b91da2f020c2c84b100104ee47c8d5d21d102960528ba90eee01b4429813b10c605bc3868e0482df56b40b7886310a61e9c8c483590b62580c7c4969282df4d84b33413b850201b40528ba91e7a0f1a052c0a512a62ee2052c0a512b22e52052c8f5014a2ed43c1806d0eee0a04050809d0146121c47c821b15ae102c55e89e5116a46cc0c290e9051620dc437822504be20b4417892b0fba1f7c2d988db11ba239c26294210bbe0e941ec821d01d902964a08bc080db04ec5dc87ef176a015c02c807700f201ec02a80a52f26) (ReplayFast.packedGroup 6 0x484c068879109a2159a530c1732115296641c833924d5293e7ea870a948b131452248c380a2230a525ce1b18fd29162959708944f2b6c4bf9403114e064a512c93f11b23e3a50ec3712561249e46a8d3b1c4a249a0aac1f327ee055250dc8ed012e225c8974713a31e13f404845d983fe4bcc4b0457189f615c42ba85d91cb6490ca11421b900a1c4c10d419f900a46040cf821b9b62086a50cc0f50cbd1f8e39f87e29423187c8bb4a0d8ee2334a357c3730d5d280e1e195229403023432d49f78eee27da0a2c0fb028a530c07a49fdabf233f24fbc88d106925564aa83d08d1b1a3402c49f58cc219747c494f701e9056607d83c30d460134a9a946502b105fe3bc817e85db238c17649f18a5e421a4f7c0fb0786094451849e791b6270407a49cb8cfe533c8ed432b9bf6311a17bc2f70655270613983ba936b01bca2d82f31a6126ce7f6881e934b1eb48bd87ae933b03f446394b300e9266e46f948301e9266612888052225265e3b891890f59265623e91b89327114c3d649918ffa444a4c7c0f9036526360ed8e4293171a8c33049778efe20ca4bace311a6925ce3b9877501d925c63e893c092d7090c0674969a6d25d1a4b3c19b0aa1259681589188537055c0aa829b07a5258e6578c931ab232724adc8732c8d254e0f789a692973ba433f49418496480a49ec8d3159e335c411862f1fda121249dcacf1c4a2b5c5508927aeca19b2490c2c300e9247e27484848bb7176c63e49139ea231ba487ccff07d1242e7eb8c5e920f242c63749039a76335c7794901896e106247ac4e11a721e34173880091d711f420c42bf858a01ee9af8d3e806700cc03d40158066005415f40b5802a02d2474c015120d219e00a886691af00548b2449d8066005424e48cd806600547bc48c98066005458948bf806600547cf45f7806600542fb48b7802a3f7a458c033002a448a26cc01500661362454c033002a2962450c033002a343a44cc015113122060198aa690d300548ae420d806600541064863806600544f7409b802a026a169c01505a508ae00a80330455211e019801514f9208e01980151101208600a8033281d207e00a80331775204600a803314892036019801524b500ee01980150075200e00a8e8a90030054b7647fb802a289a3fbc033002a4c623fac033002a3d9a3f7c033002a3c7a3f4c015006638a23d0c033267d1e5e00a9442875b005401983ac8f0f00547224751806639e238ec015150d1c2e00a89688de70054a8946f18066005475c46d1806653d22bec015006615f2367c0150de510b600a842c8d9700545bb46c7802a00ccaab46c58066005483e46b5806649fa355c033002a529a353c01528911a8600a94468d3b0054a384695802a00cca004611802a1842218c01508611a4601990ae8d0300cc99a467d802a4d6a33bc033002a4bfa339c03323f118be0198a188c0f0054019921a8beb005492045bf802a481a2dbc03321e915ae01990b08ab300cc87b4551802a1bc22a7c03312e1002601980088a9b00cc4b344eb8066005484d44e9806625aa25bc03312c9129e0198015198112160198015133511f600a8033132d11ae019801512e9115e01980151321021601980150109115600a8972889b00544c94063802a018a224c015131d10be00a898c883300544c543ff802a42a21f4c03312c50f3e019801514490f1e00a8d1086b30054662434f886619da150d4351d1a50da14fc0150066144c45f4297a86a469a0f7c367185104a66148c1d0206306a079d01f1e3903263fc877701e5029e4788163054102864a8801380261a5c0948dff1a52257c4ac8ed7014252bc30080a7094e16ec04e83c6814f37fc4788529014d02860098697025237fc4ac88f10a5234a44af8ed70142029e14f83c6814314a469486971bfe0efc4af81fd007a2becb3f9353089a0324251839f205a091c00b8a1f014e101c98481ef255e53ac0504129877e004c0fe86971dae23d414b8723069e04a457d94af01920d6433e83a1027e15c481984572da50a5e009895f12b23b5c14b843312a20f3c3a280c9078d0f3e4ac8013077e257c14b843312a207f476b8697007a0f3c30086030ebe23e438b872b15a2155423784ab190e32c457f911b0072341a1e7c95900260efc4af829712a23b5c1e743dd9e9e323214bc01312b23b5c14b94af07ba1d340648951078d032634b8afb01910f760098ed712b225446588297295e1a5c01e83bf11f20ffc1ee87171d8e2bec2fa83e887ff0ffc658429792b2004c0fe8ed70d2e00f4300895119620a5c3af871711f20f741ffd11b1b590f765688a3517f6321c6168c9d15fe446c35e836707ba366a14bc01312b218044a88cb111ea1a5c01e86e10b7636b4205874515f6032440892bd052d0fc6809868087d33eb403a4359805e004c34b803d077e23d428485290a420d3c1ac9367052d0d660768ee902ad0d5634b90ff0a522bbcab3877b1dd10a5e97e88f883df025cb1292e881434fb4255401392a2004a01cc31506a9004e29e86a9002625640f7859b0c02257c1f48ec7052e00e4050429786fa121c47d835907b632c488d88fb15a236a46bd829687d3257c4ac81ef0b36004c1be84870a7a1b8438388fb15a20d646bd8da907b60a5a109c0151b86084a14bc015167632c46348c79052e084c6d641ef8d52))))) (q (q (q (ReplayFast.packedGroup 6 0x51c6098c7717ba4f3c9624147a7ca371425f91d711f62b446d48001166a301a015c02b2a2105068249222805700ac27d8cc9286a1a6c330402b91b61f4427d8cc90fd638d45b5825528261dbc6fc8649005613ec43288b901f24a22015c64911b61f4427d87eb1c6a2dac58688e3044a1dbc6fc8141160a25548a1873b081225644a193e5005603446c38cae82831fac5b587d10ede37e41eb894912ba2cb40a383d1029605240a0856924990f5e27d8cc90fa2236c3f58e3516d60954a0992af0c920344240861f0c4603d4471876f1bf220dc39d87c3028e2154926832907ee03e40d3857f07ae4f9465884ab1f3a00aa0a3c64911b61f4427d8cc90fd638d45b582552826120430f862101ea1dbc6fc889f2db2178c8aa93ab07ce051c7da47c38fd613ec71a8cc904aa1dbc6fc839914365b642f193ab1c8215d40a387311f691cee32480d10fa213ec66487eb1c6a2dac12a9413090203d4112876f1bf220dc69183270e7615d40278b0501f221fc926889f08ee11ec3e18cad1882304c615840d0f891f0e09287c28e7707440ea90ed01a221bc58688370bda390445c83f7080e1cec9f2847f12b232c465792252bf52dae27d80f5049638d200ec3bd00391f363ba87cc96d309143f693f2863f21e446741db83b60c7a500c0f50cae196c27b8cf700e9088607a8a00818f4edc477893f105e0fe430f882f105a5dbc110808709ea031c3424b659c6204125a3c837249a3f8c07e92448b431ba42d0495592aa2d1a593d37d0cb6195c07780f909fa1dd45934b619b5228d47a540a38d46028a5abcbed005e2fea2d0ca7715ce16825a8c26d08ca0eca58ccb190dd21b9458b842e96332c7c62d862b8dda10ba2e4c14f02e63f8c641423f95b625fc5678cd708ce0364247414f82e6320c0108bed18b62c7c48a8837122e20e411f8b190c5631ec0a787712622301c128921f0f5a2014b0183ad0d4e172460f83712352128c70d88ef190d2c6611f883918f620dc0b98c8300422fb43f690eb2622301a11fcc5b0dde2c7c37688410892274441c81731906008411f886704760d8c31bcf9b0c6e32ea52ac8a7116206ee24681bb092900a65c587bd0892080c014437f98b637949ee81731906316c0708d7b163e190458c80e11af618fc37786ed1b52379496784491476274421789c508320dfc1c491f3040e12da1bfc8fb15b237640708de51af618fc37786ed0c82108c1bf8a371d5a0824273823b0e0a267e8d78dda8b93267c62c45c784ce3d12010cb51067223e456d897f16ba2b5c55e8b5913ca00845678e250dc22d5c19a90991d26106421785ed122e271452a849503c206ec0f485c916c2446c3728b650b8e17bc8b18c4918d61cb4347875e96cb2d9423e45c994aa19cc2e48b65861e433c2f94b61867223e456d897f15ae2af45ae8b571d26245c24a81bb16b227940108335085e27140f481e10c56106484c8acf1c4a245488d8b611f2e3164334866b0b8e04c423e830f1d452d862f6845d0dc21cb43af8fbb0d1e053c62285ef008a0c1c23e4b5d884e432a5abc8f915ae2af45ac833913ca00842338b5696b320fc8044021804200941464b578626117447c8ad11b522d5c2ea847d232a10622eacc5b122a175443885d3029e446c081862b1f761cb46354b5791f22b3c7128ad7157a2b446d489150dca2d347a98841083210bc315847d116217542e9814f22363eec3968f970cd231625a8c8f915b625fc5678cd715ae2af45688da906721234a0281930926245c7498f530b4a172c3408b17113a10642178aab138a2d4403f81b90772099c43b468191f22b5c55e8adb12fe0ce424689171d263d4c2e585a50846124c0c99405159e335c5688da91af61b9458f889d085e11244e289ad16a2079406c88d506d61a04072928696a323e456b89e515a236a419c81e9169a0c448674b4d914a172c48d847d084a10625a4c1e909292d164209355123512fe5ed8c2918ca320c95a8c10803b094493d921f28ae1eac41b85bd11c638c4b2284ef09ea4dbc25f84bd020201449b8957f056a1b744ac903506a25b64445895d1962446c00e497392e654c25a0c8931a292cfe189881e96670d7c8fb4b1986be12ca58ac7fd09f61a6c30283ab0aea093c0274b13906e2c4c8a18ec511f21b845688dd51b5203d448d93ab081629bcb6c4b138d3613ec5698660960b36c407c89f487571ff427d869b0c0a50d41d592889607522489e8d2d2b592bf613080992dcd1a26344956895ef093c8894acd959a4272577c83f193d2b9611a93dc84f709ec13e9175064a418a413c0d1104d2b7601380230c852b0e003857b25a12ae60808a6e816302c40c6816c838307046bf84f9295d2ade3068d7b1b5228d4492863d123a134c0cb8449083213a452691fc9563296c4fd9096954f13a44f64aa382fa100a52bc4e30dc63a42235c46b14ad2a1e2f9806314ad0e66017877711161f743ed85270a460e6418ec31d27c529f600d852d11da54ba538c7730c5223bc78e437386e637d2535c46508f9240606d80e31201276e2a789da94d350544528e508e7b0efc39e489b8a563e62326c9f501a2237c32687ad1256089420587c4814713ec0518f0690ff1dd444d45fd91be196a2b3c27f2e3a21fc41741d38a4e17f42b941cd846a361a0adc1cd03a6056a1c6c423071a) (ReplayFast.packedGroup 6 0x31ec19a869b0e8a443a19ac949190a05cc6418b1f190222e461a8a610d42307c5678e2515a235ec2dc8c6b0e2e316c7cb8e9d02063a845e8850902121aa44aa874d0e9e0fdc5f68021066a18fc63d8c7f01a21dc478e855e87ef1aa445c8c3507ee013463d88050ae52556642817319062c7c64088b9186a321c2dc8c6b11da0eb463e49499286321a49bc74d119d16e63968c868b0724dc6434177990e1cc44498c7e818303d403884fd0cbe2e1c8a180c1080501de16582c500ee15542c1941f02ed04862dc8120928b11bc4a2493598d62f4483d8fe8925b210c21748b992a2321a44fc0d11bb521fe06c81ea83830ef40e045af99d6350c2d791a68cb311544e445c981ea36cc110401f95a220e400f8ddf21b514fe12889730cb112264a68c86845b04542fa418782e6320c58f8839113e17540c388f91a062af45508763000e09ac1b48ad1159e4f4c69b8fb71bde36a466b822d0766119c4588a3909124b742e4879910fe18cc29f84e48913109c244842f0b4622d243fc83902e6320c44f8abd1ea62fb445a8d031a6e081c5df876310fe301c1128c8714c22b445678da919ae435460f8371076e0ecc08484890b924e846d7907a913f05cc6a08c8290ff20e41178e868d93119c25345d582e6320c41c8b1f0d4e307c63e88fb15ae2af42ea887f239a3b3c2d286c890ff05cc64188fb159e335c5688ddf0ece22043c7845d045e321c6038c7f06e2201e3bb888b0c93201c7dd45d598fa05cc64188fb159e335c56b8abd15a236a46ef8b1f0d4e307c41c86490b9631fc64388b50eee23b40c382010ece22043c7845d091208bc96e8c070baa0dc408248079f1e0b2c3984187963e05cc64186a7190e23ec5688da91bbe307c41c89150f06228c6668ecf180e0dc4364859b0f3216943b08763030e489463e8c7f0c924d8c5af85c327591b2658f817319061a9c60f88fb15a236a441c8ccd180e0dc448d842508163b3c0cd8ad7157a2b3c66b86c92526377c21789d7100e34dc43f826f0766122423388af169a22d243fc173190623ec56b8abd10723a4c7a985cb0c91201e24388068d9305cc64188fb15a236a46ef883911a63b3c48d878f03361b22324c173190623ec58f86a7183e19242118c0706e221fa440cbbf06d20eca43fcecf11f6192421284270846102c5678cd715ae2af45688ddf090e20e43e188d306d21e3c3cc880790020894140947f00411f0e41c929310ee207c5568ab508ce10bc4ee83b316b21cee5df826e8d9305cc64188f915a2377c1728839163e234c103836b1d9e1e34406879912cd19263648ad08bc7065c2164569900a1dc474c45538ec21d8c63d88051d31147622f840d14c22b6c4bf848f06c22b446f28389032229cc72c8a1507c62bacb0244bf8ed613a2257c1731906362c0b98c830dda12bc7778c06895f1bb46dc8c1f190e05cc64188fb15a235ec37688ef095e0dc430489191086292c12444af8dda3ff431e44818dda4e0c47d85ab2c962b4223bc0d50c81007e41c81731906377c6d486351af608943198b1f124a246c270801f1ca2102c172863d2dd203441c287670eca301c4008677074e008406a8c35077e2f4219acdf102e6320c63588f715a235ec02b8acf1c4a335c56b8abd1b52377c41c8633163e0f9c76780210dde30d42408e8721b6246c469876708ee0b840ee83350bd63fb44ca448182e6320c47b8ad91bb22b3c7128cd715a2377c58f8229046608d42248c0708ee39443c68c4909b618ec05080330fea4c045e8447791a61d940ee87f487ef05cc6418a6115a235ec6d483f71072377c31a8057159e335c56b8abd0c660a0458f83e708ee493c21285c888ef113434a89d315e207721fbc6ef25464b721f3cacf1c4a2b5c55e8e2324b23e1c91243a382e6320c319825107460e7c068840b0b92392a1ebc02f02e6320c58f86a687a3104c0b98c83163e0ce46d688f900422b4456b8adb0c6636a455e897f232e2d641bbcb5d0aa10c963b8802f02e6320c58f837112a230d41d688fb18b62b5c5678aa119ae3894164825105822f443c38b47128e3122164c3710ee21ec4017817319062c7c5ab829f04f6208c62496d110de13ec34d80f5020a4e4c1644255993a00bc63e424998f600bc64941dd822e0ed40e48ea083a31904b7480e4800b00ac3f5853d18d200140ee89a303a1077612487eb0ede23c489f85290c4e1f8419290190d0a47fc36c41d197be31e40888c1501c20044657835f0f622ac466b8e2502a22ccc55f93050cda07242428a410a3a12bc6c74005982a00ac6348bdf01c20044657835f16761fac3d8853d190e2bfc0e88ab11c4a077463c8111157e425459993050cda23242538a410a3a00140038d8d110107763f5802b18d20d7c07081d10ede23c489f85290fc2097c19283b7021253e49a941d199ae2ac20a5c3771cf5051e49a81468293351c29484a30d09051e3b787eb11da07740158deb2a2e1f6c7bf948f04e6148c0ec81d108ee052c47180c304aa051c403804d02910956291802b0fd61dbc6598251243e1ccc2a983a5269a1d7a0a5c8ed0fd61dbc3ed8523125a23b4a8b87eb0ede1f6c7bf948f03b2074423b802b1bd6051c02688ed100e148c13987eb0ede2394060814982a60a6c14885531c69051e47687db0a12250c23b847b134600bc22e894919f6)) (q (ReplayFast.packedGroup 6 0x87645c8c3502e6320c00f8bed0a82012c47c8ad713ca097c7518777067218cc6248ff91dfe1f2c2a2821d105d007e4a4801e895f0b14386414f844a09343c7870d1ce5007e45c8c350a8232142ea8173190622e461a804b190a23e45688da9064a094400f8c49100a053c9cf8c1f25c632cc26884f923c203446438d8f11de182478e414f906e4b8c90f401f84a205cc64188b9186a15040258c8511f22b446d48d7b0c66007c41b814f1b7231fc60f877106e21eb426886452d5636b200fc173190622e461a8541190a23e456b8abd15a236a400f8c7d273e157c2578c7f0ee2176c26344af917230d402581731906150464288f915a236a42f5801f18fa2b5c55e855f273e307c1b88325095e094456c8dd9163e22bc378891b08160e7c1d283c301a212245e845eb8dde109c49145db983e0c944378c8718fe23bc78e88551e2e128a263c173190622e461a85410096321447c8ad11b524e7c60f8ad7157a007c63e895b064a12bc1288ad91bb22c7c8f0936b01a20f0c5e88bab09121bc4263455f8bde21c445644c782e6320c45c8c350a82012c64288f915a236a419284af15ae2af458f85eb169a22ba244c1e5021a04d200fc32502e6320c45c8c350a82012c3198177163e0f2c4788c4911ee2b4456b8da9157a252464284af003e31ec3b78d7f0fda3b242de84ff106e4724443886f036a22bc4568bab0bde1bc200fc54102e6320c025801f11ed0e8ea93867a86ff1e3c7288099150d0dde89e86e10e1a4e0c26890cc864b160c19281731906012c6358df1117230d42a08633163e23ec5688acf15b635ec66b897f254a50141bb8c071cc212041bf95010cb25d4a1bbc1731906012c2a08b1f117230d463588fb0d42307c6438adb12fe2b3c7128ad713ca2b446bd818718f60c946f8837106ee2fb419c868121223a242058c7f01a20e94112828704be099c1318c7d11da33e4878888b098e1424897866d0206170c0e387ee86ef05cc641804b0a822c7c45c8c3518d623ec3508c1f06e2321c5678cd7030e31ec1928df107460f0c7e783b92596097c28483ad0ffe31f2192c541117230d44a48c850baa05cc641804b18d622e461a88fb159e389419a846506490cd60e281c921ad0c961928949190a15040b988b90096320c61a8c6b11f62b6c4bf8acf1c4a37c43198b1f029e1bb41f384a708fa1fbc4e18e970dde1bc458c842516910c960b98949190a320c47d8ad11b523d544a48c850a82228c0b988b912c2320c61a804b18d623ec5688da92706134463f87711c92301c0bb845d1f7631f456b89e50f5a0894128927717d906667c58d8e809722e461a817319062c7c0258c0712923214211931106be3bbc7f18199223d012e0258c7b0912320464388b9186a250c2af404b98b6122464081731906321c4a18c85066a307c1b8804b18fa0c94635947d11de292a192cc85064a31fa025c4891902316c6438943190a05cc64188b9186a39b40258335183e0dc45308adb12fe2c7c3b788bd276e03d412585db0fda2fb419c947f08164da46d6859b06ed176e07a824b0ede0dc44f387ab28fe13f49b4455f830e32122a9d36909fa1eb4125839d14311466343834685930ce486082351e1a3d4a0bcc0710d3e03e433081790a0107661d283a106e6094407a970a8097316c2af8c7d0a8205cc64188b9186a1a6c47c8acf19ae321c025886f03b231ac1648c1f0a3a37ec8bc8c0717a202945f642c982e6320c45c8c3511f22b3c66b886f18fe0764635887310e22b6c4bf869b02ee154c22e8519022e044423e89c3128632140c38a2718f607a42b482c92a02301a2eac18718f5154e34d893f20c6237451282c5286a04ea28ccc6b159e335c1da83b911a623543dc893a83b322e461a817711de36bc83b893f021207646cf93d508f2307a025cc8702e6320c47c8ad715421a6c0bb8b1f0096154c5f6826710461f0428485d4809705cc64188b9186a23e456b8aa11f6e321c56c8dd9159e389466b8ad10d3614f40bb8b1f1ade3abc3de850917da09b42ea86632c5e14643fd8a3706be0dac60385f50a9a02944c28bd10096581c74b45d582e6320c635947d1e1504ee07a813b140116e64028af68abf22e461a8c5b005631ec4a4855f1909160e4a48c848abf061c2a0c48919010fde07a813b044105de0bb8c86833306642d682e70aa105de4a6817687af0b2c3b88f8e866b22e41eb8c3482ef321c0b98c83117230d464085b918d61c5c58f8335189223fc56b8acf15420fdc0bb8c7b0baa089e4a18c8482ef321c58f817319061c5c2dc8c6b19020cd462488ff159e2b5c55083f718fa23b47128cd702ee1dbc1138bd1126a38b482e43f79c4a45a4289919b0cde21c44084227917230d438b81770b7232046438731066a089c34f81731906312463588ff159e389466b8b1f07ee19a43048943190a1a9c60f93b90e8a2a6a1fbc8b9186a1cc42dc8c6b02ee14242898c7d20a61dbc07a87e504be3df460f8a6526c61d144124227989231ac0b98c8311fe2b3c712916915ae27945688d7b06022c7c62d8f971d3a040c75085db0a12143c08b811511da1dbc7bf84850fca2fb44d684e904be0ce475182870a82089c0e84335917230d464387311902160c0bb8b1f1292321453086a1183e0cd446f88e32e9631fa19ac8b9186a32044a48c85030e) (ReplayFast.packedGroup 6 0x79408743439a560d0a480c895120107b647881ec96f723748834b799efe39ba5bac8f116e92dae3958b6a82c723c40b1474380de4e02358c6b10e851c563588714802f1ac400b40198d6200620c4c6b103111b763588efa8b331ac42cc45978d62165a2c9c6b10b25007e36e801e8db31b6400f41838306007a10fc21f003d162e2c5801e8dfb1bf400f47018e02007a366c6cd003d1b4e369801e82eb05d400f417b82f6007a0c0c181003d1b5636a801e8e731ce400f47298e52007a392c725003d1c8e391801e8df71bec00f46f98df2007a37bc6f7003d1bd637a801e8b1f163c00f47358e6a007a2c0c581003d16462c8801e8b13162400f44a18942007a313c627003d1886310801e96ef1de4478801b0a5e4162014c02500511fd646987f4893b008c24e48998dca356a02ec05d11310fb634b83ec926724cc520490f91a6243a522c77d14890f761ee8a4a89b34cdc26c422d8dca47f210ec1170459016e02d821c821f1c6c0874355823a0d52142c61f050929d63b88a7494fb23ec51243f587ea28024aed53913b919564ae8e0680cb1a6c032462591e240321a1c655068500be01786249203025c53e439991da0e62314c0231201029635480a483db18a40f643e191260f82115c02504552036013880c90030094400473f80e6387a292c73f0a491a26331868891371df444d49e78c3e279a0e9c7f103a51a663b7869882df1dc40b74b758ef253ea053c777014d219e0128866869f0dc41a74b718c3e54325b6c0931d552dae30f8fea96bf236c68e4b538ede2d4a333c6a30ccd2d363f58f2c9107220c80741638eee058a261c5b109852d1e1de8d6288eb1fac23a4b2d8d3640e258fc69f2795188e31193488ea71ddc3a945618eee15821e2c61f078914fe1e1853e80ef0b3403b4b1d8e2247b2157c857055d073e0e780f485ab1dd416a4b198ef6351a582c8f1239101064a6804095ff1dbc7644af79aa6381a399ce191c0d1b7e25e87328db713bc8f846d78dae007a210c6db003d0c0e36f801e8417082c18141d98eee10820b9c17303b1258e0b98962934b05cc4d2495382e6254a575c1732ad917660b985d883df05cc0f748e982e623a2094c173025125ee0b9897a808305cc0204acd82e639f2465c17311952ac60b9963c954705ccb7a4a9b82e651fa1ecc17307b125860b98960950705cc5fb4a6182e630fa1eac17307a90f4e0b983d2949705cc6534a4182e632b251cc17318a5289e0b98c74944b05cc6324a1b82e6304250cc17317b523ce0b988f2902f05cc40b4a0182e63262407c173101d27760b98c8e903305cc40c451d8a3a195a4cac2432db926361bc840292bb009c58b9383163502de35c86bf038602da4aac517129317d41ac84650771248e28b89232c5d088607a808d04423f0c32e45258a4a1a5c785493b82e632b46158c9121062fe249acacd0fb517562ea951e9267326ca1d8c909247418443a48cd816a2aca3fac7650ece1fd245fc80b009a1aa491c458d91de342c31b82cb0aaa128c68a858d0bbe3ba434248b989a22e7a415c37915452096a70952e90271cc449f48118e623eea3fdc17322a11fbe31e863f01be20323e5c17319411756a8d85bb0baa4e84a929369289d15c63518570860b0a0c182449b805e007a1cac39509351e7635a809a8f1359fc4c69566842f085c9a8474f806611223a6c9bf0d7e082425c84e88bd320748a245dd8bd217743af43f1858a100420288e106f259d467184c507e11b3e896863082971dfc0a546c1a6d224ca29dc53b18511a2e463834280230044657413b9f1204ea340c1dd094d19be871881e8687197c1a184fd0f4a5a4a31bc77f1e2d02ce05990fa8c4b182458e8f968bd7231c3ce91ea871f237c32a84fd071d0e464708e3107223f122f0c8d10f12363a2edc449101a26b40e845d581f657ca2c1c4c52a5d15063b988128a3b13449e9451b8f6e19b2263c36509d1108647887da871306441c443d191e21ddc80e8162864b1ef43e087690a350a6e22b8a8285131894774422788660dc41d283a1077a095a0c3c77f0efa20ac2f085df05123a9a0bbc4a3059a1a2a025cacf19ae2b5c55082671ce2143425b836b02260eda00fcc87044e0c9402583d117a2321c0b98c83117230d400f8c070a3a307c0bb83cd0d26016425188df06be23e45678cd715a237949de8c7f044a3eec6a2814a809705cc64188b9186a150400f8c070a3a307c643832511de23e45688de502ee0f445e88693128632140c38bb7277a31ec63f80d1044a4b8c025893f225a047c0f9867f0536052c251404b8096007c60388b9186a05cc641854111f22b446f28acf19ae321c4a18c85176e036c9de842306be31f456d897f1b521174a02890f0c6e24721e8c01f180e0d7c0b98c83117230d4643804b25c2089a10ec8f915b625fc5688de500be108486980e30f8a23541b183651b1e392c27084d3032a12dc24a89cd067208ea010c8f915ae29245688de51af6377c66e84e1119a5bdc6c78eff01b622fc367401f990e0874010801f117230d42a08c7f04f60dc419288ef128632140c38c7b0d82386a10ec8b9186a007c5f68541183e321c1e88226804331fc2c18371064a23c400f8bed0a82012c3198177117230d40b98c830042061c63d8e1b1eea1824b6882cd043a4d4c89f956329d5))) (q (q (ReplayFast.packedGroup 6 0x12b674a8a1a87331decb3841478d2211220a1c6e51e29049647d8ad11b523f6cb0c407f98ee050c520400780fe25444a68c0f14362f8447c8ad7157a2ffc19c8007028e22ba003c95117fe250c609807f17c225346078a1b11f22b6c4bf93a317fa303409280070036012c476883710721d0497b85831811051e03f8951065a250c4a68c0f14362f8447c8acf19ae2b5c55e8ad11b52377c6098007095a012c3d88bff160e126c762891b1ea6019c37086e90dd610942e58c030892188c01987c318110496839804a80ff012c839894d181e012c0038779095a23b44a88bff14362c1c24d807f0fca2a5c5bc825f1812250c47c839918262b445678ec51b52335c37486eb1236204c212845d089200cc1d9407f929a303c02580070ef223b44a88bff14362c1c2968943182623dc03f87dd04ea1a845fe8d21102501fe003804b0a5e3014140894d181e1fb403f8c08800f2e2402588ed12a22ffc583849b000e302409287ed1286304c0a38c01170a2b445678adb1af6335c4bf8c0d111606fc5bc951708ba097c1399405076629d41b48a6501ea300c3728ab71621051e02587ed028e30340dfc8ed0ea62042092c0071812012c0df87eb024906fe0df88370096001c604876f1146126c606888b0e8220bc58684e50b2616c44d244e58bbe0f8618e90f0837f286c47c8dab000e30240df895117fe2f8419c8a1b00962c1c24d88f915ae2b3c55e89e51c4a3a4c7a985cb0be2250c609891912361b943758dc5084a300c2268379117a274c304947d01ea080411e828d21c6150c02a871b0cd106fe50d8be112a22ffc47c8ad115ae36a455e8e931ea6172c4a18b072342304a003cc0d143625445ff88f715a236a4025849b1116250c6098ecf21aa1b945fe8c03037e0eac602800700fd0eae3968b6b075506fe4a88bff143623dc5688da90096250c60990d517fa222c1cc825f037e43c4602872d0a620eae68583cd0aa90e6641c85fa837f01fc0df849b0c26286c4a88bff11ee2b5c55e8ad11b523a4c1f3831100961ec44a88bff160e126c4a18877119a304a0dfca1b12a22ffc73685fa80ff126c3098a1b12a22ffc47b8acf1c4a2b5c55e8ad1146a36a402587b1160e250c6098ecf1cda20e405a86e90dd60f9c5598063085e294403f8877094e473438d91a10cd645a40df914a80ff2b3c66b8ad7157a2b446ef895117fe01fc34a40078936184c50d895117fe23dc5678cd715ae279455e8ad11bbe012c3d88b0706724bb493c828b1286304c0038ecf1072234c37588af07ce1f0a003c613143623dc56b8abd15a236a46ef8b0718263b3c41c8b590dca1bac1f38f530f1a1514003412587323032063c0b309d1012e4a180c7181225346078c131072286c4a88bff18161e54583849b11f23b3c7438ad115ae1b9437486eb1bbe36a455e8aa1164a1e3448d8a17084a10bc20c84a7000e04940258800824b031c50d8c0b181225346078c1310721e54743849b1d9e1b9447c8ad11bbe300c5df82071ada4b042848c0511de1cb49a24007889228ec44e84e5000e2002063c94d018d028e092866710ca028a092cb150756217c4c840c7981a04945fe89431826031c50d895117fe303c6058b07093623e45688ad71af636a451a8abd15422e2c7db83e118060eb43728b351756135c6028ec508161064477872d106e29343f193b90c8e24fc896882b095a12dc1168b108c8f23bc6908647112232e444d47e3894605dc6908fae87c3286c24d83e1180a23bc396947d0a571a1c33d864726fa13143a1943487c32b3c7128ad715422c1cb17882310422f84600869b0ad104964a88c0f1286304c5838a1b0d4e2ffa063c943143623e45688da91826031c6078c0b10e621c450d895117fe2c1c24d8adb12fe0494602871b094e0f84762891b0dd21bac212842e87c3229c420883f085e109c5ae8dac824b031c6068771181e302c439887110de1c5c477893f08ba2b6c4bf8979182625445ff8b0709361a845fe8d21024a300c37282d31232129c4539682824b23bc3438f05276e14ac1bc40c7981a1dc443789510936031c0928c0511de1cb4347893f1286304c5c28ad10782300c3f18f051b5e34841f093de87831b943068b60824b031c50d81250d521a6c47b8bc514ce300a092c0c7181a21bc50d895109360f0441b885300d249340338c030cce2c4c09243c18ee2286c41783c1180623dc5688d7b09362d6c2688e910dca17ea5adc7a70f5a201458643c18ee213ec2b48b5a818f30344378a1b1816126c60083c117322e543b8882d010e20bc39680c71e16580c85984a297330f046008c0d1436302c24d883700d2215c92688551e7e3014477872d1732019c6014b99a86a0a5c544940c8783303c6058873181a21c44378a1b12a22ffc583849b078220dc034924d11ee062c5688acf1b52389448c891b0dca1ba42128c03085e1a1c34f84a7180a42545e243c19802286c24d83c1172b3cfc60243c18ee220bc41688ef0e5a1a1c49f96032ede0fe431b83c097231b1c6cd4b8d959e1da47128d3b10412e264a68c0e927b045c49e4b8591f6286a5c1c60d24aa2cd20a0cde90281169e45785a711652e060fc86fb0ebd1fd646887f480bb017c02e425b8c3e096a05bc8d5016d249e4698926948b14bc522409f8d3e027a450c51311412df63069020821f) (ReplayFast.packedGroup 6 0x21ec5f085c90cc2236c4ab918b103232944bb8fd907765c420f3c48d091e07940f3445391fe2b3c7128c5718f2114628787191fcd0e4eb758c2683ff250c0c4843f00162f6c0ff8b1d0bb907fe0c48ca512ae002c42c8711071e114421f8bdb0bba2ca4229839303fd177647f8acf19ae0a9e62182a717bd0d0e47886ae854f30b46fd8c788313250c3848189054e00dc07d83a5044a0d0c3518bdb1256198441b84d105be324a153c709054d16762c98834854f25c4b6280fd03121a6c15393c885bf359c3c942cf91c62f1407a42a791c603d42ee94808523007c85f86d883131c240c4428388f600620c4c94312e244f4495884d17c25b1407e8b29106e01bc0c5807117b60df45e880f50cb6197ca1b875b0e921e6c8c584bd03661b5c0c48f1d052223ca0c4c15f09a223fc5678cd715ae2af45688a351bbe48c44c9818901260b3c488886f192622bc45687931102420416f878d05062004468859d0b4a1afa148c3710d8247845758291054e17a43ef4971928632922c5c58b12e12f8607d869f15962f84330499387e6309a4c5cc930e6e3272430c0fb13150e3e005843f1a56218427e838f1326197a5f6c5c900e92f86260931c97b7250c0084bd1803638c4b6280fd178b0e942eec3a104860f620ffc61f0d0e195c2e4918b0efe410441688f122ae3c240ff85dc97831d044458934968740ec71583a4967f187ca8e498b89ee262a56ac44f140521ee1768aca8cd3228c34d870901ea238c46d88df002232940e78959192623e45688ddf048a24ac41b93d30f26430464e822517f609cc3fc8223103a1f72122cde518860df407a88e311b6182446f840b048a034433084f7291230b48558e59168628dc1128bfb0ec6327413987f904461f8456a887a848b384400841cf994a004442981cf18ae1a6c27d864c839f32940e7913d0816214c4ac801111f22b6c4bf8acf1c4a2b5c5248c4301ea51f446d8609167e151c2a586690cda17b438b8bc1091e125419c8bfb048a52349184bc183c204c4aa2875e967f1e0c1be801111f22b6c4bf8ad713ca2b446218ca504021424289850f0a163274a7e8bfb067242440dd8b3f0a863a8c146825f061e08940a5848521561db451b4b3f802223e456b8abd167e22ca5dfcbfb161a3cd484c4bbd839233820f3c1e70de116c63108bbd2286007c36c85b12a112ef6310865b0cbe1d242d886d6977702cc07346c988ca1b220bfc4ed02fd2ee62c786d68b3316cc2cc42f781fa2bfc3f68d7f09fa13d403a808d04e60bda156c76f0fd614a482c42ab85560ab44058050976b38c4a4d808c91c323843bf877d21092ece8c484e5074d2ec6ad388e32df92eb6471949b01e922262c488328e2709444448712955f1b945574ba9886616e497b89450aaa06046e44ba582f62e848288182974316443be882c8ef71dec79045698ad205825a5c60d14c62d2a5cfc8e10efa060c2034b858b721624a17801f0dae075c5c246cd858a59d44a286cd2ae12d063b78ef891270b2c449882e908f34545a092908d1b279c34647bb9f6e1eec3b484e88f773edc3de87bb04da211a3bac76f0eea25f495c86d692970914139814a8f8b1a4ca7c84a30f8a23c44a54b9d8ee207f45ae8945173a10d45b74b9d83fa2c4c5cd8589292603ac03a4b9bad8646a42aa84a10e521b5a5aec58f0e8646a45ae41df8302077a2dcc777111a16e25cccb8910591b6e0fe86a90db52e5641681071713162403a4a85a9f22a123bac62110261dd419340ef81de4312395c78d0f261d9c172880082c71cac29881632cfe09cc2514b858aaa52642b04b71822e045447440d79c0e11f447480d708312b160688f1281d705ec53781b3094203ac2c8801e85c30b8448d46db809a40445628b692dca148c36d4897912e3dfa4bec97d09412d8603a817b0db12d7658984a11333163c4b8c7250dad1f461a380f9052d1f3621a8437068d1f16349851e8ee7162436b468b8b061b5a2dcc58f105915c60bd801e84371bd43108dd482c31f2c0b0821b12e215c427d88050f56089465980d11c2e30322b8c16104361f344b8877319ee36c4495840b100a13ec3d782250fa21a2c06887cb0f8a30320b0c7d11baa15c40b08cb10f961b84a1a8ed30b7115c640287d109f6266465988e1118e197c813979082c3126c0b08b5d207e15c25aec02b192915c63e58161000e067c1af8c7117ae23e40888acf19764b2c66b87b6833f2014015804d0ae105860cf87cd078a20145b887732dca13ec8be86e116ba36bc0b0801096bb13ec8be88370b7250d2442c6f911092c5637092ad0df10c9e0c186d886330c64193893686db0db4368471580e601bc38a477980361de429784a3099d2c4e37b86fb00e915ce2b985e724712adeb01904c94cf05ec7928182934b1be470242eb85d60d1469f4991898a4562466c7170db1226e1d083a504a20f6239ac3030db216cc2eb425986f2155416382590e69221625086d68dbf1fb43b7888504ea0d243ef88cf0dbe1e9a42fc34d28b51dd63ba8f7290271dcc27a87a68f87187c8534795830643123c5c3a1073e040410b4289894619fc95082888e6b060c20446478c4e04ca320c5410119188e00c801701d9085e7539747042d17ee07090d31d624bec20c878b0ad619021aac7f106a9160e39c87350aa9139636b968f003d)) (q (ReplayFast.packedGroup 6 0x2b446bd8c43194a1c8455487b10eee0e1448888f113822164306813b18d23c0437096e9256e198c47b8acf19ae2b446ef8c43167617a42328467182a0d7c45b96f701b626c44ea86b502323b841db8203046a09ba488c3850e4204ec0628c9318d2315c47b8acf1c4a2b5c55e8ad11af6310c59d89a318f23c04b7483350dc225c4232845312210e1609d80c51926315c1c289929553324c6558c5711ee2b5c5508b3b193a262c3b18df3015620dc41e883b1dc214344fa8419044a080c2b592b701a218a40078c14870b04ec63488f715a235ec3bb88f113822164306813b18d23c0437096e9256e198c47b8acf19ae2b446ef8c43167602cc2f48c151cc20d7c45b96f713621ad408c8ee1070a08fa2f4c43f06e238142f480f293831c8c40d49938e420f6c09d80c5192631a462b88f715ae2a845688d7b18862cec48a89a318f2125c78096e91dfa1b8464e897111ee2b446bd885915b625fc5678e2519ae2b5c55e84530c5a1bc43d0848d107a10c43fa83851dc125c624189928e4304ec0628c9318d2315c47b8acf1c4a335c56b8a4915a235ec6ef8c4316765cbc39089c112e2262c41b883d107627d421786c893eb016cb748c150c1a26924e0c31318d22cec4d18c792dd20cd440f847d01364f4a390cc570276031409d8c69192623dc56b8a492e5e0f6c56d897f159e335c5688d7b1bbe310c59d89150e4225c464e898b0ec62bf441d88a714d212340c987b9265610c24b8cc4310de04ec6348b3b0f621ddc47893b101e625c460a885900b60d7c45b8fed13572aac43b4721992631a447b8ad71492268c63c8f012dd21c8464e898b0a262294a0a472191ee2b5c524972f10de0f6c56d897f159e389466b89e515a235ec6ef8b3b122a1ec44c988590c5a1bc440f848d1fda0c441af872125da10c24c9c77727622cec48a881b004220943948725182a110c0bd95610aa925de140881692e31c3439186270c9a1b642c4817b00e9120e447888d11ea120a488c47d01361e8247ac7290aa922b63d086f1107a221654388b290371be43bb848327621e7a241c88f111a15540c084210b12206ca4540f39e3a03cc25194ff059a120a43dc09b1099216630690b8909b17cc37888b4904b33545cc479f8df21e7c2c48591291201d4193817b14dd1e7e76188848f371dc44298b5d0df21c245cd858929111d6e39186f90c4e193436c858902f65224b62472191a60d7c1b4879911e91c467be83670672426459c8263092617bc43480d9094d1c2637c892a8d5f1c6c0dc8ea08cd31b9c6774667aa563dd2326c7230df2177e31386d68b6300cc242450f8e1a2c5412992c2864f128419344c78ee2224c476888b07c2342c31b8824882f1fb45a089e71f7d0e261b0841707110f863b8888b105e1d044768bc1237a1fb41f044a58bbe54ba227c7ed13811106069810b02690d8e1b184c6873305a4b2e438f88c24712196c20907d200242a68339155222c445785a710910bbe2ef859285933ba4772429b85361c8212dc59102fd0916117869083ff23c4b3f867f0a5e0e6477441cf8efa161c41641898b12007c0bccba5030221f209dc94312ae00440bc813b0d3e06243848c1519560d7c0ff8c93194a23e456881cf048a19a4b6284d1211107fe34f93b309f6199c6d8864c839f1c2456380d101f2073cb62417992ae05e20e7c40b223d05e60bc8010835b462c9c5883282f304ec34f81890e1232940bc913d081606b49f28c151956447c068865b13ea13440e741ad90a644f40c481ad291213f43268c1482f3329409d812b031218cc47c8acf15b6335c4bf8c1518860d7c0bc9231185a39842068e5d223e0644ba989ab177505e634f870902f25b1466a840b223e034432d86610bfa03d48c5936c835b195c59384fd0f3e522a09dc957002207fc34d81890e1206b459480d1194a04ec9f2838e835b32940ff869b03121c2447c8acf19ae305465582a70276196c33084d10cd104ee8a1825b035a11049d5813a84b75b14537806f027507fe4ab80110e1207fc652844f0c3e2ca4343865704b644f43b8885326fa13f40d6807505de20cc18b859284b7187c32b80d100a206241ea88f915a22b5c6ef8abd13ca096c20581ad170e4eac280945f1f0a129440791091c220cb212dc1890c3e195c02883d5125620dc98e801b097a5b0412d88f1101e44241968c431926315c65582c917f5113e65281ff03121c2447d8ad1159e2b646f28cd71c4a37644d0844f227a102c60a8c4317be315c63c815123e604441af8453076e47d436491e50a99113e0c488fb15b237644d08acf1c4a335c5688de51bbe07fc2278c151886324c5ef8cab18f20a9c0a88cdd212a114c0888465291211f4735859b0831113e0c48ca503fe1c24b62892b031620dc47d8ad91bb226845678e2519ae2b5c55089e5157a2b446f28ddf182a310c6498bdf18ae32ac63c8151059233743c3909508a6119434a881f0be248921c7cc15188639fc61641ff83121c240ff88fb159e335c652844f071e44f2227c18903fe23ec5678cd7089e0e3e1c782a6889f32940c481ff11f62b3c66b87092d8a0a9c310857102f6462ca8486d8877718840d681a30522197a1c7c7090b6252220ffc6210e122ca439191430db106264a1818900161c445ed81ff2a3e218407d838f089e10fc205869f1596) (q (ReplayFast.packedGroup 6 0x389456889a31c460c4219ac3350d5e124a188ce2519ae35ec6ef8b3b062232743b1887303db38940088b3b28de4ca459e8369124e30542fa862d03d90c461ed89150f6200843168859103e0cc423283111fda12340c9932b11a610c41bac2e51ead0c862d38884861f129c23e842f0136138c9e9430b8b5616b474841ed887e1be44d281ed2d8a20740bd8ea683db10fc1b886f9134a5b1442d817b0f3e5d1c4f487250aa907463138cca838f20ec41e88630bf6235472641a38a521a3c1e58b190ff21cbca7c851f202e3aa41bc9613064218c4204417794a621ea005c00b002104be1b8843f1c0a12bc03d4119878e1f02079c8f111c60e8a02dc8f10eee0dc421f8f1d01e6128c166914480431ddc37c881b09061ca439293b1104a1554221817b05965d1c41a859106f1002e652813b18d223dc5688de50042016c0058119025e05dc918840b10a631a43cd843f2912183460a96f717be068c6fe912683471a4c3b8960309e620b4b61970923523ba4a7c85e70d0505de22e9231027631a409788530f364bdc21f860d29f23054b7b8bdf0d2607fc47184a302ee199c6ba855507a6014c0ad411980b63294010877110a632ac62b88f715ae279455e8ad11bca134489387a7044a046440b96ef04a21c3460a949122790466112877109a21e9c62187ed17f60ce45c78287051a2f7c12f85450d2607b45df80ab9c622b047ba400b80b6329401088530f0604ec6348cab18ae23dc56d897f159e335c56b8abd15a228546f28c4316762454055812f081642445fd8119193a071c61681a30c1a363c0058c15215639641cc946101b6298c539832c80170344205800b04a20e446cf939d091e04b45ef41a38ee2214c09d86f90c4e1934391830b0db2580c0d190e6838f310c09d8c6911ee2b6c4bf812f0816214c5678cd716761e6c4fa843f0c1a048c60a96f7091a123c19b845513925d4c730411998d223dc56d897f025e102c8488bfb02321fb49a5412f90a644f46b987088233214c63488f715b625fc5688d7b0f364bdc3068eff0dc244f4702840b182a42447068bfb17be54ac3f687c481573294010877110a632ac62b84d1224e1e9c11280ab102e0944b778c150e1a4ea489e40ab89a2449c112813b18d21374429878311ee2b6c4bf8ad713ca2af45688d7b18862cec48a80ab168230b45fd833921220a340c9840f0a8a1bcc45a405b804204ec6348cab18ae23dc56d897f159e389456b8a4915a235ec6218b3b194a268c63c8119193a10e49928513038e46b402d81d1092e3bfcb7485470a9604bc37085ef227a1bc4205837683a3016c09d8c6918f2315c65588f7159e389465280210232327456b8aa11676134c91888210f35016e63c813b18d232ac62b88f715a235ec56b8a49194a008408c8c9d0a2646b45678e25264a10e40e389a30ee2214c56d897f1542310c59d805b09a2580c24b8eff2dd2151c2a5882d015e04bc37085ef10de44f43788e1d2c5e102c3b5849109d20dd202dcc79027631a46558c5711ee2b446bd8ad7149232940108119193a144c8d68acf1c4a4c9421c81c70ee2214c56d897f1bca310c59d91270f4e089440b82512dde3054386805b1cb244f4616840b0f3607442464119823248c463c813b18d2315c47b8acf1c4a046419a89a310a62b6c4bf8ad11af6310c59d879b02460c3c77f96e90dc244f4702840b182a36ec22986f106ef12540f48a6b13850c3e63c813b18d2315c47b8acf1c4a0cd43d8885315ae279455e8c4309a2449c5a0822517f6114c19c8287051a0c3c2a2881f1165046663c813b18d223dc56d897f188604649a58c2d0fda2fec848915f08160ddc60a411998f204ec4d18c6918ae23dc56d897f15ae279455e8ad11af6310c59d879b024602ac77f96e90dc244f42058f6f091a114c35786f081571dc4429813b18d2310c2689127168208945fd833921220a342058545227a143c5df4021823248c408c8c2d027603146498c691956315c47b8ad7154229245688ddf159e310c59d8ca5004232744c587631dc2044c63c87111be602ac28682030bd220dc47b8acf16760c2c3688c1500b6026a388c8f715a2377c56b8a491542044c63c88370ec62b6c4bf8acf1676229c534973b0a1a305418585e98c1a5ba41b6809a86171be432685892d25044e3b18efd0a2629a2010c119185a04ec0628c9318d232ac62b8c430f620084478811311ee2b6c4bf8acf19ae2b5c55e8ad11af62cec1b38f7d061621643068711256e5ba42828cbb01661d9435a89db01364a4a185c8f7159e335c6cf81091efa0d9c56b8a4915a2285459d86f90c4e1c8c36c86850cfe057c284869307ca0faca0a84df17be21a418585ef021a129a089cca5023200844788777185a04ec6498c691956315c47b8acf19ae2b5c5248ad11bbe310c59d972f10de1ec41b38f7d1b3e3fb412f8877103e1f9455681130a1215645344021985a04ec0628c9318d232ac62b88f715a235ec6218b3b122a268c63c84970bd200820e8c4530de10086b7488f715b625fc5678cd715ae2af45688d7b06ce37ec05981dd0042216422986f10a0a1e84b9d883d0bb50086b7488f715a235ec0108cbb03a21ad44d445e998ae324c63488f718f21ec46168acf19ae2b5c524972f070b0d9c7f681dd103d046609d80c5192631a46558c5711ee) (ReplayFast.packedGroup 6 0x15d20fbc3bf03ee03dc0ae42198e7a569c10c82988abb13d410f428f959e335c56b8abd07ce26cc45741498eee05243fc852911e21ce414745598ee21b342c787428a8f26442b845158c4e160c25f450f8c4e1ddc47888e51c622dec2c8852f10321de42b28788898b187c710900a8293189c58c877711e2052406491ff27fa164418144bf97721b640c0855482071fe408144af8c4e164452284ce892347fc18144838c4e1b5c36c80872cdd096e310825a88d715643c640bb86ce18340b5810b01aa02ea230c3c90db5110e6078c9706be41ba21fc60d200510e64788b6b0d0e187c67589ca8017256400543f1885e113436484a713a60ecc131823a8797117c72e848d03d20cdc32c43a38b1a20ba0ccc19911f62b3c66b8ad7157a2b446bd83e713661e820ccc30b0de6107c7f8409d99ba23ec5688d7b013a377c1d1920919760d944068198878f298c25f8a368747234c47d8ad11bca35ec42c929524121d941c8c6290bc20e2a1c2c237083e3b021bfce851a150cd62ae8f710036164a0bbc37107b21e2a055c77111da222c3a08aff105e0c748789413098a580c05591bc80c31d8c0bb93d30f2220f40c6880100c242620bbc4db101a12dc19b840f037605da188cadb12fe2b3c7128cd715ae2a845248abd15a235ec6ef860d0c5a0f9c3d086f1116a0b8c40f811303d90b8e2328fed11a60dfa005c94300150a561b3838f16720f940b589da838f21e40e341d9a9960392012c60d1af600920e3c8f12445009651a863f01624772011c027004600949ba8b0683471ccc583416f9b862c6a0a7c361081a476472c413b89ba134c1b68418825f136c40684e90d8a1b9c46491dc813b1834373963880bb01148c9400b92ae002a007c1810e521b62005c01100ba04ec007800b2462329404e812f27ca053c64e8d9b17f5053e097800b001e32943b88853100a071cad6840b044a4c4460a412f8016003c09d805d194a02740b7880511f22b3c66b8ade813b1dc4429868f227e1fac29488f1013a2234ad6851f004213e42c9918880bb04ec007800b194a214c3b8805d025e053c78486cf03461e6c429868f03b244f47d7870d0e1e128ca4f88dd07e107663b89489088613e43ab80171ae9071e4958d2d0f5104c619c806106220cd474990990b4e0c8413085f308c211aa030c87311f62b3c7128d4915b625fc56b89e5157a2b446bd833906220cd423e89c314a6071c030840f109a125417381e9051a49e409887b9296d071e20c818d06163d4a0d1c77110a620147c88b02831b4a9c543413b8022003c0058ca50276310c47d8ad1159e379466b818d0fd6201456f418d985a05bcad690a5182904ee0078ca50ee2214c3c1800b0a7a04ec48a879b025e017464e8c4318d232ac63c8c1511f20d7c5688ad7159e35ec6f28abd19ae389486981dd16a2352423e8a53154a053c43787a1061621242f982e2829f1dc442993b1105e1c345ad875d2279029e1af932914c61dac27481150a350176007877110a604bc00587eb197a56b427c84ef29122c0c1bc8b0d00f5003e008800f1885008631387230cf5003e0078c2d192604ec634800b194a008447c8acf19ae2b5c5508ad10d1e0d9c6cf8f7d0212097c02e80a7193a1d8c6f985090d063ddc39140a7a6a6016c44794f880bb002c6528021027623e45678cd7001e30b47be825f1b3e324c6348cab0d1e21bc02d8c9d15be1d8c4388109185a0d9c59d8acf19ae2b4450a8a370c12183c30686110d961be4391864d0db206d40868c150cfe1624af08bdf052a2b5403a405b8a524c2a007cc9300b632743b18ca500421d6c09d8c6911f22b5c5508cab001e258c7578fb717f62b5c55e8ad11bbe01743b1860d167635ec51b8b3d06ba0d7c10687ef182a2f7c21f814f2681003e649800b194a008409d8cab00b63274634875b0cc614f447c8ad7154251043b1860d16762b6c4bf8ad1146e2cf41ae835f06d230540538467001e2fec19c85c70372124a007c43f15b237645688ddf029e003c1cf80d1078612245ef40a790e2183456b8abd15a228d46bd8ddf11620a6c0f6854d0dce136c35e818d0c85016e649813b18d22cec0058ca5004223e456b89e5157a2b446f28d7b195614a43bb805b034630545fd823524f2097c984886f014e3a4c69481c717bd040e29481d880430084008813b192632ac63c8c6911ee2b6c4bf8acf1c4a335c5688d7b1346040c04083e7107a20ec616801118862cec91892a506ce1fd4a374103992600840818011027632ac63c8c6911ee2b6c4bf8acf19ae2b5c55e8ad11af6002c29e8c2d0022310c59d9231254a0d9c0ee8377915a20ec3d04103802204ec6558c7918d223dc56d897f159e389466b8ad11af6377c4d18e2302050c4620884950322065474d41ed88fa0c3c0308176820730b40088c43167648c49528367070a07747f68afd061d008609d8ca5188632ac6498311002231e463488f7159e2b5c5508ad11346008464e8763288207b2010c3db002204ec6558c6911ee2b3c7128cd715ae2af45688a351bca35ec6ef8c431676002c29e8777004218b442c8377115a1c641f39305020620dc41e809b022a173428a812f0fea26dc25b8c1502da08bc97d975f0d750dde0108777027631a40c586e719aa3a2409780e318290c460088c7918d223dc56d897f159e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2544045444388ba3982215c44310723bd21fec94d01150d860058c9b129a325ca9d89511871022e011809d0c66183c0458c1511f22b446ef8e0f193a32ac0a3c76311f22b446d4920b1bbe20e47678ef51b8e246c3cc822f0336051c4b341bf86f23cea045c60f00460274319895f037e1d8c47c8ad11bbe36a46f28e0f046a30546218ccd1c92210c0458f190aa1022e47c8ad11b52333442187631bbe08d46f28fef08920c1463c8687071a08bc045430591fa2b3c3b18613130108d6422891b05ca1e3a0dfc0231939022e34890788047002c0118c910116001c0df89512b7e08d447d800b19222544adf888b0eee2534003809d15a22b3c6d4800119ae246c610883726e603241d592f7237a2044878845d04be40dc1d94235801630dc4a68c8d19222fbc47c80ff15a22b6c6108da912fe246c848883708ba073697b8810837f322c011c08b000e126c04e830511f22b446ef8da91bca008c1b0953b10723b3c2c192cf1fde1b8420c88f9159e335c56b8abd15a237946ef87b112a2073431540c991da1fe4064847b037d073611a92852182234c35a84d1039a34640688f1317910fe63bb88ed21e22a5c12f8d151e850d86005830511f22b445678cd715ae27940458007013a10ac2c68951111631042db864301de36bc1d581092b6a3982077c00b0a12222c3bb8acf1c4a335c5688a15000e126c63b91bd0c2620d47f3866d056e1c5c0848fbb08ba0d846158d2107f23b0c1fe96690a5a03d4077436186c23652321c00b111623b424d87f906ca06fc63b845d0c260d7c5c945b78eee43c454b825f27a22042215c00b114623b40038bf92046328c4a88777111631042db927904be43c43ee88190a46149c1bc833b9a421922182c30501160cec04e43658e5a33aa19dc007093623e45688da91bca00044a68c9f184e25444458c3d0756108c6668c7326660aea182c00b01162534654408b80161ec404e8c15011632c4649953b10723b3c47c8ad115ae2b3c6ef8da900022af466b92cf123610ac1b285a50b524b4c3cc91cd116a1e4c4698309060a0cec4f983b31f7a28840e2846c86cb002c65888f915a236a49678acf19ae2b5c55e8de51bbe2cec76786e12a7620e43d8841906ca18ae1af85e98bd2293c45745e9889a2acc7f6870b1f9621da1b2cb3b046a430494284d111a61ad40e68d1906c9160e41f86e91d8915e6478851f0ea60de4a7c85550cfe4ff416695628117002c59d8c93195632c40458c15013a18cc37a88f915a2377c6d48001241630b46528579008220dc5fd891b0b063b12225c5b908950cfe343833e8b6f002c49d8c40827b04f49004583a5a6259a2bec77710f220bc3f88605119e20249fa457990f216e45d092f70c6e23d419345658b2220d2045c08b195612b60208ca4867f1fcc28f88f110f242dc3a9877b29c253e49fe867e817b20ac2aa408b9926002c60a809d0c6632c459d8bfb046a23e45688ad71bbe36a44f28fef24164b4c226844913f228ec05e808b250a3b1416f8f8d067e234c37084d1008a07341b2cac517bd02f60058cb117f623e45688da924162cec6ef92d31fde11246f28235017a310c211838d26660e1c3c8836309aa1a6c62b426f8fe218142b242378a8a461a071c19b0f1e1e641728550813b160c04e89dd01c60044525800b1482289424d86e514021d8c41c8a1b271e24645738a9314be371c2be800b1482126c5888a2481c7002c04e8a4113ba286c2c18a4b107228942f4849b0dca2464573823715c228cc5748abd141627fc52f8a930c1a1ec4703920d06ca275c4a88a611196380c256835f2526038c06d8aaf04de1ad43b28f7d2656106427486c9137615e21b2c5b70c561bbc07186390c860d9426d854c8c5718ac21784d909c6036c32145e9813a004211bc429046e485a1c8c60d078d027604e8c5d0b06318c0058c67180654ec7d88c30813b196404e8c09001630dc64891e70491027632c85830bd2001c1c8800b093618346548c4111f22b446ef8de5013919664a88c930bd33054307839191f62b446bd8de51b52482c1c88ddf004617a21c8c8d311a21d9c3b28057072119364a680108b0725342c180108c7310ac37780e322dd160e2c1894d18d118c621591211b59160e4a685828bf71b9432a85ac8b07160c649417982f640040bc45f38c4e1c8c34786050ebe1b644af94948b07160c60a860f167632743b185e991fa2b4431c88f715a236a49058ddf1e7252fc20c856b19760d94406973d1ad1179e2058ee28b5b17a447b4583929a00444a68c69182a179c2c1812b114618c434983550c9a23f456885ad0002196461085f30bf5196660a85830c620d542f3864d11fa2b442d68de51af6377c0628c5717f608d48608d3921ca245c90945ad801637946bd8ddf192231547ee86390b59193647888790fe61d4c3bd87c48b5b002c5fc90232376430469c90e525ca484c2d682e90c5118c6649860f182a068c47d8ad1159e35ec6d48cd71c4a482c5cb8c791346015c1af93290c2307743fa460f801632c22fdc7230c4e07fa2f9c8fb034617a62fb8ad08bcf1634606902b1fc6108c4af8c3a86ab34a43f8835520922d7a2c1c94d0b05171e36b8591064d169e2c8877883a31c8c0e84583802231a46498c15194a2f7c020858317f516360058ca28b07344c57245658d36) (ReplayFast.packedGroup 6 0x257c09e80a30c1e30543c188a3193a2cec6218c7918ae108c309851311ee36b47f18ad115ae2b3c37486eb1b5237945508e251a92393c38d8141090a129c042842f1566382c1224141a0c2382c46b40a392be01f43dc8c150146183c90c8c42827b257c03e86630c1e3054621842311f236b456886e10dca3794634868729ae03443c040f98c92317c8f38c38807700ec022826523261f0205ec6e5253d021e0b5891e80fb00443dc80870fce1dbc05e80f900fa04f439481810282078c00783030dea0d120a0c1810e5202543dc895f01f2181401588fb15a235ec6d481410dc21bdc37d8b130e662474432840b1ed2128418181ab009e15f423a859483571f9c1a6824f063e3d843d7414183021ca43f3876f001e108446d84a1099641942eb884b129615f209ec07d01f21f9c824813d03c606ac37a86fb162605044328341063215520f1c7e711b612843108e3d04b106ae09e80512092257c07c87e70ede06ac2aa831507aa078c40682c704ba05ec2b883bb126a2374ba342c78db21b5c0bd91b083c709d4bc641ab8fce1dbc2ff872503c61b648ef817b136a01d209ed0490fce1dbc30281ab05d604f20d5c8db11060b1a09ec60520921f9c3b7813d009e11d4832880d136a01d40bd857103561b6209ec02b209204f42aa86df1d52212c432885d0a8d04f6a3587250b1609cc193407d92be03e43f3876f00fa04f4049872903020b5c12c800f06060d1637d8ab684b325f412c42d783e6060439480950fce18143548b4d17021d7c1bc88650dee2c4c16b831f0b2a0c0c5d184a0827b01f43f39049027a05041a08555058e0c5437d8b1310ca0c661a28755119d0b1e46d82c709410c56824876f0fce15540a0895f01f2078c12e817b0ae224d48de88dd0fbe409418e840884bb1f9c3b78865126e0c6412e8345062a237422d8400868303e43f3876f012e17fc392825903c60bae4da8b1285af0bd417542598ede236c84941e38ede1b6436b817b156d050682480f90fce25f40a0855504ea1b7c9088865237a1bec2b841418fce17fc392814110be2c4a0a0c7e70eea1b640bd8864827b412403e895f0fce1dbc30286a9169a050409e88db20ca26d44068b1300ea2e042b881ab8e4a165209ec76f110604f20a0c6a90c0a1f9c5d3804d0a4e15d42aa82750dbe0d243d2897a81f31f9c3b788f10e46189c54880f916ee04f40c0800f0e6a1bec43c884b172904f63f3876f0282096207cc7e701f21dbc54886270e460744478930d0aaa060400783030df62c4cb0188652ef103e631388f10dea1a1c7df8656817b078c307407da3be188437a869f00fa196c8648b3101f206aa043c011027a021c3dc8c690c1e2cec60a80bd1886108c1a08c79090223ec7778fe315b61b84377897f194a20dc3c188a30ee22d745cd932311ae16242c8855505ae0984394807508ba15fc19343419b12189c391860f182a310c6d48e490dc21b640bc8ca4817b02f465241a78c0a22fa05ec771109605e45ae8945017a35d443e84a1001e1bdc2ac8b12827b183c0f18010810f00443dc860f182a23e45688001185a329404386f50c42003c3b8884b10fa23cc5d08340810f1bd405186210d0e469c3918483102a1b5c0d387d1010e2e8c09e868289071bd434387230905069e43281a72831205637a86870e4618845988482901b061458690c6901319940008c1a817b05e46ba882f105a2e545d082cb0b1e10dc05e47fb8e0201d23dcc94d0116004238ac7770c421bd40078999054615544a2974f0e29070e0e186b88e2b0b2c2b085910681002e005871480ff002c03f47a1801656d23cfc00b12651e6e005979a8bb3002c2ec479380162dfa234c00b08d103c600580f08f23002c7e6478b80162df23c0c00b1e511de60058fdc8ecf002cb2845638016158a3aec00b1fe91d6e005902887eb002c1fa47578016331a3a9c00b2db11ce600589088e67002c54647218016205222cc00b08b11c4600587fa8e1f002cae3470d80162ac2385c00b2add1c26005933a8df3002c99e46db8016491a365c00b166d1aee00589608d5f002c520467b80163102333c00b17b919960058c668cb3002c65446498016326a321c00b18a918ae0058c7688b7002c22d452d801621aa221c00b10d910ae0058c9087fb002c3c0438d80162fe21b0c00b18550b9e422892c8117002c011808b164632446048c8906c2323447c8ad115ae2b6c6d48de5154225fc96782e70936160c7f7844908aa10bc4e4838d186e56fc6668a5507fa31b4309962f06c632ec1c383c710ce47cc19c842983762d221fec00b0046022c6448c9106c2323447c8adb12fe30245688da9259e2c8c173849b0b063fbc217838d186e3334adf8a55159e335c6f2809d0c3e1a1c6d7872d1e16042481b8509076e4ef46b7826710cd0e364a882e6837f1bd418284bf0b22162416581be86c3253417343058c421bd436b42e78116324a15dc42912360b9c9884245946e3534491836283131bf44278188828f19946b6408b80460274319808b0936001c1b083fd0a5a23e45688ddf1b52379470782bb1fde051c9058c3d199a210c224830518e61a1c1c6824508550aee005809d0046022c003836111f22b3c66b8ad715420aec396861f0d0e36bc78581090a1237cc22180f08577002c47c8ad10ec6126c15d8c768a5b)) (q (ReplayFast.packedGroup 6 0x4b441c084b30af61c6444c40e7967601f465580dd17f623e45688da9259e03ac2c18fef08aa26f422489ad085e10645678e2519ae2b5c4f28abd146a03fc05e8c790c2604ac04180230c6600ac229835f146e059c2538fed23ee3f541318015022a0a1c0b6822b01ce12e488f89170d7d03ae60a81fd01ba020c05e807d19562cec63c8bfb11f203fc5688ad7159e30b46bd8da91bca279466b8e2506be3c6409c8c5702a2268c63480eb124a0d040ee84a7150247dc7ea82630e3e06fa0a8c0ff026a30b209cc07d195603745fd88f915a2379478c835f1b524b3c5678cd715ae2af407f8c2d017a31e459d8083004614f40158c690682077407584a71fda0722075c0bd18f2268c03e8cab11f22b3c71280830b864c141f38945021220dc652844b0e52077a06ecc1501d6020c01180bd00fa32ac5ef8b3b18f223ec5688acf15b235ec6d48de50002335c7128dd9259e30b4002815118ae0d7c08880dd166604e409a90950b06114c475413998f2268c6348925177a4c1402a91d0826b1c5465240eb982a020c05e802308c20a0403e8cab167631e41af88f70c622b4456b8acf1b5228d40008abd19ae38949678c2d01d6184c2c18453258205042178063083229444db8167094e3fb48fb8fd5022a22bc0b6891722ce1afa05ecc15026a072c15e8083004623c42438bdf000a2cec62b80bd06be31a447c85830c621a1c30f8ad1159e2b646d48cd71bb24b3c21789c510fe068c5fd80450271068e0e5813517be02f463486870106008c30f88f915a200046168b6b0fda15e465241398e0a04e40688109234e1d1433f4135982a020c01181cb064e074447d8ad91bb22b3c66b8ad11bca36a40d187230c4e0af43c188f1090e00049678bdf18ae31a461680e11e8e4f741af8f190682135c20589c5089221fc15c89d1026a08ec084820104061a141d9852f08ba060c4c641ff907e17c476285a91abd072e60a8083004607fc15e8b3b06be23e42c1863115a236a451a8001259e30b4031845514a226f40e58c690c1a1b9477f8e4b09664b4412ed0471131072e5b581cb128a09721a2c7ed023a54ac3e241ff982a020c47c8ad1000207fc61642bd80fa32aa0e5c69303fa23c40158b6b0c3e1f443e68053128a2a1403782bd0126101400b80192c26072a0ffc7230c4e1a4c0ff42b981c2267c15c43278e4601f437a8439234d0c967f692aa863323b43d88281082e20dc2f4431598e2131c60e42f18fd623b4178913f0a521a5c71f88951a2a1eca183c26715a22b3c4118a3719ae21c449e83b685c34b045c688fc84bb1a4c30f87cd064d020e04189510c1d091633e86bd02d612da075c0eb1949020e0418318838b210417088ae8107020c4a88c9c837f45a414381150455059e38d811720d905069888867123502be2c890868107020c18a83db01161e0c12e848711f22b4456b8acf1b52379451a8aa119ae4b3c0df85831fde35ac20c8449038a293418386132c5e0d8c1e38a3702ce18bc0018d6b08920d8c22a89af089a274c2178a2304760504122838b015e2eec8fb846c838b06fc041825d060e23e45688da91fde160c9678acf19ae10bc45881c512a22fec08b8e32838b097447c8ad1011625440e2430792a231e20e4c4a7065e0c820b3c61301021c6c0b3914a838b01f44378ca511621dc438d8f3f0782315c1638fb0837f097447c8acf19ae020c18a83db090e126c0df8bfb18f22cec719835f1046045c1e78d9a837f126c12e88f915a236a49678acf1c4a335c56b8aa11bca020c18a808b0f06121c1408c79167623cc78c81bf18d2135c9948769028106fe24d8c7907b6188437a93b91baa2cc462b815117be5cd46cb81c9079d0506226844913a60d8ca37876b0c5208ec1c5408392a2327418a8951037e198c1ed825d090e23e42c18ad115ae2b3c6d48abd13ca2a8466b92cf1fde0d145fd8e331676099c217835f0766288c51f81c508da0f3c0418fd5060e1f040a08324868b23e45688da91fde4b3c5678cd715ae2a846f2858312a2022c3c18281167611241af8a63049e2f7c1a2813d18d10d16349861f0f9a0d12127c35f049d0d1631982810f0604ac193895108ba2cec226845506be274c4d783b3177609ac11d8e08864f1a1c30f81fd07922dbc3e841bf893606fc64e42d7886a1b347d78326837f1c8c313831509360f6c12e848711f22b4456b8acf15b236a46f28aa119ae376496782d716762fec719916104ce0d7c6cd8f190212071422e83cf037e3abc8c687c118d21da428484d706821a0c20c89c50d2612dc43f844117bd0b5e12e88f915a236a49678acf19ae2b5c5508de5062a126c045878305022cec1af8f1922c203ac16b8bdf18d24f7426b8341089a078c2814341a59e135c5cb842e862b0c5418cc04b18290c5647c8ad10002254461642eb801e26642aa42d78c3e1bd46ea8482858f1a6c2b4425d80fa254465540eb879207f45ce8857249a2c4c21b80ea84b323bc2c68fb90ee201a44234245889a11244e98244849f1134224842f13a6078c122c23b1a3213a20f1c26b1f6e0edc08688b08357189c3b941418a8622ca09ec6e521be0e42090c6fd09fa162409085c0810b36a459a808480fb253403e40a3992a2cac6388c4f053e2fca042c809180501f63dc807d010a20346524085895a01f6008807d0f72) (ReplayFast.packedGroup 6 0x22c014802b008e108c03e8cab1fc620dc1f08c9e809702cc02540d784be03ac3ff8a9513fa50d2059c61f008e108c343835f1b5a2ebc88f404b9b12022c014802b008e108c0008ae3185a20dc1f08c24808f0014014808b0ede23e45688da90002305c02580470f2224646218837187623b43a088931116029e4088637094a3482025c00500fa23e45688001182e30f46d492cf159e389466b8ad7157a0d7c3188b0f011600a401580470b06018c20c8ab51886012c619861302ce0c645f28c3b011600a401588f9159e389466b8ad7157a1ec41f08837002a0f9c7f68876809700140ca8c3a808f001424d8c42805301f400281390936012c01486af1c0e29844658a4b14020d7c023809d144a1e0c75a86e517062b9c5748aed19da3b6c3b4876b14162af44bf80db096e15344e680a70ed6035c11d890f016649ca06bd405171602ce43886c8814f20fc4208628808f04e4025802906be280403e8a4b000a298470386af0936029c51386130166277407c8ae715d227fc5058a47153e26fc55e93bd176e2d4457987610ed21dac112813d1472144c40180470abe12145b889d10c5e3ef411d87b51715011e51c822513ba280452586af106e20fc42087ad0282035c26889d30a2217bc4c480470a9104f63b08af306be2d4470386af09f61eac3d68805106e2a0c939862f10e2121207cc0290272012c357800514c201f45258a0106be126c0538a270c2602cc4ee88cb1c0e4b3c6668e491fde20dc3e5883f0ee2112420c89d101f228e4289813d0ed21dac274811502823b044fd8cd71c4a181c38c86708283089411d89770f5104f64df8da5145a04d207cc0290272126c357800514c2012c03e8e49149628041af8a270c2602cc4ee8ccd0f961dc4370883701f213ec34d8dd5058e37e45ad8dbd26fa03d413d8cdb106634842c9875b080103e6014813900961abc0028a6100fa292c500835f0936289c3098aa30a760a04000845f14123f246808e6115e6045407c8ae713fe26fc1f493bc81f304e402580290d5e0004515807d149600144658a611c0e126c6668fef107e0f2a059c7631d7d029e09c8029014e02cc0ca87ca816704e402580290d5e0014530853b000228245aa962c814f04e4025802906be280403e8a4b0d5e00144658a611c0e126c4ee8daf0ec620e4667810915ce2ba45058a9f242e26fc55e8e61045e186c30c8a170a9a1b22014c1390096126c09e80b300521b2c324866511f618341af8ad1159e335c7128b5101f218ac6a481dd014e121207cc139011600a4324807d0cb2126c05986650c1a04f402588fb0b1a1dc4034878306be2b445318a3701f210341b08893081623bc3f1814102461b8c3218e4d0d1e199c2928a84828300a409c804b027a01f404587830c921964059866506be126c30688fb15a2298c51b80f9081a0d8420f876b1bca434c56b8abd0d961bcc31484491c12274411d8d9b1d26117412c40f98ed623ec56b8abd06be1b2c988823f223e036c2a6832d11620b62014c0b3000a04e4025849b005203e2059c08b0272012c24d807d02821b2c324865911f60d7c059862b0b1a184c17080690ee20c1c3218947071902ce0a0813d0272012c04580b3081a0d840ca858c8167050409c804b06be447c2c68005028204f4324813900960d7c47d8acf19ae2d4424d8ad114c628546f286cb011606541b087a10df2053c059826b154d050609c804b00520d7c0cf813d0846022c24d807d11f6160c6d693111f3618c456886e1044a03446d48ccd234e105441b8c9518de1dc496087a912ee0502014c19f0272012c09e842301161e0c24d88fb0b0636b45688ad715b61bac6d48de5157a2a844bf92cf199a35ac2178135138a0d7c531838700520ce41158495037647cc0f4402990ce00a20cfc139009601f41af8b2f027a108c0458783093623ec6d6863115a21ba46d48ccd0576235a09ec0050272012c24d807d0cf630e461e8b0f11f20d7c2c18ad10c6236a49678449033e04f4618419f800a19ec47c8ad10272012c0008c3b182e022c0ca81390096001433d807d187a30e447c8ad11b524b3c5678cd715ae2a846f2835f0c62126c5318583161e022c3c18c330c260b841838c2f17ca093c0cf8bc8832b23bc30f872d0a5505b637486eb08321b1475e41518ec6495486a4139802201f4002808b0f06183c60a8c9d19562cec62188fb08460d7c5688ad7159e2b6c11f8dad262218c46d48abd1542335c4bf92cf199a2d4441f8135089210bc7db89d1094e08ec13381a5213104d62e78a55032a10ba07fc4351ffd03767db80dc800b2544002801081d703d459840e78dee1dc442a858916ba2e6a06ec21d0f81034eba382ea817b1c8c3b8808300e61d0c42b85910b1e251416b40838c4e1c8c58981ab16c1008e2c886d6800b2544307807d0106121c01180dd01ce30546558bdf16762fec47d8ad115b236a46ec80bd18d20d0479c89c50572001462b40bd80fa32ac60a80bd18f2039c5ef88fb15a236a49678ad91bb22b3c7128ad71492279406e8bfb01fe30b459d80830046121c0158c5703fe04d42298fef212a10bc4e284a703d60cbc382905b01a60e0c1158b4f2581039e60a80eb017a01f46558b3b18f2184c47c80ff15a2160c6bd8da9146a4b3c7f7806308aa29444de80e718d21b945888b352706))) (q (q (ReplayFast.packedGroup 6 0x57aa053c99d008f1b8476940078c1e001c0238c9d167631e46168c9318861d8c47c8f1515a22b5c5678ddf1b522a84712879921aa4e7c11a80a7134631a428286ef1a9a0b9c20c8aad12461b42053cc93000e327447c8ad11bbe1d8c6d48235185a310c86a8f150f322b3c7128ad71542011c63c8b3b014e02d43098d490dd62acc51b850512461064058c36f096d029e0008acf19ae1b84310809dadfa0a9a003c60f192600140238c9d167631e4616876306ce23e4a378ad1159e2d8c6348ddf1b52285451b8cd717f608d430486170c2618540a3826b0ea213a44e689ed280e34dc6e388372056210c65580070832102c48e818f14f50216000869b07ed011e649860f010a48c40238c9d18d230b4621876308260d9c5c188f915a22b3c56d892f1bbe36a450a8b3d19ae25fc11a83e307ca082c83540859926011c64e8c69167630b406580848117001459a85e3162102163b188f915a2377ca5f8ec50dca23e45688ddf0ec636a411a8acf1d8a246c9e9841d12ce136c20c863506d9011e023860e80fb00041268243286a2fb2023c61f0d0e30b402388f915a22b3c6ef8da9142a335c7078c9d19260d9c3b18a63046a012c655895f1f46310c135841302da36e2025cecf10721b8428e40478002187c34386f50cae1344b7e872311f22b446ef8c9d04924f4c41c8305195617cc8c54029800203ec59f87010dfa2d1a003c001077a238400388dd11ce02442c49188800f00041de88e106a223948208e310ace16448c4873d055500161be800180fa001c52586af000a232c5308a1b1c0e004424d835f00020f6c0258a250c1a2cd4372863915ce2b845768ced1db6282c519897f01c2036c0148a2715e6011c5418339092a07a44e189c7136e02c43a64047800e1abc008849b0096289400288cb14360d7c0148b83144e2cd45738a5f0dca0a0402384b51d21011e0038a1b06be1abc00288cb0022126c0258a250dca3b6c0148b830412298459a8ae71416289c5798ced01b60384576897f0c72011c3c18e070a9a12dc4e289cd03d2399411d4029800e012c5128a1b00fa00143578a610022126c3728ced01c2286406888cb166a2bb44bf8001008e292c014872d05e21a4c1e6834515060f4c02983390bca0572025c0010052011c3b78783000e286c1af8011093601f452586af000a232c5308e07005628e40258a270c2602145418339011633345b9927315ce2ba457689ff141626fc55e897f277a2c0457982091ea612542e585f103220fc2045c029000e0044023876f0002012c015883707c21f2a042c007008e00a4015801100021dbc50d835f11da1abc00288cb0fda105c4f388371f7e2dcc67e89048097187c343872d2ce214bc7854001808e1e0c00380290022126c03e8a4b000a298450d86af0f6214ec000845f141228ac8af804b144a1b946fb8c4d28124caa025c029008e001c29d800514c2286c3578001145601f4525845f22be2a0c3f68a090ede0044476802b0096289c2278dfb1efa035c50c404b808e00a40158007002223b444b87ed000a36bc3438b6b0d1a147c2aa83d500a22da49fe4047800e286c1af8029002223b424d807d14961abc00288cb14c202744ee88391c06333c5b98a8315ce2bb406889ff141625fc9de822f009614ec0428a270c261f2c4df8777111603243c98765008e24fc22e8d21091a39842e1833116e10216003804b0a7600145308a1b00fa292c35789dd1c062a0c04e80110052187c6d783650d0e1cb45b583ab29823c2c08f87c90fae0f54461404b800e004424d86af00fa292c4ee8839000a2984494816b1436333c57389ff15da25fc72e838911960e3c5708a130732117c1c28a0b15260d7c5b98e0300521ec426c89c513ae07a439d812d0761011e3a487450cc1001e02380071829011e0028047010a199433d807d009618ac47d8ad11bca0d7c8698acf19ae2bcc6bd87670cb21b2c045878300521ec40cc404b808e0214332860f09360d7c002867b01161e0c47c8ad115ae2b3c6f28abd19ae434c05386430246012c58086cb085e2ab4140807d0cb2001433d80290f621bcc94987571ea6172c43b404b808e183c47c8acf19ae022c1c6804b0b1a00a44788897111616dc4a58d0b29c1012e5678cd715a228546f2804706be001433d808b0f0600a43d883610f421be4206804a814f011c307802901161faca96858c810b011c2c68047010a18ac002808b005200ac03e865911f22b3c66b860f0936184c33d8af306be2b5c55e87b107c203bc41b85b707ce26cc3ab4085810a00140458047005223c430f860f0936065453293b9120213d44f88d210b2e1d6c2d987c301810216023835f000a01f432c808b005223e456d897f159e335c5688a151bca19ec3c187b106c21e8437c840d1672012e98b8e58808f011c0258423011600a447c8dad15a236a466688370166126c47686e5010a3184445874125ee029a059c07d000a1aea025c04b027200a4476849b01f20f6c059808b0056011c21188f91b5a160c5688acf15b61bac6d48de51c4a25fc66692cf1ad620dc22a842f062a0f8420b89c90c262fcc19c909106be08fc24a86c903d20444982413981f202cc0458029005618cc02384230f062cec63c88f706be36b43189311159e08fc7368fe319ae20fc2a892c108a608241f840f98166) (ReplayFast.packedGroup 6 0x37e000810f027a068c47c8ad91bb202bc4d08007093606542c18ad11b52056447781390dca183459a8e4b2c321c84b7c89190816034406f80d505d21a9422486ad072104e609e81a3015e001c24d81c9032903be372863d2c3224642688771106e1eb407787a6821f04f40d18007093602bc095816f0b0623e45688a351b5235ec08786e50c1a2cd456e96f912320ba409c8005166a1b9448c82e90c1a305c5d58e4b08aa018c4d78a51045a0392087c007093604f405781a3025607240b740b7827a068c0ac80af000e126c0ae81950286268c47d8ad11af636a451a80e1021e1b94725863d166a135cb0c87212df2246406f80d509a220dc17484550892265c4de83910aee52d41ef80b6821f02bc0a1813d0346057447d8ad11af6038456d897f159e389456b8abd1b52001c24d81950a7a30c462f8c1b18b22f34209810f1cda4e7c6dc85831a9204d437586f10641050e0008007093604f405781a3032a0564396868f15f6050c40281c90dca362c000961912321dc483a41c99f0630c20a1c001000e1cb447781a302b202bc24d814311f22b4456b8adb1b522af44bf81c90dca183459a96190816386c9c286a48393068c0e480070936160c0578c3118be2c5c60d939f08260ce478a9197026a1254370859f213107260d180af027a001c24d819598c61b940ca415d800214f409e81a302b202bc003849b025614fc0e489a311f62b446bd8da901c2077c23481db02ba1b9485d96f917ca0d9c18341df9af603842fb8c62839300040ac853f0d5204ac29e813d03461e0c0578007093623bc3968afb039223e45688d7b1b52076c8cb815d0dca183456e84d7166a4664b0c96f90816018c70d83670d4a28f40688b4a82bb057462f41db827a068c0e488f915ae27945688da9015e308c5858c1718362f8c5d584d71d4a099c5a281cb885e2be20e4cc97184e0e4c8a08bf48357335c712851a82b302bc09e80070936068c47c8ad11b5258cc37287911836317486a8c62815f04f4003849b034602bc0ac88f915a22b5c5678ad91b522a8466b8e251bb206ac0e481cb122626840ed81df0d4230cc0fdc36705c1077e5e5832b185d076e60b8bc718321e1c60e41cb800223bc3438daf0c3e0ac41a38073151206ecb0c86e103b617620ddc00111de0d6a0d5c001027a068c0ac88f9159e389466b80af000e126c4f7881700a62f9c96c81ab037611a430983f51dda4acc0848b1f141906ee00080af13de04f40d188f915a236a459f80a72ee106ae09e81a302b223e45678cd725b22f9c0578c23161630945f180a7114211a20acc001015e068c27d869b11f22b446d481ab1baa19844cd80fd249a056461241ab80021b84a1a90cd2c3105660008ad11b521a6c27d8dd50cc2266c07e8837249a5c7a057c13d0346001c24d88f915a22b5c5678ddf1b522a8466b8e251c1e58cc37086e90dd605644ae81ab039220e40579197037643541b3842f089230e40f187630d2232ea057c007027a072424d8c23182e2f1c60c87630ac61e1c05784d128fa48120d5c0010d3e03ecb7e866105da134496c88390e6e0fd20acc007093604f40d188f915a236a4b1986eb0dd21b846ef8e0f159e335c56b8aa1157a14f434d8085040225740ac81c90356465c86a844918721a44a1d41c9984e30f41f981bf9d9636ba0acc00112ba14f4b1986e101f6056433092d909a206ac41c90d527a630e20ddcbc921aa2f4a0d5c0051c1e308c6108c1727b61d8c50b8dc7046a227440041a5a86a37520d1c951000d067e47c8dab2bb106666e08000832b309c78a8c3c8323126c306879e831f000427d80fb0d4645ac33080f513364d341b9416f965e16b4631416b9616309c60d84d7011504361b3906b076a04341ac414397d22f8c0a18be48077144c6a4803a82bb2fa4b489140829f54dc000403ba12a00ea0a3cec502834e7c3c8413d929a001a057cc1d1832184c83340078c1e02bcb448001015e001c64e8c2d24620d9c6cd8bfb1c2a3292060c00110961dc45d0882d1c622394250824b15821ea43fe9602815f183c0038c9d167630b4057895f195623e456885831b5228d48cb80c118d21b9430681398f2e4664526844906ce298c65d83910ed605ac1229047296903066528c9d195623e459d80c117f60d9c0538c790c260c1a053c0010c3e1a1c1588a0d01f2029c40b40af985a2cec64e800712be32ac47c8ad115ae2b3c6d48aa119ae38948cb8367015e31a48cc84d70f2e10bc09c8c7903ba22c43fb413992be30b464e8cab11f22b446d48007015e31a48cc8b3b232e135c224842f0f2e0d9c5678cd715ae2a846bd87830272315c09e8bfb0a222e4209ec723027a1bdc0d58ca4827b0004a579645270e38c409e8591194904f6391862709ca0c0c37d810127b24a5a09cc00114762cec29e80a117be078c2b58cbb0ed2139c23b84e8815f0004310821b0dea5bf424188f3015e3292096c3e7031903e600084fd00e61dc442a80f91336019208fc0010b222eca07cc00105b61eb4077c251102d03860b78b1681b7164471840b3800213f427a87a30165035e00086f50c4207ec22380fd0366197c1b9855c815f000437a86210ee241044cc8b650a7202ba065c0730ee249342c4942e814f000427d8689014e0f12060c001077a094451880fd249a1c4a059ce31011a)) (q (ReplayFast.packedGroup 6 0x525a02dc88b0eee126c294810300b6033418e872d105e3eec2da8334823b04740a44141806e00c44ae88f915a2377c6558839029a30b43538c4281433e040cf403792a200da04bc0010ff223b43bb888b1cae1dec2918b64806f001c01b8837012e028401581a88143025c01b8837035200040508097006e20dc01880071d8a1b842d78156812f00040a08037106e00c405088fb1fc62b445678ad91b52335c6ec89191342066c04b8c2d083631e465589a318d22f7c1f386ed02220d9c21781dd23ee129a0a0c001006e20dc0188007005600b4310879b07fa1ddc12d88f91d8a38c456786e10142143c66b808500ca0b0c123822304be30b45ef83671cc5025e0e88006806f329404b80070eee05040a1803702aa10fc0ac8cbd09a24b9c63441598062055a0aac0010062001c47883af0fd61ea412582ac806f000401888fb15a236a400381c119565e7401b41438282025c01880070056050c027815502af23e45678e2519ae2b446d48b3b185a31e46498cab17be184c767858302220d9c76f866d0dd647dc1da91970b7d0556000869b11e214a4675861f1a8641dc59694f90e5e0ac403295810b26223c83441438002001c3fc869b0286238c46e8e3105620194291817f206a01f4222834b10520bfa0a1c0010d361fe41de87770122417c044870709ee18042e4807d0b8209ccbc4877a828300040038777012e05043f581c1197a1ea4157823109f213bc125807509423dd410f8cd9218a411437d86d88283025c0038141006223ec56c8dd913422b3c66b8ad7157a2b446d48d7b0a7a07446168c79192632ac4d18c6917be20e402b919707ce34140c68367085e0c94340411b80021284121811a8283000400387770056188412d8e3111ca04bc34d82a10dea0fdc1618247105e1f54111412f8c421ddc03986fd1709025e0098000806325344af8097106e3f8c7c0895f000e00c447d8acf19ae07d41534031812e20dc01881a9000218144af8031025e001c3f88231012e1aa40a08837017621945a681f901ee1bec7f1840b03660dcc10f4141906e06a4000900101ee212c41b847f000e2e043948725118a0ca414c8b08812f000400387f1025e08c4018895f0afa025c1ec88fb15a2050c0a08ee726ce13447ba843f229a04f20a0cda9205630940a096188287257c003809711f62b3c66b81d1054d025e003895f025e15f43f88097017604e6000876f2d9d025e00086a9000e0d544af812f0afa00c430287f101761dbc8328ee721922d3403a84d1049604e421f80970dc204f647d8ad11af636a431e9662812f00040fc80ed0ebe025c1a988cf20924fdc0b88157072e06ca04bc09701261ac209ccb130942087c148412f92be04bc41b80ef1e8104c600086050d5214fc1e1804d1a2e15d42de852c825f00044af800715fe03bc05d410f8f221b94791410d800218143f886a9078601345d3953d03a6148c08680ed02a903be0208006806300044af8605000e1fc4015869b0cf238c4077810f00621b6c097804f07b209bc27b97450a5904be000812f05f60bf4775412f800250d4430807480630004003895f01de043c015902b0c0a1fc434d86791c6202e402783d904de00c45a984f7025e233c3e988e50c9e3f94167412f800218143f8869b0cf238c409880010c0a1fc434d8679005650d409782a08173000430287f10d3619e47188139119e412409e8ad30002021412380b91dd504f600081f30d3650d4430875f00ea075c4c780b9881602e448d4139800203ec30287f10d3619e471895c5286a531c097c353010a236c71e410f821e04bc2be413185ea0bcc54d412f800221e43bb86050fe21a6c33c884f20020ac446d8fc71106164ca52410f80021a6c31082b1200215f2077c00701de3292086d049297a1552077c0010c0a1fc434d86791c6221e40778085011a50d4ae29027063d03be00087771c6200ac139877b0486236c044822305860a8205dd02b1e8102beae58c2c80c308cc2164037a29a2462003c0af006e0184315800701760d8206fc5170bea0ffc82140bb8cce126c309864902220d9c05bc8fd15a22b3c0d58a3680c302bc01b8667027a196432483610d96001c24d80610c86254433d88ff15a22b5c5678adb157a335c4bf81bf0cca048c05b87a106ce02ec5318391021a1124130855e80c300040578361000e126c4a880610cca23ec3068ad103221c341b38805146e16343b08069243d02de0b286e708220672030c67b1b5e042424f4037827a02bc32c864906c21b2c003849b01be18ac01b81fb0c8500de00080af01be18ac09e80070c920d844a8867b0cb21b2c24d853d006e19943888ad115ae2b3c56d8ddf1af628d455e8e2512fe3524030842b0a7e04c41c64061800a38946a486130ec6295c282946f06de018402f84112dd20e3c09740378002001c0578951006e02da06fc001027a001c057836112a219ec396869301be03bc33288f9159e335c0c8870d1b3e0f0c084858d252e3b94b2a93430e164eea077c0010d261cb447780fb1b5e546c59f8f05052e12f43838e311dd214041609027102e2e8a06fc0010d26001c39680af0c920d844a8849b15f60d9c05b866511f21c343068ad10a7e28dc3b1842a816f0004160870c815f000409e8007093602bc0ac81a3016e23e45688d7b1b52037c4d180ef0271) (q (ReplayFast.packedGroup 6 0x315a081c0010cbe196c3d184f512e902ce003802901ae126c37a80b3194903363ac91ee816700043b782db0c4204bc27280cd00ea164405982c31c561f3c16a40ef8e82222c41780ef063a46f487840cd80021884866899d0ff6197a062c0051836084c60e40bb800a23e45688d7b1b5a178c32240378fce04e443c8185218e42d47ec9313038e44d43ef40298052254401b40b19fb63b1204ec0052056322c6308c4f2e5a040a014c029017500de6528029800202c401b8007111623b404e8777006200a440c87dd126a2f04a528b210ade1c2467c4029813a001c47c8ad11bbe03146d48a15006e047408f888b005258cc37486eb159e335c56b8abd0eee1ec4140812912ba03349cf919706ce17a2094c09d000e23e45688ddf018a36a450a8037023a02c401496330dd21bac5678e2519ae2b5c55e8c1727b630746108e6d0c260f9c0b38694823b222cb198777191a0334bc140b1806e001c445809d018a00c447c8ad11b5258cc3708029142a1ddc4ae80cd0162051c08e40b18f261a1c6de93b6806f027447c8ad11b52031401b8c2c813b0274062894d005200c447c8ad115ae2b3c6d48a151c4a2cec6168c431926315c63c8f1508264e7c30988450a0a02c43b284d50a1645a435984ba81631bac3748419016205b208ecc191836415c61040c592a20474018812911f20314014412992a2000408e895f11f22b446d4802919565e74762891b0dc2102c5d88156823f35c40a6411d92a2257c08f8001000e04744af803110322dec092c8f10eee4ed208ec95f023a254408fc3af0051047600080070c3e23c43bb88f9159e335c08e93b706862d941ae852f07f10476018895f000e32ac08e86e12f3a3b1208ec0010c3e1a1c158807d16d60ef44788b3f0cae014471386030aaa09d4a8340c595a235ec63480c505f231e204ec029129a02740188c690c1a1b946498f0118ad0276000809d2002214407e8296813b001c04e887901df000430f88f10eee0d0c4178b65063a2dd204ec61f067d00de6218cab21aa324a014c03709365a2424d8037006223e45678e2519ae2b446d48ddf0052027441b814d123624640cd811d185a106c6558c9318d2031463c84d701dd0476000811d093600dc01888f915a236a404e88371236102c48c8ddf029a18cc10c8d9d0836259c6558c5717f607fc5ef411d8002001424d8037006223e45688da9013a20dc48c891b0336377c0038281005a32ac6498c69018a135c395410389c21caa04ec029093600dc01888f9159e389466b8ad11b5235ec6ef809d01c230b46558c9318d2031463c919709ae20e48cc80ef8f1a0d9c308409d800e126c01b88f915ae2af45688da91bbe18cc04e810310de324c6558ecf107247340e2814d123616944b3409d8002001c09794af0c421ddc1de82a50dea047a014c001006e00c447c8ad11b52001c3bb88f10c4e00a441b89190dc2027408e40a182022d1a04ec001005a2cfc28740298002189c00388f1006e00c43bb802910322dec47240298002001c31388f1006e00c43bb80290a6a126c25784c30a0d00a600083bd0c4e23c424d8777005204bc47294af054a14bc257811f0ca21e2201bc49b000e257c07788f915a22b3c6d48cd70142027441b90011236102c01b82a70002238c37d81f901ee06cc1d286d5143e349a01bc95f093600c407788f915a200dc0038da90142027441b891b08fe48c42058acf19ae2854153800120021bec4cc97570eee07e407b81b302be049400d85910532349c26786d7074a0adc284871706ba0fac0944125a00205d42aa88790a66087c13b832911821f7a04ec0010142001c4af80ef006221e43bb85b9105a20bc5d091bd143e38c418e87e511b6027409286d92c9a2c4c22c82c311ce0e9407683d8824b001424d895f2462001c43c8ba10b7223e45688d7b006e02840708da915b625fc56787170e525a846168c43192631a450789a3015a24bc9cf8261108604ac28285da813b00045d08e31105a1624417809d00ea116416180bf074902860008007006200dc43c877711e2189c050811daeae169c29a40a180020284003409d974205d4b50821e806f00044af88f9159e335c003849b0c4200dc37a809c820700043bb812f105e2e8450f8e312bd603f4490808c81431ddc5d08534806f000431388f110f21ddc8208b6516ea2c142c887f3063a349a018c007006e00c401580a109360494057c00111da126c3f5876f11160abc80394130fb63f6429385230b3902866528007006200ac01b80a1015e10fc47d8ad11b52453448c8837197a134409e40af8002001c01887eb0ede00dc4788529227e1f8444782a3015e08c49318ac91a520f62057c001227e0a8c29488f10fd61dbc6bf8cb709de596a050c001000e00c43f582af006e48c405088fb04622b445678da919ae040c41b80ae8207000400380310fd61dbc65e87a909f213bc12580750942336410f90c521fa30b2050c001006e001c01880a10a7e1772050c0010fd6191c08e8b7a8063040c01880370141040e0a0849b006e00c4003805b020623ec5688d7b1b520384b1986e50f22306c3538c62820700040a0800711161ddc0188037012e257447c8ad11b522854b1986e1010a006c71880cd1236102c54d8a1f048e20bc41a85b50885033641b93db122e20e441796eb056e) (ReplayFast.packedGroup 6 0x44c655403180021fccad2810d200204c2014c5d50001008e39288f4802b1e3c645400780020ef4047400380060d840038015093600a4018862b006e190c011865911fe2b3c56d8cd71c4a25fc22889510cf61be43d08dfb1b3e097c333811700a60e3419c81930fd1014e00088ed0fda2bfc128889706ae50a2018c0290f06005424d800306c21b2c01b864306ce008c32c88ff15ae2b3c56d8abd19ae25fc018838d00a6199409189510cf61be43d083391672098c2498193081e21a406c84a70bde1bcc7a940538006005447f8acf19ae0d844a881bf0cf500c60008003006e008c0038015005223fc5678cd706c20d9c3b788ed09361fb457f8d7f04a216f426893bb0062014c332806d0c1a363c3f080d104be591437c405380022bfc01680ca806f001c0148015000602bc2c64029802a126c00183610d96001c3d8842b06ce008c32c88f915a22b5c5678adb142a2af466b8e2512fe00a43158613258214142c6876512a219ec37c87a11b3e097c14a811521e2104435a84e90a12026c94988c91fcd00a600080030052008c47c8acf19ae2b441b08007002a0d9c01b881916f6014c3048cf90b19014e476858d11162e4c22e872d1f7500de0038003002a008c47c80290c862b3c66b836106ce254433d86f90f4200dc215865911f22b3c66b867b1b3e042412f8adb12fe2b5c5248ad1142a0d9c24d86cb0f6228dc282858d0eca0a548788411081e14246d784df0cca112406392b6806f18242c6803180020fe4a938cf88053000c21580230cb223e456d897f159e335c5688361000e00541b3849b0d961ec4014862b0c2628dc2c68031071a254433d87a11b3e424419c8117022a10443ce828e8063222c24d862b0c2628dc3b088ed0ff2395c04b8b930a121174381807e8053000c003801512a2016c2c64023929a00563078003800600a401880070046126c01b805311f62b446d480d7106e02ac00a40539b16036c001891b00a63e02059c0b30001014e00080db0046000c00380290ede00c400e80ef249a215c07e805281b7000401b8007004623b424d800300521dbc018883715fe03bc5778c251876117c1b388f908263c544978ad1159e2b6c6d48a1519ae25fc89983e307ca367c83586b70e8e44dc4d3841913d60b7201bc94d004700dc01140d7821e246201bc0290062001c01b8ca48197000457f8d7f13de1d4c2de84f500a201d471882f705fa226a059c0fb06e603aa00ec0010fda35fc1288a0d09ea03f400e40538002246ca1a840b06e603d432f8d3302e5008e0019688803b38c4584400392a2000a00ac001000a126c51a8da91af620dc5778c2515fe0d9c7ed891d05d2107464f8c4f16562fcc630867d08921834588833d149a26b451b8eff045a08942698014800702cc47d8ad11b52000c41b8919229a329400188370166257c0148031000e493442b885501ae23ec5688acf1af636a466b8e2501c232ac00e8053004630b46348bdf134631e43cb83671d3a0f9c0ee80c594fe1c7a011c0010df650fc0fb88e31c621d24011401d80024934223876f0fda00fc00e40038166257c24388f915a235ec6d4800318d21b9459a8ec505d205ac0008005006200a40038aff11f22b446d491990dca3b1459a82e91af6183456e8acf146a32ac41f867d149a11245fd8c57135a3bfc1b38b11067a134c09d822d044a005606d84e880073294000800312be00a40038aff11f22b3c7128cd715ae2af45688da91af602cc3d880d7195603846168bfb18d2268c63c879706ce0f9c0ee8014800732944af8029000e23e45688d7b016632ac41f88410196245c062841d01ae03840008005016600c4014800715fe23e456887830f6211244d68bfb18ae31a44d183671dfe392c51b833d09a61db4112800301b7083c0ec40d7800223c431387230c8e18940108e310d0a16442484021800223c431386250d260082062c001122e23e45688d7b0166121c01480071616306c06280bb0c8e13442d38e30819700040188029000e2bfc47c8acf19ae2b646ec8ad11b5235ec02980b3090e247437080d701c230b45fd8c5718d231e48cc836703ba11544e481eb0196413c5ef40cb8002001c06b8c7918d20efc0fe80cb2986054c25081092abe233475040cb8002034407b849709a22b0486680cb00e9035e00086270e46191c06d86d6815702ac00040b392a2040c41b802901ae001c01888fd15b237644d08acf19ae2b446d480b31d8a246c37586e9025200043438284802b26cc00a410392a200c4014800701ae23f45688da90206246c0598ec50dd21bac3708ad91bb226845678cd7023a469c094cc2d0836114c2178bdf18f21b1c741411d8002035c34c80d10252194c142811c825300044cd86570d0e04765fd8c5717be5ad463c410392a2000401480070062257c34c88fd0ede3294066800109fa13d471884d115ae279406b81032bd632ac1128bfb18ae2f7c6af88ab20b5040e00084fd295e13d471880fd011a01d4125958509520e7a066c00115821e9c3d6899b219a50d432f8657011a26742c380cc81af00041df869f028902ce000895f093600c401480070d3202cc41b8ec511f22b446d4891b01ae493431086f52dfa2b646ec89a10c6630b420d811c8167000431086f50052001c06b876f05b602cc081411d92ce48cc5eb8bfb03fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2111c53f000108861fb8000843f38ac000421b844e00020b9c173000108666598000811f023c000421594e20002109c96b0001083e4f7800084174334000420994060002101ca1d00010806575800083ff0dcc000409f813e00020fed69f000100d601a8000814b029400041fb858200020fcc6a50001033e067800083ef0d3c00041f5855e00020f9c2ed000107c6463800083d728c400041df8aae00020edcdb7000107665a9800083af369c00041d3941a0002046c08d000103b60768000839338c400041c785620002074c00501d107067fc8000837f3a9c000402d805a00020dbcaff000102460488000836748dc00041aba4be00020d4d2710001069e360800083470014400419d9e3a00020cad0270001064639f8000831b5b44000417f800a10b20bdc96f000105d6b5f800082e35954000416d893200020b5d39d0001059eb7e800082cb4784000415d953600020accda30001055ea26800082ab001434e4153800a10c20a7d369000105369b58000829348840004147a41e00020a2d21f0001050e82f800082834104000413f9f4a000209ecdc9000104ee6bf800081fb03f400040fb81f6000207bc0f7000104e6668800082630e7c000412f800a08f2094c0050471047e1d38000823b0e84000411786e20002072c00501c9045621d8000821f10f4000410d88660002084c39d0001040e1cd800081d7094c00040db84960002060c251000102ee121800081530ef4000403987860002018c94d0c1e00040018371006202ec00988a3025602a459d8bfb18ae23e401c85ad18d2035c63c88a101b6327201cc001015200c400180c7007232743f381391ff2030201cc00100060dc401880bb015223e462b8bfb1676228463c8ca50002039c0bc8039010503060608b1309423b9c01b8a670521036e000876f0fce5b3c1b880fb23be4da40b940d980020dc43b8827b2da2041206bc0010d2603eca8d861f0fa213f47f940c18002212c432843d02f603dc1b99220817700041e1825112e6053a054c031114604ac0c780bb015102e60f481bd036e4772054c001000600c40c7853f017202a44798c79193a2cec5fd88f9104621bc0608ca481531ff43b781390152032e58980368173000430286a90ffa1c8c3138b8107da236483296cf00e902a600087fd20ca5b3c9b4807502f603dc1b98a8a8063183c0188013114604ac00180b911f22b446ef8d7b1b52032c59d8c9317f6310c62b8c69194a2eac2d6972d006e02a437d8c9d20021ddc43c8b948197000400980b911f22b446d4800301f61a7c06596fd0cc203d48c584c1263a561a065c00106e21b84a1a89650876409cae282c52b0a34fc03d8221099a582a063c0010dea1884b7e40b9914604ac06380bb000200c400980c70d52228c00180fb017223e45688ad71676324c5fd8c43193a377c6d489e515421d8c8988eaf1d9a02d42e98ab301961c1c8f08875044a4c0a065c00101f6218433091e109a22a6205cc00101f600c4009800306e21fc40659435204e15f481580b88197000407d86a906e22184b7e85fd26d2478446d8a1f0645031e0008003194a05e401b86f7162600e69b482c51d4d00de000837102f200dc01c40318c1e000401888a30256000c1b882c101772cec2d68c688063000c01880610b1900c6018800100060184815837105820a0447b8ad11bbe36a40a6896518c2322c036c0050dda3f8c0cd872b0c6a489c26d863b0bc20b943a78cba80c300041b896bf02f200dc58980398942007c175858912d100c60018039205600c201fc7230bbd00c60188f651016013435486050aea1344b3240398002202c1e1804d1a2e569403a8031010605e403681a6806f00040bc82cd14de1dfc9b4884f1111004e000800306e210cc1df80132d3e25049a183a100e203b401b849b129e369c2398019143a07c401c84aa806f183c00083bf00060dc421983a101a24e6401b88f715a235ec3ec403780020efc00183710866004c1d0894101da5a7c25081fd0dee003c2c58945042a1552009c00312be00dc01f80130c1d00fe00083bf0866126c6d38473143a287c01c83a7095603dc0f88622802700044af80032732121c095801300c205bc01f8c6880c3324c000895f006e000c009939918d223dc5688ddf0142018462b40a1823e2cba030c0051af6377cb9684e11b52121c00183db01421bbc05d902b2bb2018491340bb800a35ec6ef972d09c2121c00183db017620e47f190db00c3018439540bb800200146bd8ddf2e5a121c00183db17ea02a464b8ba9106e3f8c03090da815313846ef82670ec635846b68b3d0a1a19da01bc9510c1e254401b403d9af636a404540378002257c01e800327323ec4243812b006e05bc01fc6e50c1a000c1ed88f71d9e3bfc5688b23189613746bd8da9011621049ca40378002257c01e800327323ec414088f715a2377c6bd8da9006e2594aec86ef013900de000803d12be000c9cc88f715ae2a845248ad11bbe3ec401f880f015200dc63c40a980020efc21983710d261c8c041806f01fe0b14126834b140611c420388e7056a04fc7d9403f800210cc01f8ba8814336b476282e900060f6c42184e10175025e320800080ff00047f180a91d0d01b637b87250b02108202dc61f0a31014e00089990b1e1bec37b80a1060500de64e8c9318ae) (ReplayFast.packedGroup 6 0x3b1448d819b02de135c6218b5718f2268c2128e93067211542178e2313921b2424981e92ea606f486b416f833630c45f48b59084a1542073c1f902de00840638013011e23ec5688d7b01c22b6c4bf8da90006126c035812b106e20fc4208c6918862d5c6528bab0672039c2258455029e06d40c089c9027a07a4797416f8042031c009808f11f62b446bd80e115b625fc5678e2519ae2b5c55e8da91bbe126c03587b103f206540b78ec51236135c1248c4316ae31e44d186ef084a3f847a984191c460b8c4d5416f83f2023c063801318622c5c5f48c5d11f63b145688ad71b522af448d8bc316b2259a047c06b0006045c01c808f0502031c24d8021002605bc0fc82550492310c63c8b3b134623dc7628ad115ae2b3c37686ef1fc639b41f38ddf157a335c00284490d2a136c01981dc84ab031c24d8c6883f3126c14c416f80d6000c08b8039011e0652035c021002601ac0fc825502de028c13a8c31162e31645f48c5f11f62b4456b8da9157a208c14f8871113909d60b7806b00cd05be0b7825580d6000c07d869f04aa3b1437080b30cc213f40a742558d3e03ec0fc806b002600c400181171d8a1b8447c866115a22b5c2688da913ca246c2058243044a0b7c6468c892bb649d45f741f980d6000c08b828103f607e41488003022e07ec0b7c02102dd07e6001811700d607e210ac207034501ae010821500d623ec5688d7b146a038412a843f01460a3c41f88411b5a039413a41cb9756072a13ac013006208540358255051e36b401088fb15a235ec07080a304ea2b5c4f2812b18b2317c14f829484ab0084035816f802623ec5688d7b01c2126c14c8c4304aa31a41d68c78814700c4095816e80d7085403580210062000c0c78817014603640fa831a842b01ac41b80210006045c01c820f0182088c0fe822f02d61eb406884d109e6580c47b80ed15a246a46bd95aa80d706540358021002600c409588f915a22b5c5678adb1bbe27945508cd712fe02840e088391082576c61b8c6d19122fbc309829f1d4a099c1838049050e0da44c289cf025d07066ef80a11b52323461e8bf5192e31cc1ee8845108602d45b3876304ce2acc3df85d30a2e21d401983090626064c22441958062126cbcf406b8042004c0188003022e07ec486806b09361b9432a8195107230dc63683ad19110656010812b0bf501ae018979e8043000c349806b032a00840e080d7002600c410a8ec511f21b8437286e90dd61e445688ad715b62c5c6318be91b522af44bf83391d263d4c48d85ed0b9610942178c690d921cb42b68492832b000c018806b0382035c00982151d8a06543728c6118d21dc413d88ef033a09f60c684a2842b0704001806b022e07e67f282388383000c03580d7006204ac08b883703821dbc010816f107e210447d8ad1146a09f4055802f165631847ed80e51b590706145800300d6035c349803103f2205c0e084a304fa085439682c884fb04ac0018013006201ac0ca80d702de20fc14588f915a228d46bd828f1b5a0ba4634860d15ba03920fcc00300d6035c0188013106e0654145828f1b5a102c34981170a7a0a84477872d140a0fb4144827d11be07e406d825b221603dc4dc42a18006004c018806b032a04ac06b828b051e36b447c8ad713ca0a543068ad11af62b741748299107e0a842138449130e012464e8ea517f50a860098c42853300c4655429585d230c458b8c6317d2317c213883f0397072c752428f802600c409586e50dd21bac3c88917162e318c5f488fb10820ce456d845512fe2724214428b8006004c018806b106e065406b81170072030411c822303fa08bc0b5840b0f5a13ccb0180ed23523cc4630419589361aea035c693002600c4001806b030e0a2c0ca828f1d8a23e4372879115a22b5c58b8c6318d22fa46d48abd1ea61cb474985cb23420f34437853d00b2342c40c8b5e851f0654762818700d60a2c01c81950d26000c08b86e511f62b446348da90e5a246c1e6840b00b2128c05d81308517061c03580130062065414a8ec511f21b943c8828f15a22b5c58b8c6318ba242c62f83391bbe36a455e89e515423d4c3c695f5142e0a2c2a291a0852b06540c3806b05020a46762828f8062004c37286e90dd61e4458b8c6318ba29f44858c5f15a22b5c5678e871bbe36a455e8aa119ae08d450b842f03461b24440419580d6061c0adc031121a1b94306812b02de20e441f8841164623ec6d68ad1146a0392026c8ef007201341448637112244b4690815b1ae9061e018849b00261aea0b6c49b022e20dc3878083058a0454137807a80d700c40098003022e03ec0fd80c7142201ac30f82970dc21c1c08a819502ca287c762870f032205b40d681d50d9e13b4417883111b2061c2c942858072023a116c83708961c3a0cbc1170c422392072c12b1c96065c031844914a226b411680e484eb2f945f48bf1075a2faa137c77f173d09ae28b803280031314000417782ee0002002c0050e5509865d68000842f085c000425b9582000212cc99b0001094e5d4800081e703cc000425196860002127c8e1000109365da80008497226c0004247932a0002122cb6500010416082800084873bac000423f872a000211ece15000108ee2f5800084734d0c0004231800a176a117c9730001061e0c380008457154c00042278b92)) (q (ReplayFast.packedGroup 6 0x23e45688acf1bbe335c7128e0f0062013464e8c4318f22f7c76f81110c261c6438d80b725960da41b58954809b40ac00181750426033c10d88f3047d00c6815883700623274001902b0c3e23e456b8aa102ea20dc08b8c930ec60144038804d00e2187c81588370dc21a1c03282270cae462c8d4405180ea03f414b404d9b5a102c343829700fa04c400181170206094446c807b059a02342788587039e3a3c26740318c3e000c0ba800b022e043405483510426024410d824f049a4c8c2788587099e09fc2908051207a0aca014d02b00435e7c009c0610005002e01880210cb2004c33d8003022e002c02c8187009a18ac0528ad7159e2af44f28e250c1e00a43248285117a0e343ab8f530b9601ac332862d0b1a207c055924d10aa438c07b822502c901ae07d80f503fe036c0a784fd013e38d2014c04d014a2b3c7128ad713ca2af4010862b030e016400580130062196433d86cb0256256c014838d0eae228475288710146190a026c18700b2002c01080130062196433d8003022e035c33288f915ae2b6c55e89e512fe01ac3b788f1050a0e343ab886f0c1e44fc68586431eea048c39680db235624fc298845d0fca4244026825f26a901ae001800b004200a402188ef00d500a6010800b0006045c01c8029028e163202cc00b0042000c08b883700d6029404c86490ede22f402c80fb01ea0964325822b03fd029601087108133008404c862b106e00a41c681870016004c01886590cf61b2c0958ad7159e228441189e51c4a190c43988711d4a028e0c780490cca260c316847c8133008441b80290016000c06b806b11de010c02cc0ab0b19010e08b858d1c3609ec13e402980160084001811700720304111820f03fa08bc3d6816b0cca1344b0184f30b7603440768d8f16da1824306868b0ecd002e01080130062196433d842b11f22b4456b8acf15b6377c6bd8abd13ca38944bf8029071a02643ab8f5310de172c005862b0c1e126c02180590146199452b862d009a08cc33740a38062008432c80130cf600a41c688f915b625fc2158ad115ae2af404c87571ea6172c19c8ddf0006010c02c90910816064c4f281170c66090c11282df051a168c11b405988ca119c40f40438042004c01888f915a2377c5678adb12fe00a41c680990cb219ec56b8abd1ea61d5c43785cb001618ac66b8aa108561b2c1338d3701462d9c6f7822908ce0dac06f400b8bda004c010867b0062196419c842b0006010c30788ef1a161a4c396893f08ba11e4690849303c21d7c051864916d6221c02c8ffb0016237c25185990e720b3418b40a395ea4f4c2d1804c81330084014838d002600c447c8adb12fe2b3c66b8ad715422b4421586590cf61b2c00188370e1e20ec41e804d08ba183c2328467039a19243b1826701323abc6f7862b10e2145c2d88b6681331d8c0788eae809b004c010867b0062196419c86cb00060f6c848819302a500a60098031004223e45688d7b0856196433d86cb0006061c02680290c56028c30986490c1e02643328a570b1a03243bc96e906210266001811703f500a602681870502004c018802111f22b6c4bf8ad715422af45678ad10856196433d86cb0006045c01486650c1a01ac47780990c92163444586930e5a058c690893e8133377c3b18a171a6e4f4c4d38b3d09b60da42a7854d13a61b2404c8128809b061c01c8031004223e45688d7b000620dc387806b009a028c3248777018e4bdc064888b0e8223b433288110f1620bc8de80d107de0a4c08f40a3830e00843158613006223e45678e2515ae2a8421586590d961d8ca209067134e190c1b4836b014a1994316808f8bea249a026c031004201ac001870f106e10ac02687610ec6192444583a30e81013641b80310e1e004c01088f9030e01ac0018117005219943068659085620f441d8ad1146a35ec56786cb02562cf44d3836904621b9cb74863f0ef222a434b8717009901ae010860e8087126c3074021811e0084009812b0006045c0358043087e028c072806715ee30c447d8ec50b062b4456b8acf15b61bac6d48abd1c4a25fc48d840b084a115421789c902b6317411c80e717d1056e047801300d6010c072806718623b143758af70146160c47d8ad11b52246c2128455139211244ec89d1085e106456d897f159e389456b8abd004210fc09580b301cf3a4c19c8f530b961b2424981e903721c6c33540b391f62b446d4891b084a2b3c66b8ad7157a377c5788cbb25261ad47998f10808701ac0478021002600c4001811701f607ec34f88f91d8a2b4456b86e11b5227940b38661123603d4268840b048602cc1128a1f05be06fc2008c8d2bb62fbcaaf81d5051a005c0218b1e81cb01ac047802100ce3162035c08f00d600840098003106e039c41f8841107205bc309815b0ede23e45688da9146a06f457b81dd015631847ed80e483bb023c001802100d620e40b78613108220fc634914d01cb039459a41bd81f6065403980eb02c9065608b8173286a08aa0adc08f000600c403588370e1e5e7c063815a82df20dc6368c7118f2031c05540e7906e023c03580310006028c07d8cab11da031c387876f033a03d412c80db09fa0592063c8ed022e1ddc44586370209023e04780c709360084009812b11f62b4456b8acf15b635ec6d48abd1c4a25fc07081f901ce) (ReplayFast.packedGroup 6 0xa600180291eca40ac009800b022e00fc645804b87b201fa01fc029090e322c47e8ad11bbe383c6d48f652056000c1ed8ec51fc608d43cc819b02fd00a601f803b007e002c0148bdf0026013c62188f915a22b5c5678adb1bbe2af4712897f1c1e012c63c909517f6324c64e979f19560ce48988e930b0622c490e842e809f00fc005802917be000c00983db090e23e45688acf1bbe335c7128e0f009631e4655909517f632744118267079e0032025c02911f22b446ef861f0d0e324c64e804b195500fe005802917be004c01f8c7911ee2b4456b8ddf1af636a455e8a491c1e013c634860b2cda015c6218bfb19263274bcf8cab22624bac0968f5280af00a401f8c79002623dc5688d7b1b52013c634966d0c16377c707800307b6121c5fd8c93193a5e7c898805702fe246a027c02911ee2b446ef8e0f1b5218cc6498c9d2f3e1d8c48d80e31d8900fe0148003022e189c02780830e4605b408a82c51d8a09bc370807b0a2a00fc67385c6809f23dc5688da90006045c08680610a2a1b8448c8837010603fc162894504de0c5a014c0290076000c01bc179006e2c4c08a82c5037d00ee0138c688053228c001800b0026013c4af88f915ae2b3c4f28a4915423894014806b193a0f6403886e1007601e4044c84f034d00ee0058bfb17be31e401d8c5680f31a6c30282210c6e22ec2b9406b822e18840c48179029e01ac0df402992be000c00981170c3e1a1c0e3900104f601c437091a70cae00a43bf814b059a4c8c0848d3e80e3004c00583d90006045c7628dad106e102c127935f1a7e01ae50f815c8053089c1108075058a06b2011d02b0161004e009849b0046009e30686e500060f6c47b803d1b5a3bfc5688427084a009c6bd8da9146a2c4448c85ab00c6115452889bd25a212c412e40238052004c4a6849b0502002c58b8bcd18c6243462e890b18be23ec2c18ecf1d0e2b4456b8acf0dd6377c6d48aa119ae08d421781a3040e078a009c0131eca40ac014828111f23b145688ddf1af636a448d8c8b18d2066c31a8057046a3a1c10a8cba8027008c0148281001601ac47b8ad1159e377c6bd8da919ae3894707801317be31e4634860b2cda01c43768111159a4c14621979f1fc61094224841913a2181c0198af10a2e3222038c8f715a236a4038406b8052004c63488f915a236a403586e500e35e7c48c406b8046004c029c8f915a236a400181170c4e014c7f1891908161b8428a82cb0e4609bc12385c680a705b400140138052228c00988f915a2377c6bd8da91c1e31a4372860d166a246417485f7007a2c448c18bab01aa16ac46b87ef06d21e12011c029090e3ec40118f652056000c1ed88f71fc62b446ef8da91c1e259437786ed00d5008e0018061001600a47d880a9090e045c01e811b05d6008c5898053128a03fa01ec8f715a236a4372803d123101ae0bf82351915018623782cb040500f630686e500060f6c47b8dad1dfe2b4417480270b5600f202cc6eb0dd21e3c11a81a3040e40fc4d3402980d6126c030805900520a04005894d11f22b5c5678ec5157a389437486eb00e22f4c6468c89186e31b484a8e6d12b63524bc94071801623e45688ddf1c1e126c76286eb0dd22b3c7128cd715ae2a846d480710ec6241c5ea8c971872425473687f480e3126c76286eb0dd2335c005878f046a068c2178207134e184c5e78c7303c631ba035c05900520a040358f650c6623e47628ad1159e377c6d48e0f1236066c6458799046a1e3c0d18207134e40fc071406b80c20164014828100d631e476288f91fc61b840cd8ad10816377c70780711886184c3748425089210644e889d9195602cc64940718006045c31088f32076453c0c180d280d7018402c80290502004c62188f91d8a2b4437486eb1bbe36a464e8e0f123610946498c7908921d8c30989d112d9018603580a900523d94001811700c101ae0018117012204340548213006209342788261028601643be903b0b0e133c479849b03ae006404a80890a710166014805900d6002c00188ef0c3e3b14370872d0d0e071c4a691a706fe4012035c8ef0006045c9db861f0efa087c1868ec480b3187c01480711926000c0148ec50dc223e45688da91236102c03c819b1bbe383c30f8633050201ac374805880d736a448d840b0dc2000c3318281022e1454035974705961d848a28835048e1b4c2e340798c3e045c05482130122033c018824f011a089c11f86530b0e19d426740719eca322c3438ec511f21b8456888b90cad01ae6d4891b0336377c3c782350f32068c22a861d040e28da030c07f1915016600284d1240900a6815800b005220fc420883917a62c8c644805918da23dc56b8acf15b62a8466b8e2512fe5e7424d8613212a35240308c3700f204443db8517016e0da41b5871d0bea0cc490e406198da126c30980030016045c08680a9042602440eb84730062080c130824f049a01e403b8a5c80b300a4451902b00a25e7a014d02b001600a424d894d17b22cbc64b8c8d108a1d8c0288c7311ee184c5688ad7159e28dc6d48aa119ae38946a4909500b230f405a8ab3124604441b4836b1292249a02cc49b18e6184c0058003022e043405481b30286098403283fa80a3000c00581170c3e4edc477877d043e0a5c6d7804da3fe0642018c1b3043500a6bcf80290016))) (q (q (ReplayFast.packedGroup 6 0x35ec6ef86cb002a009c3158d4902260ddc43981ec804b18343344015800210ac0098665001e001432c88f715a22b3c7128adb12fe192424d860d0ec632ec011867b004e2b5c5508abd146a377c365801510e21d746ac85d10b9a099c59e820d0d710056000800f000a1964009866511ee2b5c014866315a2008c33d8abd1bbe126c21586cb00060f6c23e84a7004a005402f853d03d900a65509441085500966ef845705360c3c4de86e70049009e3b1849b0016199c6bd88590c1a000c36583db036a0204977912d0c5623bc396893f08ba2bf40f38b3d06d2054c0cd87ee8047002c00181d7020211cc086811700e2163200ac00100261994306800b0cce23dc5688d7b1bbe10ac36587790f165ba406a809b08d5004e0008003000a004c00780210b19004e000858d000210ac002860f093619243b186590016199c47c8acf1c4a2b5c55086cb00a218ac3099095197651041b4836b011d003e000860e800b00044a6860e8003001424d80010046003c00580130002001424d87b100fe009c47b809518622c5c5e68c5d18c62b4456b8acf1fc6109c21285831bbe36a455e89e519ae10bc556801517d23d4c74985cb10ee017444e40159fc6109c58b849b0b06109422489d1085e275c20c8281002a10fc0598c58802b000c018828111161cb468584a3079a538457883f88003000c0028013001e008424d800b022e00a40cf840b00020a041ec815d03b2047450f821726c603f4200801501e9000600280030026003c0108c8b0006045c0098005001e0084815800b00523b14370800109361ba40cf819b11f22b3c7128cd715ae2af45688da91bbe016446888d318e2327c5eb8c3b1dbe0f9c21292930e365e52014c95100090086476849b022e1ddc063888b020a1e6c83181df002b11ec00b400f929a0016652800f007600140058013001e23dc5688da9002a000c08b802107b200a47f18919081600b42508ab9023900b63708003022e00b417582cb2e8e1b4c2b0402d8006002c36c84bf0dae040497b858902ae110a014c0050042002c00a83d900261ddc0018117106e08b497b85b9030200a46d6840b1a7e27a453782c50942171c08e8303035e2e22014c8370dc200a45cd84a10b12053c53740218006004c00fc8f715a236a40308253106e246437082eb021a12841668a6f1f5e1b544fb8944800b002c00788f715a236a400a80212bb225940cd802d003e2b3c645902b05022b646ec8e2519ae2b5c55e8ddf18c21bb431a80050c762f7c63c8cab18864c041f384250d290086007803b0006004c018877711ee2b446d48117094200847f1891908161b842e389e905460bac16597470da620d2018c777022e02ec1398e7a805b002c009800f11ee2b446d484871f6202a401e811b194a000c0308253106e2464014c6e105d5007e140800f11ee2b446d4801f12ca322c7ed8013001e23dc5688da912ca00548158ddf014207440368c60803f007c00a800f0076014a00fc281002a004c00788f715a2377c6d48d7b090e3ec401e801f2bb225940cd81d10139007e001800f0026121c7d8803d00c2094c0238514800300048d3400f994a005400987b10016000c08b83db024a003c014801f11f23b145fd8c9316762f7c63c8cab15a22b5c56786eb0dd2184c6d48abd13ca335c7128fe307ce4254016817f0fea121c025402d85ca19bc0e24029801e000c08b8013024a00540058281003e00a447c8ad115ae2b3c7628ddf1b522af466b8e250dd61ba448d8cab188610946498bdf18f2184c1f390950d2900a63bb8117021a02a41098091005a00c413081050e0e089c12686530b0e073c3e984ce803f0054bcf400f8006004c3bb8015003e003c47c8ad11b52246c20587150006002c08b83d902ba287c8a2807b106a16240d3400f8c42004c0018117024a1ddc00586f5001e0bac15181270596091c2b2808d0f29007e3bb81970c42045c41b822d04a64bdc0c0801f0dfa1c040a782bf00e9007e25f801f1b9616240d54015994a005401d801300061ddc43c81070195005600180130eee21e4083895f001600541ec808900160f640018117105a18dc1008257011a161c0a640158082004e014849b0026000c08b803f009e40ac7b2819f11f23b142058ad10dca377c630805702ba089400a404f807e00a424d80130016013c03f88f915a22b5c56c8ddf1b522af45508dd91c1e0254762891b0dd21bac372879118c62f3462e8c5f17d2109450b93d31ea62c942178449113a151425389ad03ca03a204ac027121901fe001800b022e04340eb8473020201c607f8faf0435013e01f80030052126c009800b022e18cc47b8ad115ae2b3c6ef8da913ca335c7078057009e3b1448d86e10dd21bac205806b00f2089450f840100e211745e98bef191231b4133800c80e3002c00183db00e210942248a3b1a6e3e3429e872680f3045c0ae407197ca30e4898817e80d7045c9db88ef0c3e469c3be821e809f004c005805711ee2b446ef8e0f15b625fc5678e2515ae2a844f2803f0052126c027806b17a62fbc6448c37191a31b4aed8e6d0b0642546a4921d2f261124134826513a204bc93c406b802600a402b804f11ee2b4456d897f159e335c56b8aa1007e126c41c81c0809f000c0058117009d015e4a88028809f4edc3be877f1b5e0f640bd403f929a) (ReplayFast.packedGroup 6 0x199c47e8acf1c4a001c0018117117a1824476849b111600b400c862b0dba11e47ae952e801b002c00a8667000e00040018117000a22f4476876f00564edca3e80f50c86113c06d838d022200341ec889f03d5005600380010006045c00288bd0016126c00a801d001a23f45688da9003e1b74817840b049605dc0808149036d007e0068003002a0014000800b022e3dd40ac83d9163254aa00ec015000e00040018117000a22f424d800b005a1b7400680191a4202ac48088550186053c12540199116045c1eb8810802b001c0008003022e001445e88ed0ede00ac9db80f5089e004c47e8ad11b52003401880148027045c45e80f501b6031c42a801324990016002858d000a009432c86490016199c00c88fb159e389466b8ad715422b44003849b0cca1834365801d0c564bbc6a48111296e1edc05b8517167a0da41ac854d11621ef200ec001000a01a43b88019000e002c00188ef0086006c0a28159053a063200cc01d0b1a001600180070936001400c800d001623e45688da9205e102c0008117049603446bd8b1118c10066002800d0006001c24d80010016045c3b8894d11f22b445678ad915b635ec66b8dd912fe006412580d1020229bc09e845d1a42170c00d80e11622317c5e68c3118c60dec84680290b06501413688ea803723bc251819c80330034003894d001623e456d897f15b2376456b8aa115a236a40008771000a126c001840b029e2cd448e891b0b36215462f8b17179a30c463186eb1082112409a8027018206643d68c452c0613cc01487bb235202b2002c00d0002002c0018117000a237c11d81f10496197c383814e800b000c003801d001a002c01288f915a236a400f849b0002045c018824b002a03f40608161000a11ec23c8d210e62006400d80170a6e3da40df807509fa17e412d8d1f1271006607e8097011a00640a44005803a00340128003000e007c000800b11f22b446d48031002a0584002849b15ae30ec8468ad91bb226840608117049603f45678e25157a25e420084032e3a057c63886130ab642541fd85a10e3239b421784a7060200cc885807509fa096c41b895b192900ce7fb80968063102c0a7891b0e0e20dc1154025929a001a00ac0030002001c00583d9002a126c08b824b02ba03f406d8025042e0a0c05f40258936045c200840305a202fc0498018803f002c00180070002045c9db861f047607c432f85e70495007600680070002002c0018117129a003c12580fd01f2074c926807501d60b1400a82ff055201e2007c14f021e03e2006c951000f183c652800b11f22b646ec8001001e26845688a351b5235ec00183db005a2f7c63c801f0c26001c621908d001a31a43728b3500ce2c448c18425106e0c2c06a84d10832127465e89b7149a114c561400d805a31e40058bdf0ede000c08b802b003a315c1ec8bfb008a044400a813701a2092c0ca8855029d001e00f8001001e002c5ef800311f22b646ec89a1159e389466b8ad11b520f6c24380311956160c0038c69166a019c0128154800f00b463c800b17be000c0888613157e045c0038bfb005600ec62b845d23ea003468082630066232200fc001001e00b463c800b17be23e456c8dd913422b6c4bf8acf1c4a2b446d48003003e00dc01e8c43195631a44d18abf1cda00a45d584d70222106498280c4807b000c3b7800b022e065c00e83d9002a00f408780fd049500f63b7924d03a601d43e38120803b007441b81b6807704343b781171f5e03fc0829435007606a4926403b822e0434200813900ee3ebc3b780cd105a13d40be82a2803f007c0014031822e001c3b781850fce212c43c831d216a094c41687df200e32e4177402d8006002c08b8f75024a04cc4a58159031a0b3413b83d903ee155408686c314de06840ff400f994a003c47c8acf1c4a2b5c55080010016000c08b8b3b193a2f7c655803111e631e470d81110c1200b405b866d260a4254469836906d6145c2fa835910e61ef2018c00f0d76003c6558003000200c42c18c9d167623e456b89e515a236a46bd83db090e04fc5fd80a704ce31a45a2808a80631dc408b80bd010604541629145271100b608b84a1031a0b3413d8271005a04fc0a78d3e805b1dc442a8888804f2fa40058bcd11f22b3c66b8ad7154257d46df8fb70f821da4274810b0f6d003e007895f11f200040138ca48053002c001811703ca119c244848f08160344125402795a236a46bd800b0006045c01b8b3508161d2c125400f801e3292011c61f0d0e071c02d401580e603ac0a6401381fa0592007c001000608f4009800f18d1004e6348001109608f44af800b00060f6413d818d0c3e1a1c0e381db012e03ac02d400f91e60362002c00b17ad0006000858d002a003c001811711161ddc00285c30675001600080130cca003c00286590016199c47b8adb12fe126c2158ad11af6216400a800312a219ec01180251bbe1b2c1ed80270c5600a441e8310805319ec32c86cb0832054c23e81e70602117440840279116000c00586670d960f6c3968d0b079a3eec2aa845d07a2079c469837502a5008e00586670936009400186cb07b602042338e2f03ce0cdc0a94015800216340008013001e001432c800b0cce199447b8ad10c92008c33d849b0c1a10ac3b18cbb004a2b6c4bf8acf1c4a2b5c5508a49157a)) (q (ReplayFast.packedGroup 6 0x1e6c00b401b801200340088117100d00460018001004a14ec00689dd00162a0c4a8965914c1002e0048777001a23b4445800b0fda04ec44b900716f21dec40884bd14ea032412284fe80170074001802500020024006849b13ba002c0108a250c1a1b9400d8009001a0324005c003004a00044ee800d0936004429d800b144a1834372891915ce282c00d800900020034445877711da1fe43ee825f004e3df4530400b804a000c000800913ba00343bb89510016298450c90d515ce282c6fd8a270e5a4edc34380f280373d2451c4011804a000c0048001106e20e40db89dc801f1ec4004c00300020094500802714c2003c51280111472008c003800d0012126c54186e512322b9c5748a5f13c62af47528f530a8a460a004c001000600240608023001e2894006849b0c1a1b9448c8ae714be007c08b801b007205ac41381708037000c01280050002003424d801f022e008c013800f144a1b9448c8ae714be00243b880c1002228e45308a011432200c8c18a2709a2006c0b88219053a052a00fc0250002000c0028a01002228e4011802714c2003c51286e512322ba455e895b0abe2b84509860d0a7607bc00f8953125200541088769010d008e00e8025000600045008011001e2894004802714c220dc3e5877100462a0c00688170672099c24d87a90f4e1b9411284d1050e27846bd91828047000c000800500121f2c3b888371402004451c800f144a03043d684d12c06003424d86e5106620b415b886f003e46a400d8a270a26460c2c28a5b0e3234ec7128f952c5e046200fc0010006009c530853b03de104c22f963b1b71004600087cb003a00040128003000a14f40078a250012009c5308a010ee200445418aa304f6099c0c6800d0936006c3728a27003e24645738ae914162a7c55e8f531d26256c2e58023090a18bc557826b0f7d008e000802714c2119c264401f803a00040028003004a00243b88027154609ec0c6800d0036289c08b800f005e126c5308a83067228045128837108220fc00f8029083200ac011890314b6277c5148b1125e23a92015c001004a00243b8800f144a009c5308a0110de21c4439882d0aee11f40188e2f12fe29e2014c0250002000c0138a6115060ce40078a251756499c90e401f803a00040018025000a2a0c500802715460034004877104f6063400d883f1082289c08b800f005e126c5128a61003e008c4818ae113be072a011c025000200145008267004e298419c84650046282c54f8eaf0f8203743db40238002000c0028025004e2984232800f144a1b9453b8abb15ce22cc5d5802c803f00740018001004a001441b80090ee2009c551827b031a003400d8a27022e003c0178a011506099c437887110e620b42bb801f0046282c54f86ab0772234c1b4821d0f7d008e0008003000a0094006849b004e003c5128a61140229dc16980311161007e000800500060094500887310e220fc42080271506003c5128a6108ce1b2423e842f13062eac0248ae713c63a92008c003000200243b8800f144a20140cc8219106e1344006849b0dca007a007c0010f96000c00e80010012009c0078aa3022e004440b81d303ea03f40878172802300740018001004e003c551800901b2236c27d820b0349003e000801d002200243b880270182083c50c8029147200340118a27005614ec08b800f049604c407e81d301f2493403a82a90482025a015c005004a00040018a01004e29844018ae7273d008e011868700de06ea014c80509f60862008c001000600740048771004e20dc0088aa3005606f4007881707b2074c4098034802300040028025000620fc420883700121dc40138a611402030410781990a821eb450c8a3903921344006849b276e289c30981110a26200c7338a43145a29b445588a50bde29245508e2f243a152c3e0826d00a9002600280010006009450089dd002220e43b1849b005228943728aaf271e24641b5836909b6138c5738ae915c2002454f8abd164a28cc5288a1711d215ec018c0030dca18340e194b4805300043e58003004a00040188117140227743b188390022009c5308033144e00a45418339140e099c437803b006e08940ae814f022a043c383806502ce28e42458a18806f000c01288390f1e37b414340298002009400180050022126c0198a270c2628044ee87631072009c53082810016286408880291472144c40186ff1e5628b457389270752501405a8a8f13a62bc2014c001006228044ee8763002200dc07a80bb0296097c01d886f11221ef46908a9d1b5200a201dc01d01ea236c46f849b20c618dc23d879b002e077a01bc69b022e071c032807d058a04541288931080100ce00080110062045c477861f00d640ec0a08daf286a087c774804c806300040018025000a004424d89dd1072009c5308a010a7607bc86a841308be24a40a88ae715d22b84a818a93153e2af45098d37142e0f8c10284ea805b10bc19086730b8a1ae2015c00109f61a6c41b87cb04b2082c0e3806480530004012800313ba20e448d891908161b847d78084804f25440064025803a0004525401f997e460a00ec0010c990056001841308c605a41f2400d80020042005c0fb03e607ec34f8167298e072432e81b10411001e00087ca800b000470340038d5e000600a858d00160004002800d002a) (q (ReplayFast.packedGroup 3 0x2c5418011002a003424d88ed1116004c51286e5015620dc926891903162b9c5748ae115da278c55e8a3312fe009c53080190672117423c8d2108f6124c19985c3291e28e47a98e930be2018c2178ab5138a21dc02e80b8802b00240008003001e0094008800b150614ec006849b015e28e400b802714c207bc9d18a2d145628bc5058a15157a00547a98e930bde26ca00bc00900220034057800b0eee20dc07780aa8023002400e800b0eee003447680110036348400b90f1152a149c40c4017800600940048001003a2774006895114c2002c541801b08ba004452c840b08f611e4445849b0eee0c7413c882f037e) (ReplayFast.packedGroup 0 0x38003001200040128005001e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2687,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z3568,Z792,Z792⟩,⟨(R Z1476 u125 125),Z4051,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u112 Z2048 112)⟩,⟨⟨(R u7 Z296 7),Z2837,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z951,Z3752,Z951,Z951⟩,⟨(R Z1583 u91 91),Z4136,(R Z1583 u91 91),(R Z1583 u91 91)⟩,Z2220⟩,⟨⟨Z469,(R u128 Z3083 128),Z469,Z469⟩,⟨Z1110,Z3904,Z1110,Z1110⟩,Z1742,Z2362⟩,⟨⟨Z622,Z3341,Z622,Z622⟩,⟨Z1275,(R Z3977 u63 63),Z1275,Z1275⟩,Z1880,Z2537⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2733,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z835 65),Z3606,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4083,Z1493,Z1493⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2857,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z989,Z3789,Z989,Z989⟩,⟨(R u128 Z1623 128),(R Z4159 u53 53),(R u128 Z1623 128),(R u128 Z1623 128)⟩,Z2263⟩,⟨⟨Z513,(R (R Z3183 u58 58) u61 61),Z513,Z513⟩,⟨(R u71 Z1152 71),Z3922,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1318 u122 122),Z3995,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),Z2580⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2768,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3645,Z872,Z872⟩,⟨Z1516,Z4100,Z1516,Z1516⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u65 Z402 65),Z2898,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z3833,Z1035,Z1035⟩,(R u65 Z1675 65),(R Z2302 u61 61)⟩,⟨⟨Z556,(R u128 Z3292 128),Z556,Z556⟩,⟨Z1190,Z3940,Z1190,Z1190⟩,Z1803,Z2427⟩,⟨⟨(R u7 Z700 7),Z3467,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1414,(R Z4013 u63 63),Z1414,Z1414⟩,Z1952,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z902,Z3712,Z902,Z902⟩,⟨Z1536,(R Z4118 u53 53),Z1536,Z1536⟩,(R Z2169 u122 122)⟩,⟨⟨Z437,(R u121 Z2943 121),Z437,Z437⟩,⟨(R u6 Z1071 6),Z3873,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,Z2329⟩,⟨⟨Z583,(R u128 Z3312 128),Z583,Z583⟩,⟨(R u57 Z1223 57),Z3959,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,Z2488⟩,⟨⟨Z739,Z3509,Z739,Z739⟩,⟨Z1449,Z4032,Z1449,Z1449⟩,(R u71 Z1999 71),Z2644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3574,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1480 u125 125),Z4056,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2064⟩,⟨⟨(R u71 Z302 71),Z2841,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z3763,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,⟨Z1589,Z4147,Z1589,Z1589⟩,Z2251⟩,⟨⟨Z474,Z3087,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3908,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u112 Z2367 112)⟩,⟨⟨(R Z632 u69 69),Z3357,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1292 u28 28) u58 58),Z3981,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z1886,Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2742,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3614,Z849,Z849⟩,⟨Z1499,Z4087,Z1499,Z1499⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2869,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z995,Z3817,Z995,Z995⟩,⟨(R u128 Z1631 128),Z4163,(R u128 Z1631 128),(R u128 Z1631 128)⟩,(R u112 Z2267 112)⟩,⟨⟨(R Z526 u91 91),(R u128 Z3200 128),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1158,Z3928,Z1158,Z1158⟩,Z1780,(R u112 Z2412 112)⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1333 27),Z4001,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1923 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z163,(R Z2778 u53 53),Z163,Z163⟩,⟨Z878,Z3656,Z878,Z878⟩,⟨Z1520,Z4104,Z1520,Z1520⟩,Z2147⟩,⟨⟨(R u65 Z409 65),(R u128 Z2903 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1043,Z3840,Z1043,Z1043⟩,(R u65 Z1682 65),Z2307⟩,⟨⟨Z565,(R u128 (R u112 Z3296 112) 128),Z565,Z565⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,(R Z1822 u52 52),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u7 Z706 7),Z3472,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,Z4019,Z1418,Z1418⟩,(R u7 Z1967 7),Z2626⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2803,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z911,Z3718,Z911,Z911⟩,⟨(R u27 Z1545 27),(R Z4122 u63 63),(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z446,(R u121 Z3027 121),Z446,Z446⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1718,Z2337⟩,⟨⟨Z596,Z3320,Z596,Z596⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3965,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨(R Z761 u48 48),Z3515,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1453 u61 61),Z4037,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2004 71),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2695,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z811 1),Z3579,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1484,Z4060,Z1484,Z1484⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z310 71),Z2846,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3776,Z979,Z979⟩,⟨(R Z1611 u64 64),Z4151,(R Z1611 u64 64),(R Z1611 u64 64)⟩,(R u112 Z2255 112)⟩,⟨⟨(R u27 Z484 27),Z3098,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1129 7),Z3914,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2372⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1300,Z3987,Z1300,Z1300⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨Z88,(R Z2750 u125 125),Z88,Z88⟩,⟨Z856,Z3619,Z856,Z856⟩,⟨Z1506,Z4091,Z1506,Z1506⟩,Z2112⟩,⟨⟨(R u1 Z373 1),(R Z2883 u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨(R u1 Z1647 1),(R Z4167 u63 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2276⟩,⟨⟨Z532,(R u128 Z3244 128),Z532,Z532⟩,⟨Z1172,Z3932,Z1172,Z1172⟩,Z1789,(R u112 Z2416 112)⟩,⟨⟨(R u70 Z679 70),Z3422,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1343 27) u28 28),(R Z4005 u53 53),(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u70 Z1938 70),Z2594⟩⟩,⟨⟨⟨Z189,Z2783,Z189,Z189⟩,⟨Z886,Z3670,Z886,Z886⟩,⟨Z1526,Z4109,Z1526,Z1526⟩,Z2154⟩,⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨(R Z1053 u69 69),Z3859,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2315⟩,⟨⟨Z570,(R u128 (R u112 Z3300 112) 128),Z570,Z570⟩,⟨Z1207,Z3951,Z1207,Z1207⟩,Z1826,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1422 u91 91),Z4023,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1976 7),Z2630⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2812,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,Z3724,Z925,Z925⟩,⟨Z1563,(R Z4127 u53 53),Z1563,Z1563⟩,(R Z2196 u59 59)⟩,⟨⟨Z453,(R u121 Z3039 121),Z453,Z453⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R Z2351 u48 48)⟩,⟨⟨Z607,Z3325,Z607,Z607⟩,⟨(R u121 Z1249 121),(R Z3969 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨Z771,Z3524,Z771,Z771⟩,⟨Z1457,Z4042,Z1457,Z1457⟩,Z2023,Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2699,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z826 65),Z3595,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1488,Z4078,Z1488,Z1488⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2853,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3783,Z984,Z984⟩,⟨Z1618,Z4155,Z1618,Z1618⟩,Z2259⟩,⟨⟨Z496,(R (R (R Z3179 u58 58) u61 61) u64 64),Z496,Z496⟩,⟨(R u71 Z1144 71),Z3918,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2393⟩,⟨⟨(R u6 Z651 6),Z3384,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,Z3991,Z1307,Z1307⟩,(R Z1903 u69 69),Z2571⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2764,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,Z3633,Z866,Z866⟩,⟨Z1511,Z4096,Z1511,Z1511⟩,Z2126⟩,⟨⟨(R u1 Z386 1),Z2888,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3827,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1659 1),(R Z2297 u61 61)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3255,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1181,Z3936,Z1181,Z1181⟩,Z1797,Z2421⟩,⟨⟨(R u7 Z691 7),Z3443,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4009,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u70 Z1947 70),Z2613⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2787,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z3703,Z895,Z895⟩,⟨Z1531,Z4113,Z1531,Z1531⟩,Z2165⟩,⟨⟨Z428,(R u121 Z2936 121),Z428,Z428⟩,⟨(R u6 Z1060 6),Z3863,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,(R Z2325 u125 125)⟩,⟨⟨Z577,(R u128 (R u112 Z3306 112) 128),Z577,Z577⟩,⟨Z1214,Z3955,Z1214,Z1214⟩,Z1831,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u71 Z729 71),Z3501,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1426 u91 91),Z4028,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1991 71),Z2640⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2833,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z945 u91 91),Z3741,(R Z945 u91 91),(R Z945 u91 91)⟩,⟨Z1575,(R Z4131 u63 63),Z1575,Z1575⟩,Z2214⟩,⟨⟨Z460,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z460,Z460⟩,⟨(R u70 Z1100 70),Z3900,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1731,(R u112 Z2358 112)⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨(R u121 Z1261 121),Z3973,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1854,(R u121 Z2528 121)⟩,⟨⟨(R u112 Z778 112),Z3550,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1465,Z4046,Z1465,Z1465⟩,(R u112 Z2039 112),Z2683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3569,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1477 u125 125),Z4052,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u112 Z2051 112)⟩,⟨⟨(R u7 Z297 7),Z2838,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z952,Z3754,Z952,Z952⟩,⟨(R Z1585 u91 91),Z4137,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2221⟩,⟨⟨Z471,(R u128 Z3084 128),Z471,Z471⟩,⟨(R u7 Z1113 7),Z3905,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1743,Z2363⟩,⟨⟨Z625,Z3351,Z625,Z625⟩,⟨Z1277,(R Z3978 u63 63),Z1277,Z1277⟩,Z1881,Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2736,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z840,Z3608,Z840,Z840⟩,⟨Z1494,Z4084,Z1494,Z1494⟩,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z990,Z3792,Z990,Z990⟩,⟨(R u128 Z1626 128),(R Z4160 u53 53),(R u128 Z1626 128),(R u128 Z1626 128)⟩,Z2264⟩,⟨⟨(R Z521 u91 91),(R (R Z3184 u58 58) u64 64),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1153 71),Z3925,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,(R u112 Z2409 112)⟩,⟨⟨(R u70 Z667 70),Z3403,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1319 u122 122),Z3996,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2583⟩⟩,⟨⟨⟨Z141,Z2770,Z141,Z141⟩,⟨Z873,Z3652,Z873,Z873⟩,⟨Z1517,(R Z4101 u63 63),Z1517,Z1517⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z403 65),(R u128 Z2899 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z3835,Z1037,Z1037⟩,(R u65 Z1676 65),Z2303⟩,⟨⟨Z557,(R u128 (R u112 Z3293 112) 128),Z557,Z557⟩,⟨Z1191,Z3941,Z1191,Z1191⟩,Z1806,Z2434⟩,⟨⟨(R u7 Z701 7),Z3469,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1415,(R Z4014 u63 63),Z1415,Z1415⟩,Z1958,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2797,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z903 27),Z3713,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1537,Z4119,Z1537,Z1537⟩,Z2170⟩,⟨⟨Z440,(R u121 Z2944 121),Z440,Z440⟩,⟨(R u6 Z1073 6),Z3874,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2334⟩,⟨⟨Z586,Z3317,Z586,Z586⟩,⟨(R u57 Z1225 57),Z3960,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1838,(R u57 Z2490 57)⟩,⟨⟨Z742,Z3510,Z742,Z742⟩,⟨(R Z1450 u61 61),Z4034,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2000 71),Z2645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3575,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4057,Z1481,Z1481⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z303 71),Z2843,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z3769,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,⟨Z1595,(R Z4148 u53 53),Z1595,Z1595⟩,Z2252⟩,⟨⟨(R u27 Z477 27),(R u128 Z3095 128),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,(R u112 Z2368 112)⟩,⟨⟨Z633,Z3372,Z633,Z633⟩,⟨(R (R Z1293 u28 28) u58 58),Z3982,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1889,Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2745,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z850,Z3615,Z850,Z850⟩,⟨Z1500,Z4088,Z1500,Z1500⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2875,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z998,Z3818,Z998,Z998⟩,⟨Z1634,(R Z4164 u63 63),Z1634,Z1634⟩,(R u112 Z2268 112)⟩,⟨⟨Z527,(R (R Z3209 u122 122) u125 125),Z527,Z527⟩,⟨Z1163,(R Z3929 u53 53),Z1163,Z1163⟩,Z1783,(R u112 Z2413 112)⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1334 27),Z4002,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z164,Z2780,Z164,Z164⟩,⟨Z880,Z3658,Z880,Z880⟩,⟨Z1522,Z4106,Z1522,Z1522⟩,Z2148⟩,⟨⟨(R u65 Z411 65),Z2904,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z3841,Z1045,Z1045⟩,(R u65 Z1684 65),Z2309⟩,⟨⟨Z567,(R u128 Z3297 128),Z567,Z567⟩,⟨Z1200,Z3946,Z1200,Z1200⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2468 112)⟩,⟨⟨Z709,Z3486,Z709,Z709⟩,⟨Z1419,Z4020,Z1419,Z1419⟩,(R u7 Z1968 7),Z2627⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2804,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u27 Z913 27),Z3719,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨(R u27 Z1546 27),Z4123,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z448,(R u121 Z3028 121),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3878,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2339⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3966,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨(R Z763 u48 48),Z3517,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R Z1454 u61 61),Z4038,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2005,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z814,Z3589,Z814,Z814⟩,⟨Z1485,Z4061,Z1485,Z1485⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z311 71),Z2847,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3778,Z981,Z981⟩,⟨(R (R Z1612 u28 28) u64 64),(R Z4152 u63 63),(R (R Z1612 u28 28) u64 64),(R (R Z1612 u28 28) u64 64)⟩,(R u112 Z2256 112)⟩,⟨⟨(R u27 Z486 27),(R Z3102 u122 122),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1130 7),Z3915,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,Z2374⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1301,Z3988,Z1301,Z1301⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2751 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z858,Z3620,Z858,Z858⟩,⟨Z1508,Z4092,Z1508,Z1508⟩,Z2117⟩,⟨⟨(R u1 Z376 1),(R (R Z2884 u52 52) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,(R u1 Z1649 1),Z2278⟩,⟨⟨Z538,(R u128 Z3245 128),Z538,Z538⟩,⟨Z1174,Z3933,Z1174,Z1174⟩,Z1794,(R u112 Z2418 112)⟩,⟨⟨Z682,Z3437,Z682,Z682⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z4006 u53 53),(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u70 Z1940 70),Z2606⟩⟩,⟨⟨⟨Z190,Z2784,Z190,Z190⟩,⟨Z889,Z3689,Z889,Z889⟩,⟨Z1528,Z4110,Z1528,Z1528⟩,Z2158⟩,⟨⟨Z424,(R u57 Z2927 57),Z424,Z424⟩,⟨(R Z1054 u69 69),Z3860,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1695,Z2317⟩,⟨⟨Z574,(R u128 (R u112 Z3302 112) 128),Z574,Z574⟩,⟨Z1210,Z3952,Z1210,Z1210⟩,Z1827,(R u112 Z2474 112)⟩,⟨⟨(R u71 Z723 71),Z3495,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1423 u91 91),Z4025,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1977 7),Z2637⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2813,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z928,Z3733,Z928,Z928⟩,⟨Z1564,Z4128,Z1564,Z1564⟩,Z2201⟩,⟨⟨Z454,(R Z3050 u91 91),Z454,Z454⟩,⟨(R u70 Z1095 70),Z3897,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R Z2353 u48 48)⟩,⟨⟨Z609,Z3327,Z609,Z609⟩,⟨(R u121 Z1251 121),(R Z3970 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R u112 Z772 112),Z3545,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1459,(R Z4043 u53 53),Z1459,Z1459⟩,(R Z2033 u48 48),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z828 65),Z3596,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1490,Z4079,Z1490,Z1490⟩,(R u57 Z2083 57)⟩,⟨⟨Z315,Z2854,Z315,Z315⟩,⟨Z985,Z3784,Z985,Z985⟩,⟨(R u128 Z1620 128),Z4156,(R u128 Z1620 128),(R u128 Z1620 128)⟩,(R u112 Z2260 112)⟩,⟨⟨Z501,(R (R (R Z3180 u58 58) u61 61) u64 64),Z501,Z501⟩,⟨(R u71 Z1146 71),Z3919,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,Z2395⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1309,Z3992,Z1309,Z1309⟩,Z1905,Z2573⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2765,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z3635,Z868,Z868⟩,⟨Z1512,(R Z4097 u53 53),Z1512,Z1512⟩,Z2135⟩,⟨⟨Z391,(R u128 Z2890 128),Z391,Z391⟩,⟨(R (R Z1028 u5 5) u53 53),Z3828,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1661,Z2298⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3256,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1184,(R Z3937 u63 63),Z1184,Z1184⟩,Z1798,Z2422⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4010,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1949 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2788,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3707,Z896,Z896⟩,⟨Z1533,Z4114,Z1533,Z1533⟩,(R Z2166 u122 122)⟩,⟨⟨Z431,(R u121 Z2937 121),Z431,Z431⟩,⟨(R u6 Z1063 6),Z3864,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,(R Z2326 u125 125)⟩,⟨⟨Z578,(R u128 (R u112 Z3307 112) 128),Z578,Z578⟩,⟨Z1215,Z3956,Z1215,Z1215⟩,Z1832,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u71 Z730 71),Z3505,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4029,Z1428,Z1428⟩,(R u71 Z1993 71),Z2641⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2834,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z948 u91 91),Z3746,(R Z948 u91 91),(R Z948 u91 91)⟩,⟨Z1576,Z4133,Z1576,Z1576⟩,Z2217⟩,⟨⟨Z463,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z463,Z463⟩,⟨(R u70 Z1102 70),Z3901,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1733,(R u112 Z2359 112)⟩,⟨⟨Z616,Z3335,Z616,Z616⟩,⟨(R Z1263 u91 91),Z3974,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2529 121)⟩,⟨⟨(R u112 Z781 112),Z3563,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1466,(R Z4047 u63 63),Z1466,Z1466⟩,(R u112 Z2042 112),Z2684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3570,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1478 u125 125),Z4053,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u112 Z2054 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z957,Z3756,Z957,Z957⟩,⟨(R Z1586 u91 91),Z4138,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2222⟩,⟨⟨Z472,(R u128 Z3085 128),Z472,Z472⟩,⟨(R u7 Z1116 7),Z3906,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,Z2365⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1286,Z3979,Z1286,Z1286⟩,Z1883,Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2738,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3610,Z845,Z845⟩,⟨Z1496,(R Z4085 u53 53),Z1496,Z1496⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2862,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z991,Z3810,Z991,Z991⟩,⟨(R u128 Z1628 128),(R (R Z4161 u53 53) u63 63),(R u128 Z1628 128),(R u128 Z1628 128)⟩,Z2265⟩,⟨⟨(R Z524 u91 91),(R u128 Z3198 128),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1155 71),Z3926,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,(R u112 Z2410 112)⟩,⟨⟨(R u70 Z668 70),Z3408,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1320 u122 122),Z3997,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2586⟩⟩,⟨⟨⟨Z161,Z2771,Z161,Z161⟩,⟨Z875,Z3653,Z875,Z875⟩,⟨Z1518,Z4102,Z1518,Z1518⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z405 65),(R u128 Z2900 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z3837,Z1039,Z1039⟩,(R u65 Z1679 65),Z2304⟩,⟨⟨Z559,(R u128 Z3294 128),Z559,Z559⟩,⟨Z1193,Z3942,Z1193,Z1193⟩,Z1812,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u7 Z703 7),Z3470,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4016,Z1416,Z1416⟩,(R u7 Z1962 7),Z2623⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2800,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z905,Z3715,Z905,Z905⟩,⟨(R u27 Z1539 27),Z4120,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2185⟩,⟨⟨Z442,(R (R (R u121 Z2945 121) u122 122) u125 125),Z442,Z442⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2335⟩,⟨⟨Z590,Z3318,Z590,Z590⟩,⟨(R u57 Z1226 57),Z3961,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z745,Z3512,Z745,Z745⟩,⟨(R Z1451 u61 61),Z4035,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2002 71),Z2646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2693,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3577,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1482,(R Z4058 u53 53),Z1482,Z1482⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z3773,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1609 u28 28) u64 64),Z4149,(R (R Z1609 u28 28) u64 64),(R (R Z1609 u28 28) u64 64)⟩,Z2253⟩,⟨⟨(R u27 Z480 27),(R u128 Z3096 128),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1124 7),Z3912,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,(R u112 Z2369 112)⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1295 u28 28) u58 58),Z3983,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2747 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z852,Z3616,Z852,Z852⟩,⟨Z1502,(R Z4089 u63 63),Z1502,Z1502⟩,(R u121 Z2107 121)⟩,⟨⟨Z368,(R (R Z2880 u52 52) u64 64),Z368,Z368⟩,⟨Z999,Z3820,Z999,Z999⟩,⟨Z1640,Z4165,Z1640,Z1640⟩,Z2269⟩,⟨⟨Z528,(R u128 Z3242 128),Z528,Z528⟩,⟨Z1168,(R Z3930 u53 53),Z1168,Z1168⟩,Z1784,(R u112 Z2414 112)⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1336 27),Z4003,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1925 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z187,Z2781,Z187,Z187⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨Z1523,Z4107,Z1523,Z1523⟩,Z2150⟩,⟨⟨(R u65 Z412 65),(R u128 Z2905 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1048,Z3854,Z1048,Z1048⟩,(R u65 Z1685 65),Z2311⟩,⟨⟨Z568,(R u128 (R u112 Z3298 112) 128),Z568,Z568⟩,⟨Z1202,Z3947,Z1202,Z1202⟩,(R (R Z1824 u44 44) u52 52),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u71 Z714 71),Z3488,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1420,Z4021,Z1420,Z1420⟩,(R u7 Z1971 7),Z2628⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2805,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u27 Z916 27),Z3721,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨(R Z1558 u63 63),Z4125,(R Z1558 u63 63),(R Z1558 u63 63)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z450,(R u121 Z3036 121),Z450,Z450⟩,⟨(R u70 Z1089 70),Z3879,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2346⟩,⟨⟨(R Z601 u5 5),Z3323,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z3967,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,(R Z2511 u53 53)⟩,⟨⟨Z768,Z3521,Z768,Z768⟩,⟨Z1455,Z4039,Z1455,Z1455⟩,Z2011,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z821 65),Z3591,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1486,(R Z4062 u63 63),Z1486,Z1486⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z312 71),Z2849,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3780,Z982,Z982⟩,⟨(R (R Z1613 u28 28) u64 64),(R Z4153 u53 53),(R (R Z1613 u28 28) u64 64),(R (R Z1613 u28 28) u64 64)⟩,Z2257⟩,⟨⟨(R u27 Z490 27),Z3158,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1139 71),Z3916,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1757,Z2380⟩,⟨⟨(R u6 Z648 6),Z3380,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1303,Z3989,Z1303,Z1303⟩,(R Z1901 u69 69),Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2752 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z860,Z3627,Z860,Z860⟩,⟨Z1509,Z4093,Z1509,Z1509⟩,Z2122⟩,⟨⟨(R u1 Z379 1),(R (R Z2885 u52 52) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,(R u1 Z1650 1),Z2280⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R u128 Z3246 128),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1176,Z3934,Z1176,Z1176⟩,Z1795,Z2419⟩,⟨⟨Z686,Z3439,Z686,Z686⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4007,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u70 Z1941 70),Z2607⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2785,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,Z3690,Z892,Z892⟩,⟨Z1529,Z4111,Z1529,Z1529⟩,Z2161⟩,⟨⟨Z425,(R u57 Z2928 57),Z425,Z425⟩,⟨(R Z1056 u69 69),Z3861,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1696,Z2320⟩,⟨⟨Z575,(R u128 Z3303 128),Z575,Z575⟩,⟨Z1212,Z3953,Z1212,Z1212⟩,Z1828,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u71 Z726 71),Z3498,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1424 u91 91),Z4026,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1978 7),Z2638⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2830 u53 53) u63 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z931,Z3735,Z931,Z931⟩,⟨Z1569,Z4129,Z1569,Z1569⟩,Z2204⟩,⟨⟨Z457,Z3052,Z457,Z457⟩,⟨(R u70 Z1097 70),Z3898,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R u112 Z2356 112)⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨(R u121 Z1252 121),Z3971,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u112 Z775 112),Z3546,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1460,Z4044,Z1460,Z1460⟩,(R Z2035 u48 48),Z2681⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2730,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),Z3598,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1491,Z4080,Z1491,Z1491⟩,Z2086⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2855,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z986,Z3786,Z986,Z986⟩,⟨Z1621,(R Z4157 u63 63),Z1621,Z1621⟩,(R u112 Z2261 112)⟩,⟨⟨Z504,(R (R (R Z3181 u58 58) u61 61) u64 64),Z504,Z504⟩,⟨(R u71 Z1148 71),Z3920,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,(R Z2404 u48 48)⟩,⟨⟨Z656,Z3386,Z656,Z656⟩,⟨Z1312,Z3993,Z1312,Z1312⟩,(R u6 Z1909 6),Z2577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2766,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z870,Z3641,Z870,Z870⟩,⟨Z1513,Z4098,Z1513,Z1513⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u65 Z396 65),Z2892,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3829,Z1032,Z1032⟩,(R u65 Z1670 65),(R Z2299 u61 61)⟩,⟨⟨Z554,Z3257,Z554,Z554⟩,⟨Z1186,(R Z3938 u63 63),Z1186,Z1186⟩,Z1799,Z2424⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1412,Z4011,Z1412,Z1412⟩,(R u70 Z1950 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2791,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z897,Z3708,Z897,Z897⟩,⟨Z1534,Z4116,Z1534,Z1534⟩,(R Z2167 u122 122)⟩,⟨⟨Z433,(R u121 Z2938 121),Z433,Z433⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,(R Z2327 u125 125)⟩,⟨⟨Z579,(R u128 (R u112 Z3309 112) 128),Z579,Z579⟩,⟨Z1216,Z3957,Z1216,Z1216⟩,Z1833,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u71 Z732 71),Z3506,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1431,Z4030,Z1431,Z1431⟩,(R u71 Z1994 71),Z2642⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2835,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z949 u91 91),Z3749,(R Z949 u91 91),(R Z949 u91 91)⟩,⟨(R Z1581 u91 91),Z4134,(R Z1581 u91 91),(R Z1581 u91 91)⟩,Z2218⟩,⟨⟨Z466,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z466,Z466⟩,⟨(R u70 Z1103 70),Z3902,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,Z2360⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨Z1269,Z3975,Z1269,Z1269⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2531 121)⟩,⟨⟨(R u112 Z784 112),Z3564,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1468,Z4049,Z1468,Z1468⟩,Z2043,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3572,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1479 u125 125),Z4054,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2060⟩,⟨⟨(R u71 Z301 71),Z2840,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z3757,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,⟨Z1587,(R Z4139 u63 63),Z1587,Z1587⟩,(R u112 Z2250 112)⟩,⟨⟨Z473,Z3086,Z473,Z473⟩,⟨(R u7 Z1118 7),Z3907,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1745,(R u112 Z2366 112)⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1291 u28 28) u58 58),Z3980,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1884,Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2739,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3613,Z847,Z847⟩,⟨Z1497,Z4086,Z1497,Z1497⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2863,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z992,Z3816,Z992,Z992⟩,⟨(R u128 Z1629 128),Z4162,(R u128 Z1629 128),(R u128 Z1629 128)⟩,(R u112 Z2266 112)⟩,⟨⟨(R Z525 u91 91),(R u128 Z3199 128),(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1156 71),Z3927,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,(R u112 Z2411 112)⟩,⟨⟨(R u70 Z670 70),Z3410,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z3998,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z162,(R Z2776 u53 53),Z162,Z162⟩,⟨Z876,Z3654,Z876,Z876⟩,⟨Z1519,Z4103,Z1519,Z1519⟩,Z2145⟩,⟨⟨(R u65 Z408 65),(R u128 Z2902 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,Z3839,Z1041,Z1041⟩,(R u65 Z1681 65),Z2306⟩,⟨⟨Z564,(R u128 Z3295 128),Z564,Z564⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2465 112)⟩,⟨⟨(R u7 Z704 7),Z3471,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,Z4018,Z1417,Z1417⟩,(R u7 Z1965 7),Z2625⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2801,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z907 27),Z3716,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨(R u27 Z1540 27),Z4121,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2188⟩,⟨⟨Z443,(R u121 Z3026 121),Z443,Z443⟩,⟨(R u6 Z1076 6),Z3876,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,Z2336⟩,⟨⟨Z593,Z3319,Z593,Z593⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3962,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1840,(R u57 Z2497 57)⟩,⟨⟨Z751,Z3514,Z751,Z751⟩,⟨(R Z1452 u61 61),Z4036,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2003 71),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3578,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1483,Z4059,Z1483,Z1483⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3775,Z978,Z978⟩,⟨(R (R Z1610 u28 28) u64 64),Z4150,(R (R Z1610 u28 28) u64 64),(R (R Z1610 u28 28) u64 64)⟩,(R u112 Z2254 112)⟩,⟨⟨Z481,(R u128 Z3097 128),Z481,Z481⟩,⟨(R u7 Z1127 7),Z3913,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R u112 Z2371 112)⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1298,Z3984,Z1298,Z1298⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2748 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z854,Z3617,Z854,Z854⟩,⟨Z1505,Z4090,Z1505,Z1505⟩,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z370 1),(R (R Z2881 u52 52) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3821,Z1000,Z1000⟩,⟨(R u1 Z1644 1),(R Z4166 u63 63),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2273⟩,⟨⟨Z529,(R u128 Z3243 128),Z529,Z529⟩,⟨Z1170,Z3931,Z1170,Z1170⟩,Z1786,(R u112 Z2415 112)⟩,⟨⟨(R u70 Z677 70),Z3417,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1339 27),Z4004,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z188,Z2782,Z188,Z188⟩,⟨Z884,Z3665,Z884,Z884⟩,⟨Z1525,(R Z4108 u53 53),Z1525,Z1525⟩,Z2152⟩,⟨⟨Z417,Z2908,Z417,Z417⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1687,Z2313⟩,⟨⟨Z569,(R u128 Z3299 128),Z569,Z569⟩,⟨Z1204,Z3948,Z1204,Z1204⟩,(R (R Z1825 u44 44) u52 52),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u71 Z717 71),Z3489,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4022,Z1421,Z1421⟩,(R u7 Z1973 7),Z2629⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2806,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z921,Z3722,Z921,Z921⟩,⟨Z1562,Z4126,Z1562,Z1562⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z451,(R u121 Z3037 121),Z451,Z451⟩,⟨(R u70 Z1091 70),Z3881,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,Z2348⟩,⟨⟨(R Z602 u5 5),Z3324,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z3968,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨(R u112 Z769 112),Z3522,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1456,Z4041,Z1456,Z1456⟩,Z2017,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2698,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z824 65),Z3593,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1487,Z4077,Z1487,Z1487⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z313 71),Z2850,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z3782,Z983,Z983⟩,⟨(R u128 Z1617 128),Z4154,(R u128 Z1617 128),(R u128 Z1617 128)⟩,Z2258⟩,⟨⟨(R u27 Z493 27),Z3178,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1142 71),Z3917,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2382⟩,⟨⟨(R u6 Z650 6),Z3382,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1306,Z3990,Z1306,Z1306⟩,(R Z1902 u69 69),Z2570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z863,Z3629,Z863,Z863⟩,⟨Z1510,Z4095,Z1510,Z1510⟩,Z2124⟩,⟨⟨(R u1 Z385 1),(R u128 Z2887 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,(R u1 Z1656 1),Z2283⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R u128 Z3247 128),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1178,Z3935,Z1178,Z1178⟩,Z1796,Z2420⟩,⟨⟨(R u7 Z688 7),Z3441,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4008,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u70 Z1944 70),Z2610⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2786,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z3696,Z894,Z894⟩,⟨Z1530,(R Z4112 u63 63),Z1530,Z1530⟩,(R Z2164 u122 122)⟩,⟨⟨Z427,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z427,Z427⟩,⟨Z1057,Z3862,Z1057,Z1057⟩,Z1698,(R Z2323 u125 125)⟩,⟨⟨Z576,(R u128 (R u112 Z3304 112) 128),Z576,Z576⟩,⟨Z1213,Z3954,Z1213,Z1213⟩,Z1829,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u71 Z727 71),Z3500,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1425 u91 91),(R Z4027 u53 53),(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1988 71),Z2639⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2832 u53 53) u63 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z937,Z3737,Z937,Z937⟩,⟨Z1570,Z4130,Z1570,Z1570⟩,Z2205⟩,⟨⟨Z459,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z459,Z459⟩,⟨(R u70 Z1099 70),Z3899,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1730,(R u112 Z2357 112)⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨(R u121 Z1260 121),Z3972,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨Z777,Z3547,Z777,Z777⟩,⟨Z1462,Z4045,Z1462,Z1462⟩,Z2038,Z2682⟩⟩⟩,⟨⟨⟨⟨Z35,Z2732,Z35,Z35⟩,⟨(R u65 Z832 65),Z3602,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1492,Z4081,Z1492,Z1492⟩,(R u121 Z2093 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2856,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z987,Z3787,Z987,Z987⟩,⟨(R u128 Z1622 128),(R Z4158 u53 53),(R u128 Z1622 128),(R u128 Z1622 128)⟩,(R u112 Z2262 112)⟩,⟨⟨Z507,(R (R Z3182 u61 61) u64 64),Z507,Z507⟩,⟨(R u71 Z1150 71),Z3921,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1317 u122 122),Z3994,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1912 6),Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2767,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z3644,Z871,Z871⟩,⟨Z1514,Z4099,Z1514,Z1514⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u65 Z399 65),(R u128 Z2896 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3830,Z1034,Z1034⟩,(R u65 Z1673 65),(R Z2301 u61 61)⟩,⟨⟨Z555,(R Z3263 u125 125),Z555,Z555⟩,⟨Z1187,Z3939,Z1187,Z1187⟩,Z1800,Z2425⟩,⟨⟨(R u7 Z697 7),Z3458,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1413,Z4012,Z1413,Z1413⟩,(R u70 Z1951 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2792,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z898,Z3710,Z898,Z898⟩,⟨(R u27 Z1535 27),Z4117,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R Z2168 u122 122)⟩,⟨⟨Z434,(R u121 Z2942 121),Z434,Z434⟩,⟨(R u6 Z1069 6),Z3868,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R Z2328 u125 125)⟩,⟨⟨Z580,(R u128 (R u112 Z3310 112) 128),Z580,Z580⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3958,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1836,(R u112 Z2483 112)⟩,⟨⟨Z735,Z3508,Z735,Z735⟩,⟨Z1434,(R Z4031 u63 63),Z1434,Z1434⟩,(R u71 Z1997 71),Z2643⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2836,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z950 u91 91),Z3750,(R Z950 u91 91),(R Z950 u91 91)⟩,⟨(R Z1582 u91 91),(R Z4135 u53 53),(R Z1582 u91 91),(R Z1582 u91 91)⟩,Z2219⟩,⟨⟨Z468,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z468,Z468⟩,⟨Z1105,Z3903,Z1105,Z1105⟩,Z1741,Z2361⟩,⟨⟨Z619,Z3339,Z619,Z619⟩,⟨Z1274,Z3976,Z1274,Z1274⟩,Z1879,(R u121 Z2532 121)⟩,⟨⟨Z786,Z3566,Z786,Z786⟩,⟨Z1471,Z4050,Z1471,Z1471⟩,(R u112 Z2045 112),Z2686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
