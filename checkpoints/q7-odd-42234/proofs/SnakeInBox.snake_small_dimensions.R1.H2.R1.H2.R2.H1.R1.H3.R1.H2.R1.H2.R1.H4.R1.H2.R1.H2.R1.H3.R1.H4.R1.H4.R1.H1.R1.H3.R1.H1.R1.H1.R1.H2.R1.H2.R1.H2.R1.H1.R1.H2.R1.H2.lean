import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1204357) (lf 66524279136309) (lf 128108608643271) (lf 14228267092)) (node (lf 6641530511650192507012) (lf 140200551866543) (lf 17114718443) (lf 16643981384)) (node (lf 1008894837821505680) (lf 7449731143) (lf 1153060608667254972) (lf 1008894837821505680)) (node (lf 12685025453) (lf 139103322218701) (lf 3375461) (lf 12685025453))) (node (node (lf 1237127) (lf 136901614280873) (lf 66527500738601) (lf 139648178307096)) (node (lf 6789122479188201341064) (lf 13624729795) (lf 16040960233) (lf 139652607492186)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 70927023808609) (lf 99517413531813)) (node (lf 16040583343) (lf 140202833862863) (lf 3416479) (lf 16040583343))) (node (node (lf 1302673) (lf 105015911276699) (lf 130307900137643) (lf 123157382692916)) (node (lf 837756402579759250) (lf 1026937276964839556) (lf 1153052362329948336) (lf 138555109113976)) (node (lf 127005338427555) (lf 6510256153) (lf 17249018081) (lf 127005338427555)) (node (lf 12550824099) (lf 1153045214564942032) (lf 14630821978) (lf 12550824099))) (node (node (lf 10134659219) (lf 139100906021037) (lf 15906726061) (lf 12482838586)) (node (lf 14966595743) (lf 129207314768067) (lf 1040491) (lf 14966595743)) (node (lf 102815948431523) (lf 120960977551514) (lf 3391797) (lf 102815948431523)) (node (lf 1396149973103861798) (lf 1603340847951945764) (lf 14228185172) (lf 1396149973103861798)))) (node (node (node (lf 1335431) (lf 66524279136297) (lf 1071984270166999238) (lf 15436226662)) (node (lf 100615582834835) (lf 860289795624386718) (lf 16040911055) (lf 123159530176596)) (node (lf 15235063971) (lf 13893198023) (lf 141304358887615) (lf 15235063971)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 3359079) (lf 15906349229))) (node (node (lf 756683911430455428) (lf 1116994424628740264) (lf 128108608659625) (lf 11274879016)) (node (lf 828750302635278472) (lf 1613893) (lf 17248919785) (lf 138553498501216)) (node (lf 6641602578041397330052) (lf 14295793812) (lf 8658067577) (lf 6641602578041397330052)) (node (lf 11215841098488869093392) (lf 14967070879) (lf 3441023) (lf 11215841098488869093392))) (node (node (lf 1433735) (lf 855787295844221082) (lf 129207851638955) (lf 138550545711156)) (node (lf 12684861595) (lf 15503777987) (lf 1851570) (lf 12684861595)) (node (lf 8486285992611741450374) (lf 8120967241) (lf 3482023) (lf 8486285992611741450374)) (node (lf 1387141674337476628) (lf 15504023779) (lf 15704342533) (lf 1387141674337476628))) (node (node (lf 12013756563) (lf 851282596235411612) (lf 139104127639725) (lf 125356808634426)) (node (lf 12819095703) (lf 14027432139) (lf 876603) (lf 12819095703)) (node (lf 129204361715875) (lf 123709890978005) (lf 3359031) (lf 129204361715875)) (node (lf 105015777091763) (lf 130307497681093) (lf 15436144742) (lf 105015777091763)))) (node (node (node (lf 1597603) (lf 66524279119913) (lf 1071983720075411622) (lf 16912621692)) (node (lf 12282159251) (lf 1144019320927797406) (lf 140203773485287) (lf 138552693194836)) (node (lf 15235113123) (lf 16040714439) (lf 140754603065534) (lf 15235113123)) (node (lf 11879702699) (lf 1826911) (lf 3285391) (lf 11879702699))) (node (node (lf 1679505) (lf 11584834534455803985946) (lf 16712016101) (lf 136350717116456)) (node (lf 120407194837147) (lf 117111747289283) (lf 15906513073) (lf 139653278580836)) (node (lf 1368103) (lf 1818822) (lf 17249067261) (lf 1368103)) (node (lf 797232803100295312) (lf 17114587295) (lf 1187973) (lf 797232803100295312))) (node (node (lf 1695919) (lf 1548349) (lf 1062978719843958954) (lf 116560447045686)) (node (lf 14832378013) (lf 40136939708425) (lf 140754200363192) (lf 14832378013)) (node (lf 89464347826474012186542088) (lf 1794139) (lf 3211535) (lf 89464347826474012186542088)) (node (lf 103916265447573) (lf 15772475619) (lf 17046741118) (lf 103916265447573))) (node (node (lf 99516071190675) (lf 1135011022027194524) (lf 16980484301) (lf 138550948364346)) (node (lf 2214846489) (lf 14027432133) (lf 14020102025498287898684) (lf 2214846489)) (node (lf 1053937981860438178) (lf 121510733455565) (lf 3522871) (lf 1053937981860438178)) (node (lf 105015642841239) (lf 1062977070778040484) (lf 16912539772) (lf 105015642841239)))) (node (node (node (lf 1220741) (lf 136901614297269) (lf 66527500755017) (lf 119856968712216)) (node (lf 2214797333) (lf 11806492702015303909408) (lf 140203773485231) (lf 126458467762266)) (node (lf 95119098552483) (lf 15101206735) (lf 2105473) (lf 95119098552483)) (node (lf 12819226795) (lf 123710025195679) (lf 3424633) (lf 12819226795))) (node (node (lf 1679517) (lf 103916399648939) (lf 1117020816129425576) (lf 102266661453876)) (node (lf 102815008776339) (lf 954875284410613892) (lf 17248690353) (lf 139653412798566)) (node (lf 127004935774371) (lf 14899789974) (lf 17249067233) (lf 127004935774371)) (node (lf 12148170899) (lf 141302345490641) (lf 12214902838) (lf 12148170899))) (node (node (lf 1319057) (lf 8389107765) (lf 68726792429645) (lf 128655075131446)) (node (lf 1302559) (lf 129207314784459) (lf 1040509) (lf 1302559)) (node (lf 8560081976655523119240) (lf 122060556427466) (lf 3457321) (lf 8560081976655523119240)) (node (lf 828761849185206420) (lf 15772442787) (lf 12080701492) (lf 828761849185206420))) (node (node (lf 117110136283283) (lf 8523341879) (lf 9298226494919463764140) (lf 15033172040)) (node (lf 6509830169) (lf 15906480325) (lf 140754468831452) (lf 6509830169)) (node (lf 11611234469) (lf 139103053766813) (lf 3440961) (lf 11611234469)) (node (lf 855784546461073558) (lf 1612349146718330950) (lf 12080783412) (lf 855784546461073558))))) (node (node (node (node (lf 1335429) (lf 3825655849) (lf 128108608643239) (lf 14630920282)) (node (lf 7822122132367603810436) (lf 140200551866527) (lf 16040943823) (lf 16912449608)) (node (lf 11208532131) (lf 14027448519) (lf 2089087) (lf 11208532131)) (node (lf 15906250925) (lf 139103322218653) (lf 3391845) (lf 15906250925))) (node (node (lf 1368199) (lf 136901614280857) (lf 57731139051561) (lf 98967321215016)) (node (lf 720660063086346376) (lf 15235342531) (lf 17248936173) (lf 126458870415456)) (node (lf 125905692598437) (lf 121510330671253) (lf 8658083961) (lf 125905692598437)) (node (lf 8781505959783715651750) (lf 140202833862815) (lf 3441021) (lf 8781505959783715651750))) (node (node (lf 1433745) (lf 105015911211163) (lf 131407411962059) (lf 126455917625396)) (node (lf 981871590655615122) (lf 1630279) (lf 1153052362061512880) (lf 139654620758136)) (node (lf 127005875298467) (lf 8120868937) (lf 1157564759124410592) (lf 127005875298467)) (node (lf 12550824083) (lf 1013431976714698912) (lf 15033475168) (lf 12550824083))) (node (node (lf 10403094675) (lf 139100906021021) (lf 139104127639781) (lf 116560715481146)) (node (lf 10671579287) (lf 981897982156300482) (lf 1040475) (lf 10671579287)) (node (lf 129204227498147) (lf 122060489179290) (lf 3424565) (lf 129204227498147)) (node (lf 1396149973103861782) (lf 1603338648727093284) (lf 14630838362) (lf 1396149973103861782)))) (node (node (node (lf 1597575) (lf 3825639465) (lf 1071984270166999206) (lf 15704342545)) (node (lf 10268893331) (lf 1144019321196298414) (lf 16040911023) (lf 125358553464916)) (node (lf 11476983971) (lf 14966972619) (lf 141304358756543) (lf 11476983971)) (node (lf 8707709976289488486564) (lf 9298167940976811278492) (lf 3408231) (lf 8707709976289488486564))) (node (node (lf 9887797121271134814212) (lf 1116994424628740248) (lf 16712016103) (lf 116559507521576)) (node (lf 828750302635262088) (lf 55530505183301) (lf 15906709713) (lf 139653010145376)) (node (lf 8412490009117514285188) (lf 120960574849172) (lf 8658067553) (lf 8412490009117514285188)) (node (lf 11879702701) (lf 140202699612367) (lf 1089543) (lf 11879702701))) (node (node (lf 1695879) (lf 855787295844155546) (lf 1071986469458690250) (lf 139650057355316)) (node (lf 14832345243) (lf 15503843527) (lf 2039929) (lf 14832345243)) (node (lf 1384489) (lf 6510157849) (lf 3547567) (lf 1384489)) (node (lf 1387139475112755220) (lf 15772459235) (lf 15704563818) (lf 1387139475112755220))) (node (node (lf 801725406134829203) (lf 1135011022429913260) (lf 16980484325) (lf 126456320278586)) (node (lf 14966579351) (lf 13758980293) (lf 745531) (lf 14966579351)) (node (lf 129205167055019) (lf 123709890977997) (lf 3408183) (lf 129205167055019)) (node (lf 101717107957927) (lf 130307766132933) (lf 15704342535) (lf 101717107957927)))) (node (node (node (lf 873787397950718084) (lf 8120639529) (lf 1908841) (lf 17046839422)) (node (lf 6715326495144419672198) (lf 9371806279240076607646) (lf 131407411994831) (lf 139652204838996)) (node (lf 8338730055520019054755) (lf 16040845519) (lf 140754602934462) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 15101321435) (lf 3482023) (lf 11879702695))) (node (node (lf 1286277) (lf 105016045559987) (lf 15638241449) (lf 138549740404776)) (node (lf 102814874558611) (lf 125907840311491) (lf 17248886993) (lf 128658296356966)) (node (lf 56628540153895) (lf 14899789974) (lf 141304359002337) (lf 56628540153895)) (node (lf 12282405043) (lf 9371954918371161129118) (lf 10201636888) (lf 12282405043))) (node (node (lf 927837191354318982) (lf 4094124085) (lf 1071985919098699946) (lf 119858981978166)) (node (lf 12684861589) (lf 120410416455883) (lf 17181909176) (lf 12684861589)) (node (lf 101716168335497) (lf 122610379350219) (lf 3277083) (lf 101716168335497)) (node (lf 103915996881045) (lf 15504007363) (lf 1187975) (lf 103915996881045))) (node (node (lf 117108257235091) (lf 1564735) (lf 16980484269) (lf 139650460008506)) (node (lf 6509830175) (lf 14832771277) (lf 141304224653533) (lf 6509830175)) (node (lf 1053944578930204834) (lf 139103053766869) (lf 3391803) (lf 1053944578930204834)) (node (lf 855785096552530086) (lf 1044961022799544484) (lf 17046757502) (lf 855785096552530086)))) (node (node (node (lf 1351813) (lf 136901614297257) (lf 66527500754985) (lf 123155503644696)) (node (lf 101715094462613) (lf 13356277955) (lf 140203773452495) (lf 128657491050586)) (node (lf 99517413499043) (lf 15101206733) (lf 70927023841401) (lf 99517413499043)) (node (lf 16040452267) (lf 15101321423) (lf 3449251) (lf 16040452267))) (node (node (lf 1679533) (lf 103916399648923) (lf 131407546245323) (lf 12080185396)) (node (lf 120407194820755) (lf 1026932878448541828) (lf 1153052362330144976) (lf 136355146301546)) (node (lf 127005338443943) (lf 14899789974) (lf 17249050873) (lf 127005338443943)) (node (lf 12550856883) (lf 141302345490593) (lf 12483338298) (lf 12550856883))) (node (node (lf 1450129) (lf 103916399665325) (lf 15906726117) (lf 136351656640566)) (node (lf 10805829787) (lf 120410416439491) (lf 1024107) (lf 10805829787)) (node (lf 1400875) (lf 999920078253801626) (lf 3522857) (lf 1400875)) (node (lf 846776247694688404) (lf 8634112179769926238370) (lf 12214919222) (lf 846776247694688404))) (node (node (lf 117108525703317) (lf 105015911309487) (lf 1957999) (lf 15301640264)) (node (lf 123705863954589) (lf 15906611405) (lf 140754468831420) (lf 123705863954589)) (node (lf 12684992683) (lf 123709890928845) (lf 3522881) (lf 12684992683)) (node (lf 1515577) (lf 1612349146718330918) (lf 12215001142) (lf 1515577))))) (node (node (node (node (lf 1597573) (lf 3825655833) (lf 131407277777095) (lf 15033573472)) (node (lf 7822230220957683957892) (lf 140200551833775) (lf 16040943791) (lf 17046683720)) (node (lf 11476967587) (lf 14966989007) (lf 14093889002892771967038) (lf 11476967587)) (node (lf 12684992677) (lf 139103053717709) (lf 3457381) (lf 12684992677))) (node (node (lf 1630343) (lf 136901614182553) (lf 15638257893) (lf 100066832859176)) (node (lf 828750302635278484) (lf 15235375299) (lf 17248936169) (lf 128657893703776)) (node (lf 125906229469349) (lf 14765695172) (lf 8658083937) (lf 125906229469349)) (node (lf 3288719401) (lf 14967070927) (lf 3359103) (lf 3288719401))) (node (node (lf 1695889) (lf 102816351084699) (lf 131407411962027) (lf 128654940913716)) (node (lf 10805813403) (lf 13893165251) (lf 1153051262549885104) (lf 139654889193596)) (node (lf 127005875364007) (lf 5704851481) (lf 3219847) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 1153045214564843680) (lf 15301910628) (lf 6863008549520194945170))) (node (node (lf 10403111059) (lf 139100905971885) (lf 130307900350669) (lf 119859250413626)) (node (lf 12819095707) (lf 1053955576194228418) (lf 1040443) (lf 12819095707)) (node (lf 129205167038635) (lf 1810525) (lf 3473717) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 13134568226422339960868) (lf 15033491552) (lf 1396146674501730326)))) (node (node (node (lf 1335443) (lf 3825639449) (lf 1044962122311188646) (lf 15704662122)) (node (lf 10671562903) (lf 1144019321196298398) (lf 17114718415) (lf 126458065109076)) (node (lf 12013854883) (lf 16040714443) (lf 140203773386943) (lf 12013854883)) (node (lf 3288719399) (lf 9298154428528259072156) (lf 3457383) (lf 3288719399))) (node (node (lf 1286289) (lf 1116994424494424216) (lf 15638257833) (lf 119858042454056)) (node (lf 10404368998033204142098) (lf 55531042054213) (lf 17248919761) (lf 128658162139236)) (node (lf 8412526037914533249156) (lf 120960574849172) (lf 8658034785) (lf 8412526037914533249156)) (node (lf 11879702697) (lf 140202699612319) (lf 1106053) (lf 11879702697))) (node (node (lf 1433759) (lf 846779546229620890) (lf 1071986469458690218) (lf 102266795671606)) (node (lf 10805813397) (lf 1035941177349128326) (lf 1693423836756508728) (lf 10805813397)) (node (lf 57727649128487) (lf 8120967193) (lf 3383707) (lf 57727649128487)) (node (lf 11363464596172608667668) (lf 15369789635) (lf 16644087928) (lf 11363464596172608667668))) (node (node (lf 1220629) (lf 1135011022429913244) (lf 15906676941) (lf 128655343566906)) (node (lf 14966841503) (lf 14832738507) (lf 2072701) (lf 14966841503)) (node (lf 129205167022243) (lf 139103322218715) (lf 3424567) (lf 129205167022243)) (node (lf 101717107957911) (lf 128108474179749) (lf 15704580202) (lf 101717107957911)))) (node (node (node (lf 1089541) (lf 8120639513) (lf 66527500755045) (lf 10201137176)) (node (lf 1253401) (lf 4228358193) (lf 131407411994799) (lf 123159932829786)) (node (lf 1351717) (lf 8781650092566125297862) (lf 1153061708313116862) (lf 1351717)) (node (lf 12819243183) (lf 123710025195727) (lf 3375481) (lf 12819243183))) (node (node (lf 1417349) (lf 105016045559979) (lf 136904835899561) (lf 139649252048936)) (node (lf 120407060603027) (lf 125908377182403) (lf 17248886961) (lf 136354877866086)) (node (lf 56628540203047) (lf 1818774) (lf 17249067257) (lf 56628540203047)) (node (lf 12550840499) (lf 123710025212113) (lf 11275378728) (lf 12550840499))) (node (node (lf 401425) (lf 8389107771) (lf 1941613) (lf 123157516910646)) (node (lf 14832345237) (lf 129206509478091) (lf 16712007864) (lf 14832345237)) (node (lf 101716168319113) (lf 122610379350171) (lf 3375401) (lf 101716168319113)) (node (lf 846777897163571364) (lf 15504007331) (lf 10201653272) (lf 846777897163571364))) (node (node (lf 99516339626131) (lf 4228341815) (lf 139104127590605) (lf 14227767368)) (node (lf 2214830105) (lf 15906513101) (lf 141304224522429) (lf 2214830105)) (node (lf 1417261) (lf 121510733455517) (lf 3375425) (lf 1417261)) (node (lf 855785096552530070) (lf 1062975421309026468) (lf 10201735192) (lf 855785096552530070)))) (node (node (node (lf 1613957) (lf 136901614297241) (lf 57731273269289) (lf 136349643374616)) (node (lf 101715631349911) (lf 13624713411) (lf 140203773452463) (lf 136354072559706)) (node (lf 125905692565667) (lf 1008921229322190992) (lf 70927023841377) (lf 125905692565667)) (node (lf 12819226791) (lf 17114603743) (lf 3473785) (lf 12819226791))) (node (node (lf 918828892453732484) (lf 103916399583387) (lf 131407546245291) (lf 116560312827956)) (node (lf 120409073901723) (lf 1026937276495052932) (lf 1153052362330144944) (lf 138554169589866)) (node (lf 127005875314855) (lf 6510256201) (lf 141304224751841) (lf 127005875314855)) (node (lf 12282388643) (lf 141302345474257) (lf 1089608) (lf 12282388643))) (node (node (lf 1712273) (lf 103916399665309) (lf 16980484331) (lf 138550679928886)) (node (lf 10805829783) (lf 129206509461699) (lf 1024091) (lf 10805829783)) (node (lf 102816082665643) (lf 122060556427418) (lf 3260721) (lf 102816082665643)) (node (lf 846777897163456660) (lf 1876069) (lf 12483354682) (lf 846777897163456660))) (node (node (lf 117110136316053) (lf 105015911309471) (lf 69826438324327) (lf 15435874376)) (node (lf 123705863954585) (lf 8707854109071898132676) (lf 140754468700348) (lf 123705863954585)) (node (lf 15906218155) (lf 139103322218709) (lf 3547567) (lf 15906218155)) (node (lf 3825655861) (lf 1612345848116068390) (lf 12483436602) (lf 3825655861))))) (node (node (node (node (lf 1204359) (lf 8120639543) (lf 131407143526599) (lf 15302008932)) (node (lf 1237015) (lf 140200551833759) (lf 17114718439) (lf 119860995244116)) (node (lf 12013838499) (lf 16040730831) (lf 141304358887647) (lf 12013838499)) (node (lf 15906218149) (lf 139103053717661) (lf 3539301) (lf 15906218149))) (node (node (lf 40134926082057) (lf 833265998702641304) (lf 136904835916005) (lf 102265856147496)) (node (lf 828746454143238280) (lf 1017924579749298371) (lf 16040927409) (lf 136354475212896)) (node (lf 125906229502117) (lf 14765695124) (lf 70926889590881) (lf 125906229502117)) (node (lf 3288703017) (lf 17114587355) (lf 3383707) (lf 3288703017))) (node (node (lf 1302663) (lf 855787295844221098) (lf 131407411765419) (lf 136351522422836)) (node (lf 10537361557) (lf 127007486173379) (lf 1859763) (lf 10537361557)) (node (lf 6715398561535624495238) (lf 8120868889) (lf 3449251) (lf 6715398561535624495238)) (node (lf 1387141674337476644) (lf 1153045214430625952) (lf 15436128358) (lf 1387141674337476644))) (node (node (lf 12013723795) (lf 139100905971869) (lf 139104127639757) (lf 123157785346106)) (node (lf 14966579355) (lf 7315628109) (lf 876635) (lf 14966579355)) (node (lf 102816082649251) (lf 68725987057749) (lf 3522869) (lf 102816082649251)) (node (lf 11437260579666835849238) (lf 128108474425541) (lf 15301927012) (lf 11437260579666835849238)))) (node (node (node (lf 1597587) (lf 8120639541) (lf 1071984270166769830) (lf 16644186232)) (node (lf 12282175639) (lf 1144019321196232862) (lf 17114718383) (lf 136353669906516)) (node (lf 12013887651) (lf 14966972615) (lf 140754603065566) (lf 12013887651)) (node (lf 4228259887) (lf 9298167940976408625308) (lf 3539303) (lf 4228259887))) (node (node (lf 1417361) (lf 1531963) (lf 136904835915945) (lf 128654135607336)) (node (lf 102815008792731) (lf 55531042086981) (lf 17248919729) (lf 138553766936676)) (node (lf 8412526040113757855876) (lf 14966907031) (lf 141304359002361) (lf 8412526040113757855876)) (node (lf 11879686313) (lf 17114587343) (lf 1089553) (lf 11879686313))) (node (node (lf 1695903) (lf 855786745484361882) (lf 1071986469458493610) (lf 12214403126)) (node (lf 12684894365) (lf 4899528773) (lf 17181909224) (lf 12684894365)) (node (lf 89464347826477860678582308) (lf 8120770585) (lf 3195149) (lf 89464347826477860678582308)) (node (lf 103916265447603) (lf 15369789603) (lf 16912523388) (lf 103916265447603))) (node (node (lf 46732801155093) (lf 1135011022429847708) (lf 15906676909) (lf 136351925076026)) (node (lf 1318945) (lf 15906480331) (lf 8389500989) (lf 1318945)) (node (lf 837765199746654370) (lf 123709890977949) (lf 3473719) (lf 837765199746654370)) (node (lf 105015777091735) (lf 1062977070778040516) (lf 16644104312) (lf 105015777091735)))) (node (node (node (lf 1122437) (lf 101717107974297) (lf 57731273498665) (lf 116558433779736)) (node (lf 2214797335) (lf 11806492702015303909424) (lf 140203773485263) (lf 125358956118106)) (node (lf 55528894308389) (lf 14027448525) (lf 140203706269886) (lf 55528894308389)) (node (lf 11745452199) (lf 140202833862875) (lf 3408249) (lf 11745452199))) (node (node (lf 1417373) (lf 105016045559963) (lf 16712016041) (lf 100067638165556)) (node (lf 120409073885339) (lf 125908377247941) (lf 15638077617) (lf 138553901154406)) (node (lf 96218610196643) (lf 1622166) (lf 141304358969569) (lf 96218610196643)) (node (lf 12148170915) (lf 141302345490653) (lf 12080685108) (lf 12148170915))) (node (node (lf 1187977) (lf 68723570860085) (lf 68726792478821) (lf 125356540198966)) (node (lf 14832607389) (lf 129206375243971) (lf 140754200363192) (lf 14832607389)) (node (lf 8560118009301034123428) (lf 122610245001371) (lf 3408169) (lf 8560118009301034123428)) (node (lf 846777897163571348) (lf 15772442819) (lf 11275395112) (lf 846777897163571348))) (node (node (lf 117108525670547) (lf 8523341883) (lf 139104127590573) (lf 14630469704)) (node (lf 6509830173) (lf 14832738501) (lf 139104127525053) (lf 6509830173)) (node (lf 11879686315) (lf 139103053766861) (lf 3408193) (lf 11879686315)) (node (lf 828762948696850582) (lf 1062977070777794724) (lf 11275477032) (lf 828762948696850582)))) (node (node (node (lf 1122439) (lf 101716973658265) (lf 66527500738633) (lf 138548666662936)) (node (lf 101715094462601) (lf 15235326147) (lf 9372022478413690945710) (lf 138553095848026)) (node (lf 125906229436579) (lf 1744981) (lf 8658083965) (lf 125906229436579)) (node (lf 16040452263) (lf 15101321375) (lf 3539321) (lf 16040452263))) (node (node (lf 9961593105864873607174) (lf 105015911276715) (lf 130307900334251) (lf 119858847760436)) (node (lf 120409073868947) (lf 8412670172895966150788) (lf 1071986469257216176) (lf 139653681234026)) (node (lf 100617059360931) (lf 8120967253) (lf 17249050849) (lf 100617059360931)) (node (lf 12282388627) (lf 141302345474209) (lf 14228168788) (lf 12282388627))) (node (node (lf 1204243) (lf 139100906021045) (lf 15906726093) (lf 139650191573046)) (node (lf 12819112095) (lf 129207314800843) (lf 1024059) (lf 12819112095)) (node (lf 129204361732267) (lf 999920078253801626) (lf 3375413) (lf 129204361732267)) (node (lf 1499191) (lf 1603340847951945796) (lf 1105992) (lf 1499191))) (node (node (lf 117110136348821) (lf 140200551866551) (lf 16040943847) (lf 15704342600)) (node (lf 725166411895472272) (lf 1695823) (lf 139104060407996) (lf 725166411895472272)) (node (lf 11879686309) (lf 123709890928797) (lf 3391829) (lf 11879686309)) (node (lf 31339772813353) (lf 13208364209916567142438) (lf 1187912) (lf 31339772813353))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156e2a5855a8b3311c42cc47238a221c8c2894743833a014a3a0c431099d1cfe21584ce8e7b0864269473b8aee15862d085608e730e4c19a45838b42160a2ccc4730079155636b85548aeb15a42d385748a8f151c2cc473784be092239ac48d06321302399c1b3043207d22acc5490ab11cc61d282df06c51cbe23b803c8e5b121c288472b8a6a133a390c4370e411ca61ce83348e4f0ea419d472585c20d8a2b3c54b0acd1c8e1d8848f00a515fe2d0857e8e43088426a471f8a0e15922d2c5a70b491c7638785948e370e9c19d4719837e06f4009471788c613ea37bc6f70ac11c560d9821903ed1c4e21587118a82133a387c5a70b111c3615683e285df0bb4177470587e60fc417c846f00791bfe1f983f105f20ae236ac3110da91bd60b684528dab068402945158a6a143a284c3d5002502be05786a509b6138435486ab0dfe1b5437a86ff015e1a94273869506ba02bc35284db0d521bd428484e10d5608dc29885148deb02bc35284db0d521384355860509ce1a5428485e50dea0a0429885108a1302bc35284e10d5614242f2860509ce1a5424786f48a131bfc05786a509c21aac26d86a909ce1a5430285e50e0a1424383830d06be08dc27e42ef85de13e2385c23b06b91c1605786a509c21aac26d87030d511bfe05786a509c21aac26d86a909ce1a5430285e50b860ddc1bc803d04c21bfc383870b0e0a144a385c6f506aa1c260ae824a8e0f0a0c14080528e0b02bc35284db0d52138429886aa8dff1bfc0e185e50b86070400980af0d4a139c34a84db0d52138435583ab05b60d8c12087038a62144a37fc0af0d4a136c35484e70d2a0ddc30285c306f200f413084e10d561bfc123817d0aa11bfe05786a509ce1a5430284e10d561794141828100a61bd437f4701879e132237fc4db0d52138435586fd8a621bee246850e8df3160c37bc5a10b2d1bce0f083fb0b0b15bc05cc5930b1902be2c286ab015e02e4223844902d605b430285e50b861b7c029830905ba0c2c19d801300ce132236fc2830762145a2c2c5850d5202e4057816b02da059430285e50b86138c36f869505c20b7c16c801300a600f405f81c306f21bb22c2c0b9015e05ac0b681650c0a17942e184d909ba1aac34a82e105be0b640098053007a161405f81c30506035c12446ed84921b6e076835c8b0b02e4057816b02da18142f285c309b21374355869505c21bd4009854f817e0d72283c5490b090b5609981e0817302bc0b581650c0a17942e180b905aa1aac26c84e30d521a5405e80bf016e014c36d8467007a112c1bb831306b10b5605c80af02d6059430285e50b860b5435484dd0d2a02f405f80b70dea153c36d803d06b210fe17d844a85ab02e405782430dd902e605c83630d2a1374354845d05aa02e41b1869509c61aac26e85510d5102e616a80af02d6059405c869509c6137435586a9087e141c22e844a8a0f10f428384fa887f131c21f84fb0a16092205cc6050bca170c1b086f50d56136435480b906f200f216ac0af02d618142f2823d05aa1aac37986a909ba1a541b186f5875a0eac02946f385aa1aac05782350ddb14c4374c4810a210b56057823d02ca18142e184d909c61aa434a82630dd902e61bb8360815f18142e180af0172131c12682d50dd21aac26c84e30d521a5413182610ddb0d84375c37700791ba616a80af0172131c126824f0c0a17942e182830502153c029844f0de21aa426e869507560d8a16ac0af0172131c126824f0c0a17942e186df0d560a0c140805305aa0b7c37440b9815e18142f285c301721aac379854f08a61bac126824b0382070c37680128dd7179430280b90d561bcc2a78453089a02bc2e186f10dd61aa426e869505be014c14086e1049d1bce05c86ab015e18142f285c30506092c12781c10386004c37584510de21aa426e8695075a0d8a378c26308cd1bae30285c305c20b5c374c69509ba1aa41318261007902e605786050bca170c26c84e30d521a5405c82e10dbe0934370c1c10386004a36fc4d90d52098c37040b988a2119c1bc8360815f18142f285c3015e032436f80bd017e1b6c372854f0d56136437086a908ce02e2372c44d08a60624177803c8dbf02bc06486050b861a5437284dd0dbd02be30285c3015e02fc059869509c6137435586a908ce154629884fa815f18142f285c30db602bc05e80b70aa2004c0e082470dd21134229846705be1aa402984d90dd502be05780c301961a5426e86a90dcf117427f40af8d2a137435484e30d56170c2f286db0c0a02bc23386e68aa318142f285c3017a02dc36e82e108ce114c35484d90aa11bbe0ce81128ddb18142f282e105ba1a5402984e30dd70a0435546e981ca18142f285c30342014c24b830d0d5602e426c84e30d521a5405b84668dcb1a5426e86a9017218142e180c904c200f417686e48dcf120422646e58d2a137435484e30d561b8e29884f88dc318142e184d909c61aa434a826105b200f205cc6050bca170c228844f07ae0f6400980bf01721a5427185518d56153e24c849700a515162a8802b805615142a746df88ce1aa236ec3d705c2114236dc3d707b2004a36cc1e10b2a1b5e2d385688dab14c427e446788d2119c01e46d385be1b461d583588d9f154401f46cd853e0a7422546cb811e0cda364c07d06511b1e103820f0c6d) (ReplayFast.packedGroup 6 0x1eba3ecc7750faf006400e83288dc31b8412986630cc20cf433347af8cd2094c3d747d585420b923e5c5350ea21f2c246848f0f9e014c1d885130fa703a419a47cb8a6a1f2c26747d1897a130c238831c8f9714d43a885110a1e0ebc1d8839d074e104c21884370f2e1f2c14280530f9f008401283368f97094414481950982115422e87af8dc21ab427386968dc31e6c10586e08f3718b4273862e8f2f12ac18e82f309f11d4629a802d005e079c37184fd0ea21e6c288826903ce1e5c27e479b8a6a1e6a3a8c53503ce13f412886e308aa097c2fc87510f37128426747518f7e181c02e805b0a6a1444261827f082610dc2fd85f703fa1b8238cc0530e0e0ec428946e1822e1ec438f81c68afb0a7417245098032034c2cc43ff8dc613f41ff84050b32101e00c801d06551016069832687ff18f42df87508713091426441ef837613220f3c57d0c1e079c1c48111008601042d885d3066a0cc41ff852f0a26134c0f78289080a132412084070dc110160f3857d0c1e0ffc2978111008a174c2878331099e10143d743ff871215f430781e706e618041b6860507fe16241a085f487ff184c2be860f03ce14ec1ff440785420d8a1ffc5fb022215f430781e7066a0cc413c84d3099e101c20981fb0bf60b0c04380410ba618242848093044a17dc09981e30ade164c2c687d107fd14262e98045001e0b320f3c6110a12079c26f85fc83cf0e2408883310b62174c37082a106c609040f387a28a130e2438c8111066a1e6c19885d3008a1f2c04584c90a121eba3e5c335008216c42e980450062024c0308329066a003c26487cf07960aea3e4c44906c51e6e088857d0c1e017402c802d00621f241c747198afa183c08887cb0afa183c088802d00620e3c19a83310122162401685b10ba6011438c82cd0e9a0a8c194838d01011c6616485090e3213222bec79b07120da40e7457188fa1e92279c57d0ae1101e1c48111008600bc2d885d3008a00c4164840709921b843e0836305ca117423f844d021e05ba203c401080e13ca3e7c00f00ca15ea3e6c449049d079e08881e70a251f06020802d0f1f01a406047198b62174c38c438d836613221c4c11100ba016401680310f1e0e243e0838c838b071426447c380ba016c23d847d0982117430647a184be0a223c7c78f0c1e1f341be81ce8f1f1f343e18607022200bc01687cf0f42184c28984d3099e143c0fd8413090e10dc25086090bee13ec128879704d217e413f81170bf604cc0e3878f07f11f4602e805b08f613043d4845d0c1211f430647cf8a761f323e1c7c30f9b180c26e86108f97017402c87c98a820f123e3c1b50ea51f160dc84c88f87044402e80590f7e183c0e787c18a7e0f123dfc46b00ba016c29d843109891ef621283ee8f7711ac2a847b9801e02fc2bd41e78a7214d40f347b78c1a120426047b58ebe17d23d9c1b504911eb603e80aa8f47136430947958c0a15361a585fe82230444309854d0f231364308458980b2015c2b4c08f043a02a22a6c7a3008a01041b9837d07651526161879083d301b40f443f98ad216240f083fb04e611ec28841cd80f2076a088c02d00620e741d3838b0f46181402e805b0a621e540e68551098a130423d850d090e18242098043008200bc01687ad0c1e10c421b84d30c0e04442fb41cd873a07340f3c60f039f1eb430241cd805a00c41ce83a7071614c43ca84cf0942079a088c1cf0bf209a408b81cd0a9a16241fd83f902660b0c2fd83370376024426480c3049e04440b841cd8abe16041f181cd03d30aa419441cf806216c40e781d109920ca414f82ba83cf133c21586090862181c21b85f70826134c0fd805d00b6010c02085d30982144422a827303d217ec14481330a920cdc04381e70ad215342c087b10bf21d7c0da80930f331e6426447b1822e0f822a4c60905860ff42c685490ade07820f4c0450ba607bc0f4833709921ebe15182cc8eaf1d5c2b447ad869217fa3d1c031005a1e8c1ce83a707111e8e30087a30f571eac3024445888a093a3d5c33d0bfd13ce02e805b098613cc25f47a980ba016c29d87a78856130a3d2c13307f51e8e30983930f43138c301456d8b3615b23cfc117038e1c7c386479d87a2112a3cdc601068617fa3ccc00d001e0f6a284c5d30b620f4c28447978086010412f873d05111e5602e805b09021174260479384a2071a3c8c47b07f11e3e2d3855e89a30884268478d8df20f823c5c14308211e2620f85fe8af70b941b1454b8a9615ea0e6c25100da07ec0e881cd0bf10aae15583de8f0f09d40f1478588aa13fa2a2c13307f900fe07b8545007d1e0e12982988f0304c41fd477f841e1df612981c68ef7107c15683de8ef314e4309477780de0722136c29d05d60afa135c26d006e09aa3bac4fd09f60e1c2cc477380ce024a3b8c2f505e20fba3b7c48b0282102a3b1c2cb0ec51db617b82b88ed700441648409081a122c0a347698042009419d4479805e00c402e847909891d9e209801b003a16f420e84230b8e17143b2c3c907e51bae1bc86ea8ec712242044761830a00f23afc22309a51d760fd84d28eb707ec26a4759890214523abc5a70b011d56239826509f51d4613382650ea11d4e1e584c88ea311c401e474f898e11323a6c29b05991d2e10c84d48e93097c27f4747817e093a3a2c46d0079)) (q (ReplayFast.packedGroup 6 0x1a022aec5fb0b1217d22a9c73b039102b61ec81630899015605685530aba0152425c81d045e1394309884b0d89213e0058007004521361e4842507e10f9608b83e490971b8434946a389fa1a8c27c484988ce13ea423c30b0af91b861b984fd09f2062420386e1108e034c01e82ef06c2018c3fc484786e60c9a422c33d0c75210e1a18678908311fc204483f867e1b0a41ec3410c4120ee0df84c89073021c19a483788aa13ea0f4c11703d120d621586b883d3160c2b083e303d2072a419c08f066920c634e83490ced20be41486c2905b1b0c415c6ab10530d24342482786921a0a1f9c3f307de061c09447718ee20c72412c08f03e9208e1e484270811208615a82a6903f087426946038c06002c00380090b41207627284eb0d41206e109820f0c45206640c8209042218da40cc623040218922f8c2530be1205e0af844e902b0ca414d833690270ebc1d8800a902305b437f480f81ce030a406c6b1084218d2237c46f007a0adc1fa480b8336067c089480982821042403c16d0f361132402c79b0895200e028830b1003114c2f6816e8fff137c26d866c8ffb009401083368d37137426d869a8ff7013c1878093066d1fe607380c089a3006c26847f78c6a1ae42a2865e8feb006c00c81d88fe70f640db84c88fe3137c3f7c4d90ce51fb61eb84c88c3b18741a6c34d06920d3c30d434d8cf20d3430a461d8d4e18741a5868080af0f4c204401f80ae007a3f5c0c106c11fa619480d506491f9e04881f48fcb137426f86648fc705dc22647e1807203023d8c01b003207723cfc025004610423b5c3f50bd304142f445f383b2075c0c2812a8be3082c2f7c117038d17b6225817d08a517a60bc81288bcf0f4c3b540138b7e004a2edc5b90bb5173e2e785ee8bcb170c2f245e38b9a17b22f0c5d10bd1177e2e585e68bbb16f42ef45d98b6e17622eac5b30ba9175e2e385e28ba717142ee45c18b6a175a2d6c5bb0ba516862e085a080a716c402945918b62164200fc017003d014e2d680528017002c02940098012014a003c00700a5004e2f080128bb7176c00945ef8be2004a2f2c5e5002517b62f780128bd317cc00945e78bda004a2efc5df002517662ec80128bab175400945e38bd2004a2eec5e70025175e2eb80128ba7177400945a18bc6004a2c8c5d3002501260248012808f011c0094025804a004a011c0230025012e025801280430084009455d8b2215722b9c5a10ae51bd61ec86f48f33108c3cf476b80161daa3b9c0690f3111961e5846488f3016c23c4143837a050a39bc1b50e6d1dbe20b87b083530f543b7405580aa06a2250c05d09411d36012874c8edb00743b642cd80421dca15ec025059900a600e82bc803f007c014431d80ba0c72040c0190101020e00c8082810b006404241b180b606c207fc05901fd1b5601286d48127008404941478046051a15cc01d057104be00d812e8203016408041498046052215fc01d057d0aee00e82ba85830074160412b803604aa096c01b025904a600d81288afb0bac2be426d803a09b23efc43509a91f7607c820d05311f5606b838f0fa300ec13847cf85be0d623e5c2df08a11ebe1d2835889af10dc26b47a1897a0c1c262474f8e9e1a222cdc0dd0669158e2cd856288cb119422582eb07dd1e6e22f846100791e5e0b282468eeb05f40b84769873a144a3a7c3490ce90bd625e82f50985063e3a78246831b063c0c681e08ea3094403681c8821b043408582468e8b05e4123472382da091a38ac1b5048d1c1e1d385168dff093c12380c90dc911be23787448287050c0fc46e186e613f4351c35d06b2062406482ef0079190e074828d81da0cd2145c28d009a0a2a2d3c6f7038d164e1c3838500790e061c08383007909a601c803b04d116360ec81d501a6020a27bc6ff09a300741f944a185ea0c72167c6e10ed20b3c0108023008e01242ec871509421e842a8845d0f5d12863a182cf0bd2008401186e10bb21c542ed853507f2175c09985df083a144423d83fb0b1a164c2b7872b0942154412f85dd07ff080c13a81e087f310dc26842cf8f961d4429a87230f9614d43a887cf091e0654287839d0fa210dc3e78195091e14d43a8850f073a1f2c3e8879709821b843a182cf0b8e190c351867d0b32099c3ba833d0d190b3e29a87510f961b843e7848f032a0a14287839d0fa21e5c26082cf0c6e16e432786550b32099c3ba833d0ca10b3e29a87510f961b8438387cf091e0654287839d0fa21e5c26082cf0b76198433386390b32099c3ba833d0cc50b3e29a87510f961da438387cf091e0654287839d0fa21f543cb84c108ba0fe416784eb0d350fe622e879a859f14d43ae81330f9e065424785350ea2143c1ce87cb0fa21e5c260845508260a1402682730ed21b840f083f90ade169c2c985810b1a0ff43ee83ff09ee1f642df84550b32035c161841309fa1dd406a863d0cea0b3c1f2811503ba076c1118773066d1f7627383df055a19da3eac4310d2e13ac33447cf8ea21f2c02983b10fa51da63e587510a6a0e9c289850f0eb21da4247805301ca03a41ae836306760ddc3ea47438a6a1cfa38cc0230e851b863e585350ea21b843ed87cf0e311f6e24782810a211f2e1d786fc8f5f178c27385ec8dc314d43e5855108d6117422a8751099e104c21b84a10a1e0e9c1ce87d90dc2) (ReplayFast.packedGroup 6 0x170c00e85410ece1cfc2eb87410b8a16d42d785ab002a0ff41fd83010d9e00ac15783df05ce026419040a1800a000c00080a10af2151c19c85e3043f005c2db806f0032001400180010036076444d85b3043e170426684210eca171219cc0170b6e01bc00c80050006000400d81d90446227c2ea420d8a761cfa050c5b903c6005c2db806f0032006c0ed825107c9007600b85b70b7201bc00c80050006000400d81d90442170409987130b8d005e44f85b3014200740468033002e006405180e1066900760028003000216d42dc801d0ba209e405080330202227c2d981fd00de006400b80050006000427085df067213243a9820d01460f442e28225010e175c2e081e3082e045c2b585830e1a177219cc0a10b86001400180010b790076037889f0b66028401981010672132400e8019002e028c194832f0b7e0004002800306720e9c2d080a10b860ebc0298033101e01bc2a284eb0b5a0a04455824f07b6066c0cb840f085616f619f85e28b6305ac1274545800200140018339074e16841e584e70b950ce619c80a10b8600140018001059e21121f2c7fb05310ce600280030002173c05085c3000a000c0008845000a000c000889681fb006400b80fd011a028a050c001000a000c19c85d1073a02842e7889f0b6616c426e85a10e720cc404685390a1e1b543b443398002000c00280a1058713642e740a18002001400180a10ba20b0c1c984e30b410b0e29f85b90142174413c889f0b6604440008005000607f419a808703c615bc05c833105860ce42eb870f000a000c00084d3044a133c2e084130a890ce603785bd06861734267840109910c1e0d082908143227c2d9839d0a66143c28981a101420ce404e808d060e0f1219cc5b10032005c051833901fa1b52050c89f0b6602841f248ab82d60a0412748a982e209323c1c1fd04ea1e0a217c42f09a9226e3eb889a860f0c1c02948a7886e089a44fc7d7113e16fa0a3c14708211d9600e801b0826106c3b2436586ca170a452c19702e1228e0018001000a16d2450c5d5113f0d142de489b868e16fa3b2c7650b8d22661d683588de704cc379806f03f607fc3fa85b6847308e40b74407872e144a1b3c16b08990d96002800300020d941b38407002521162f1833f0b691fee07780870032005c04b80a30b651ec613c81e080df0014001800100de16d23c6c421022e1e34266479981da039c12540a18032005c07e80e901411d761d180528eb70f94287406f800a000c000806f0e1f178c1a185dc8b6b1f5c00943e5891e1234029406f80de16dc0da83e50f6216d401a80330a7609ba2dac3e509a51596206848b028d0f9603785b7000a000c00082230baa1f5c2df83e50682170a1f2c56500de16dc111806f0b6e06cc002842b07c91596267806f0b6e06d40028003000214ec29a87f10b9d08360198019002e0372037c0050006000403785cf0a76133c44c85bd0fae16fc15684130002000c002806f0b9e1d74167889b085610dc2e8825104a6175c2e084fb0b5a045c22e81bb10b6172c2dc858108fa04cc387406f84b21f5c2df85650b8a08343cc806e8acb10c403743e587ca0cd419882cd09a3013c15e43e5800a00043fd839f057a0b3419b420d83f608342d981eb03fa16e20f5c019002e2112037c75b0b7a01bc2b2850703d616d426a87d70b7e00140018001044a0d142ea41eb898e13442e287d70b7e16f41568005000600040a581170ece0f9442d845508ae171c2ef847f089a102c26a819703d6051a037c4c709a217143eb85bf000a000c000889d00de16cc26a82250b8209642f7489d84b2072244dc4310f32171244cc4310b89037605580a701ba040244bc4db0eb2177a44ac0e506c51e660028003000210dc2e087990b79224e185836081c30384080426780fa075a132c26504ce00f23b0c4fb09f20fc406b8760912309841318593007a0be427c46e18dc20dcc27e84f904c2098c17c803c911f0d04349488d816e0d82445c24902f6093a387c70f07f51dd63d9824d03321dd2092c12507e1222607080fe910f09fc1234885815e13ac33348838c0a002400385e490830f44420488181c6024a400c4c7100121fe21084cc90fb0024005802090f711fc2054879866e0c3c3a647bd856e1ef243bc53f09f11bde37b81c88eef08343bb487385360aea397c37b05750e6e1cf839b109d11d608b8150865b11d4397405980b221ca088c019003a16fc1be832c80b3016402e8111078d21d61be832690e7016402e83c490e310ac26a486f864a218614e873b85d60aea13bc27710c108be39d822f0fe11cee272873b0d8a14ec272882c90cf219c1ac45898d1e162435343ef88b60fba436c1bd10d70f642644869837a1c023c2c2510f09219e073836090cb031c031808090c7106c09986d90999118e23184fe8e7708bc3f8873a84ab0954430c0f9053117e62fc8007001600242ec485f8c4221761a5868490b7105c1f148598012170242bc0090bc5211604780a68b130cfc2c4473b845e207439d85f90c922114370863c908b2114320485589fa13ec23b86ea8e771cec27286aa90a7139436248518682187a425c3c910460b2427b4835821605ba39dc84b09ca20f42728635067e1b0c105881f0e761d0440f84cf0d62197c2f8855f0dae078409988348e7709d432f4589867a))) (q (q (ReplayFast.packedGroup 6 0x43c0d340fd820a03f222bc06511010e460168009000e002c2eb4365805a001c005800908cd080e016871880b300242a2402d805a17fa022c259005f07f40e3402d805a1844022802f0c1d00b6016860700b218143df86ea83cf09e409985a681e70704264403f81e600fa0f2c1b3011e085c0fb41cb801a020202ec1b306ca1804006801680b7088c26a404580b21b3a021c22509a9010613c85a6805f00b430384310e561e8a016c02d0c2600bc29a85ff00b2181435181e5008a010c02083910bf2017402d802f086e17dc0168613040618243b785870ace045c0f3832709a601b40fd81ca872300bc22b87b480bb017401741e583ce11542a3839103c9151e017802d0a6a184a282c105025511f60b6844c88f30034042445780b21e521c8c02d08ae184a02ec02d0ba1016e016861307ba017402d84c3090211e2101c5350dfd079627c861083bf07942aa8150839f003c0404031886e1352016c02d005e077c02c86050a9a1572017c60f00b2073a016c0590c0a14942fd802d0bee080c01784210c1200c4307887f0b2a16941c844218406105c09983fb041b163c27987b0806308343c8402f805e18243c8847b0f52183c2fd802d0bee080c02c86050a4a10843c881e70086010402280310bf2045c3c6878501e100c627284e10bfa183412f86e6805f016430285fb0f2200b42fb820304f2149409987c30a76183c36c8504805b017402d854708f600b43078437098614ec3c8402d80b218142fd85250a8e11ec10385050b2a1b5c2cb85610b52182423e860d0f22010402180450bf6138c30182790a060a44018845d08961134170802d09ca078c2fe808702da1cdc2c885f9038601ac3a88248805b0104016802f001a05b4060402f808600bc2c880bf02dd172e15082bc8b5300c4216840b02621ec22a3c5fb00b21814292870d0c1e081c1c885a90a8e14163c484cc872317ec10382790086140c020829100b218142928031008a136428284e109ca138c30883910c1a17f430181e708ba0d641ae82e1017e1bcc2c8816d0b96113412385f908fe09443048415099a03c42ce811501721e04089470d83ce138430684d90c2214ec377c45d09f1016602c87790dde1e42382c1b509911bfe02e805b090e1e9a379c0690f8207042c846f185c20d62377c53f00b118060ec806106c917d615182bc893f09cc3ee403183ce00c21a7c0bf049900c62ff849f0c1e00c41a1834f0c0217d4192832700e60a7c2ea83cf0b211bae1a4860e8d9f0d24302449f83ce1bac30083250d9e017402d8043008a14d4377860707920f2c1f383e9093d1bbe0f386eb0c020c9414f803107ba0aea24fc49f097d1bae36785410f551b9614f82be8dc302fc1b046cf80b2181426781e7006210c42ff85d5064a1a8e19e860088af017402d845508ae1eda2eac29f05751746167861283d70a7c0f545cd80fa0c9a2e5c25f0e29171e366873a802f07dc00b81f48b8b05b422845c384b6097401e45bf87b210ec0c386ef07bd16f614084990a2d16ee17d80d700790e0e22c838307020ce42dcc26109f5116627e84f904c60ce209dc42d0276102a155c459055516de2fd8009000e002c2ed45b5879a0f3c2ed45b3836e06e408845af8a52148c36245ab91260d722d3c1fd03c1000600086e08b4700044484265800209921cdc00107351686000887c865b00041964599800221222c9c0010ec1163600086a28aff000442a45458002213a237c00108dd14f6000880689e3000440840498002012226bc0011009011e000804680430004010404b8002012a011c00100450096000802488cf00043cf43e58002164a1c0c00107010f7e00086fe87b700043cd43658002163219cc0010b310c8600086ea86030004382403d800200f2173c0010dc90abe000846684730004378421f81ae032c12541eb85f20aea0d3c17b0471069606480c0822300043fe40fd82f205ba07ac0cb018503c610085a709990056009833f0bc900160eb81db044204aa001c21b09ad000600280030002228c38788a3000a000c00080f10bba00541a281eb0b6503c64518015000a000c000821d1141028621b871080df0f4424a836680a714f4267403387520cd2015c2bd067500761ac83130895006e28b84a50a2500660478738802f06740a44015802e16dc2dc806f00320014001800100360054139827504f216b42e8802b0b86076c12f85cf0a560d94019802b002e16dc0008005000616e400a82750b5a01bc00c801b03b6097c3eb85bf0b9e170c29581d9003a168c2a3821f0b9a088c01ac3410ba900ce128806f000a000c00084f109b6137422a85df0b42120428b83ad0756014c455816b06ae113a015c5b9002a09e42e88539002a16e413c85d104e61da200ac01d002e16dc2dc806f006a00cc00c80050006000400d80150a3207640ed802b0b9a08842e080a10b9e09bc295851f0b86174439f87670fb6175c379847b0a2a0e843ae40a18056173400b85b700de006400d81db04be16ec16784e50ba100ae00e80150a32001400180010a5a148c29485c30ba2173c08883470b6603f41ce875a803b005c2db806f03f61fd200ac0170b6e01bc00c80050006000400d80a10ad615bc2b684f30b0615fc05c85790b3e087c2e681d903b6088411182510b82175414c8297034a069c07880f901ea) (ReplayFast.packedGroup 6 0x10c405380a907da01a4159889310fe0e4c1d2800b000e00542f1487f8a9e221c1ac42b380a206640ca857d0dc20d840248237016e0acc44f45bb800e0c2c370434d8b760d320e6c6c310fe13320dcc1b903991f9e1ad83950f3e002c00387e70b9520ee175829d057101a644980a907ce01a4145828f00a215f444d84ff06c2032441d80c09143206c266489f831600f244dc0a9086201a444d8893051e06540d0805107260bc4401489b912601a41478051112f15f41ac4069874e01a2449c04f0afa2022448c22f0ce522263498621068e1b0a144c051051101a605483e7014e13241ae835900d2221a054c0a9014e1efc05f824109920a7c08848878afa0a7402548818366076243fc65f0402192a43ec3a510b3002c003811090af0c9c40387be90ab0d2c34142f185e20c72054c0a90f7e03943d7c807064d02a605487ae8fcf146c2f147af84da20243f383a5001600a2054c0a904da029c1b080bf04821ebc02447e1841e07f432d47af853e1322054c0a904da20243f087af057d1f861368360857f002c00387e1057d06960d284fe89d313a427284e10cd913a633984e90d7d02a613680a906c1201e03188068fff1ffc33884e90d7902a602680a8909f1a4c342884b867a1aaa3f5c691067e1aa2054c0290582003c3f040a7814e181400487eb0152029c302800905021efc11b84ff0a4102a6053860501520022424c6830d521fd61a5861e815302a43f5c3d9102502a602687eb001a02a43df47eb814e00443f587f5079e0fb40ce8009017a03b41af857d05b20ae20cec1c1033a21160b38112906b0a0414180088feb004401445218fea1482410c7f109ca19c2409c1a103321132408c6350d86192c10886350d721b0c431865e8a43148436247c18f821a4a407c8050d851fae00882b900720bac3f5880981da03941af47eb801a1faa403c0c701811476117867086b7147436188090d89029e0538807009e00342d580a98182031c19340a786b60c241858330810b029c05480cd01090d6e40383a5009e0044006835b018200e415c48098a4e1aaa403c1c10e020e94403452189b2138435e451d8a42147436045218a361484354480780220d6416982ba8b5f1edc2d7480589c21aea3e1c7c30d25147628e86a69007150c26047fd8d5e1adc319865d029e19223fdc3d509911fd626c84db0d7d1f9e13683588fb3083c43147d7807a0b6426b471d81d2038c1274151822e082c0a843fb882a0fec38e84cc8f870cfc35547c1867e0e4c355479f80121e7a3dfc5ab0afa0d823dec5ab06c215f419547b78a52147c36147b58922145a116c0890459181e0df81bd022105160df8007028a181a040c3290fd202023d5c2c900491ea612c82988f4f067c20647a3832a13023cfc007001617823cdc0910675060e26184bb030606c23cbc2c90596001c012479580b20d94200833a8f230adc192478d86f60c9a3c4c27f0a2d18261cc86088f0f06e40db85e08f0b1f6c288848d0b411e0625a84a903151de6193832501a60be401e476786ba0d6405b82d900790f1e130879687830f1c44483c088e31c6423884fb09f20e14132476589fa13e4238c47104c905a60b480088ec313fc3aec26304c200f23adc26107c91d462988458870714fc1c1473b82c2091a2ddc073064d00b601685ba870700b41c14459805a1162000c02d0001168e01685a284cb00b4132439b805a0e6a196c02d0659166601685988b2700b42c9458d805a16322bfc02d0afd11be016846e8a7b00b429e44f1805a13c226bc02d09ad00260168008800f00b4003400b805a002a39bc02d10250f9601683e4870300b41c043df805a0f7a1edc02d07b5142601685088e3300b43ec4339805a0ce2190c02d06410c0601683008dab00b436a403d805a00f2173c02d05cd0abe01682ae847300b411c40f5849a091c07280f480b300b402c800700160024012840e8e2b1174227470f805a0dd41b8803c8e1b01f4068c0d1064d099e10b807d04cd061e016826509f6061c0ed46ff805a002c42b46f38a22067c0fc46eb85f20bec19545c3805a170a133c26703b2061406b826e83bb06240c381dc8dcf131c38083cd0b811b66016800b10b11b3e186858186c61c6c1ac855b819617421bfc335052b0184049414f83fe04cc20b811707c616042c386d70ab6159c0f0814f052a071a1bdc02d06f60dfc01e46a386e20d82350c6a30d8a137435046a389b2138c34f461388a2112c0cd816e8c2300b40048007001616b2307c44b089e0f64306c19902dd16be2d786c087fb04cc20e83fc85c70c2415082e28c1300b416c803d06de02c41ae4607812207e224ec49d0a2d174607185d08c0b03b4072835c835706ac260460381d201aa2dfc02d05c20b6405b80bf007a16fc024460185da0b922ffc1fd0f0d17f60fe820b0c4917ee07482888bf30d8c1ac80cb018117de01b838e8ba3019406045c5805a144c2e2850e84ab081413a82548b4300b400385a08293034c138410b8436093c08581488b9700b4004800b000e173a2e2c0e90da9067e0cf8059805a01622d4c427109516960df87e68b2300b4063803c84ef149413b42558a560952236c46d0f79163e18988028277122c09d455d87aa20222aac3d90b8915360dd88868a8f0f344104545832e20d21f4c3090b9507ae1f481ea834f)) (q (ReplayFast.packedGroup 6 0xaf2054c55d015213a2306c607099105be18782bc80cb0194010416981d6038c1af40a982de029c1f380a90aba0fb40b4416f814e0f9c212801d057a215c071833682d300740b4844d09a205bc1ae83270f3a11be003860d0bb905be0b7846f02be08ca0b4c4850c2213943cf40a9814e0f9c41d80a908961144241886702d1225e03d8326803b0b7c00e4893841e192a42bc3a906b915762ae83ad06ba005442b80e30f6a013c15e871a90af0eb402788968ff3001c05a87f9007915762ae8481002a1c1a2aec8570ab905be01b80b5009205ba2aec3a711250d961b2855d08cd1bde37b84cc910f0e4c1ac479d901e0b64268844d02be1e72407c44b033611423fcc49902be11323e7c17b03b51dce19b857d80c20442268c3d902d21132053c887014e227c1758029045b1dcc19340bb816202ec268803c83e707e40f9822d0041029e2be80a68667174419946f98df2216a3cec03d02de01dc024477386b2129c1b0457d90c210e423f879c89a302b4023413f83ea07cc010813f0b41129e0738806814f09d41c980a6869b139433740a784ea029c43082bb005200e417b86a30ff20d344074403840e1f8431b42bf8cc20d24333417386b205cc136427590c20aec17b83588487045c3244233800e03020f8c6710d8218cc32e820904ea22d20b9c359057e013c2be40a7802a029c43082bb005200e417b86a311321dcc06040a7890e218415d80290a22145c01c803b0d4612d41d683ab01821e3c006800702e6068c20184c8802b090c2188015014e1c3c0f88243094e0a7c45c87cf053621f421b8195099204b411944a78486005417b828a825b06d4096428b88620aea121c4d103e222e43e788cb07da0054145832104c2129c005829b053a0e9412144a7833206540c5428b91960fb40f884d111721f3c14d829d002a0bdc454836f007a0a2c121c363048608dc0c584b7094d22a6465801505ee07c4268829d053622e43e782b5117a00441c78037016e035c463827b037622a245ec281117a002c182831906c6032c1c748b9853e0a7422888130d9a090c1b180ed1171232e268829f053a07c400a80a70e1e232446548cd86921aaa465c015014e13440f8829b06d20dcc3e788b1053e07bc463c543118e0a42464c16508a1129e3c0818b0f46129c18ac315001522f6140828300160eac2468314913f10cc15d47cf81da1f3a44dc4c90f97070c0e081108c5f1acc31788630cb1134600a88bd06e607c444d842507ce0da43e58543118e07bc44f84d10521231e02882f10f4504b60e0812c916f131c1ec88b6915b114416f84d90f3d227e44f8291114703a40768332913f09f443ec331074a1fbe004887c8f971f2c21987ee90130e9c45886d50a1d163e2c786a90a5a1b023f7c1f104fe005445e82830f96007c1b4837502020c8c17b83ed085208a4055861c8f97005417b88731161163e294852b0d4d10a60da8808856703a42d04293864209842bf4233847e08cc0c541f1802a228c1f381f110260acc218829285670044034858f01da002a149c01503e2228c1f38813117a0da4387829301da1f2c43e4293856607c445183e7102600543b6832306e61fbc456829301d2037c44f84290055227e00f80a30c391fbe1c684330a1b08bc1dac7ef0ce10ace0f888a307ce005415983530a1a112a1cac20910c50ace0f888a307ce204c00a84c900d21db4387833501d2019c3e5802080d3003c170806885170e541db83b50f46002a0f8c2b3114607c414d83e705150a3e1b7803c83e3227c45183e705660a3c21383a509920af40f88336851f0acc00a88bd06d20dcc147889e918b1a0c461c3490d510ace1d3889e85170acc14548bf874a002244fc015113e22fa460c0d501ae076a456c04f115922fe00a88a307ce22f43e78375084a0cc41f484c90f1e0d8a45ec76d002922ee10b888091730c4c00547cb82c600241ec87ca916f01ac02348b58cba1adc36088630c6522ce26f866891630e9c19848a3802a0bdc43983371146175426481f183e20a2a147c0ed074a0bc414785430f4706843d1451f8a3e149435448af90e60cc2456c0510525228e1d380151136227e007829d00d1226e00a888785ee0aea3e7c04f01ca15f41b142b3899207c419b40a7802a0bdc160406986c6032c07280c0802b029c00a80690f9e0f9c1f6881305660ad4302889b0b76221a44dc76706ba059411b844d0c1f129c0c542b3912603b403480150f9e0f9c40985bb014e20ec15983130016183a449c83b06b120262e181da8f9f01a43e78809002a029c30285bb10c20acc189800b0221202603480150342218415947cf80d2005405387af8de2153c372c021004a0cca2e3c20709990ace227824306c101a603485c7056a029c302801507ce204c159858f000e183e2ee84310c1b001c44142b390260d7415980c1006e18342268481051d171e00a806907ce204c05385c701da163c00580a88b8f005403483e7014e1bc405442b38f9e001a054c83b01520ae2034c0a7002a0acc30282bf00d2029c302887c857f1ebc1ae4069802a06842e38068856709b4404806905660d642c783130dca00ec30742b384da0afc1b040a98076184a034c1a1102e183a00ac0a701520fb403482b31126005415a87bf10fe02fc443c5dd0862220e02585e306920e4c44140158152) (ReplayFast.packedGroup 6 0xaf41984367890a0d9a147c36b051d00ae00585a10055147e16f84830895146e13d80068a031b2430e440791161c3a202c36906490fb616d804a87cf0b6c005435f807617da19dc1ab06750d6e3d9824d033205c2199c191110d0b160c28270858317642ed85d70bc61f642e0415d86c602fc0b0815d004a0b1400a428b830a092a0d5c3cd079e008200ac00b017a0d8a000c00105ee06ac00a82c083b319b42708672814f1a441a18682802b00540ec829d014e000414d836301960cca00ac0a7002a006c1f681ab014e000417b883b05720a6c1b180cb017a00f41ad82610afe12cc252828b0f010d6e0d5800105ee20ec053836301960f9c01e88c90a410c5631581330ca108f621481b502f208f2178c4810d9906ae00080a705ee06ac457429f8cfe0d24352428b82ba0c520d5c2b506b506461f48330826f05ec22840a7814e00041a982f7002a10c414588730baa0b041b98137075221f44078520826f14d409b40a783560644053829f002a00041aa8321058613a41308708835700040c8836d0642029c1d583ad0a620bc4005848f035506461c983a505e20a7c05382c300020bdc1af838f01ae0d5400a87ff074e092c0c8819b10050d7e0008373014e0a7c14d88b10a410a7e053829f00020d4c40782c2814f000400a80a705ee0ae41aa870f06be222c1c4c1c302210d7e0e08161049d0b0e1d283a90015069634888510d5104de1d583ad0a22123c005412d8a3e1b1429586aa821b08ec096818a8003000414e835900020a740078137021a0d8443381a4827f04fc3a7427784ce1b0c29286a684cf148c29686aa826f000414e8361021a0a7c09b84fe821b0e9c086423d8b86091a09fc33f108504de11d84c8821b000414e829f003a1482014c3050626130200ec867003a203c0054001821a00a40868267000104be29a87da80030004053813f021a04bc4238361016e1f44145412f8002029c00a84ff025e21fc20381c10e7504be1d3852080030434000802986b20bac1454001802a029c2dd812f021a029c218886100520d8411e844f09021294000813684db091422841a787121142097c015014e04bc08684ff026e059e29a86e8826f043421880a710c21012086c10d026e00540b38277034616ba0b3c015014e04dc08681670a3216ec0d3826d0dc20d844338049047a113c27c84810fcd09b628c826d0b4616bc1cb858e834f00540538137021a059c28c84f9034e16ba0b3c519025e14040b3854f0bc6173c28d81a30bc1059e09781670dc2219c2f185cf0092149c3f383970bc9059e097851906ae092412581c302d6111c02385110fcd043600a80a7026e059c2dd835f021a227c17586e106c208f42278481094a178427c82c28b7715541ab82b68abb131c1ab87cc86bf059c09b80a7002a04bc086889f05d61b8427f85cf09b20e9c2f0412f83821c8a086c12f08720fb41f38167026e029c00a835f08c615740e0816d021a044a2aec3a7080a0d5c124824b038605ac02388830bb9101637084b486bf0f9c0b38137014e00540d3835f05d60d5c41d82b70eba1014283c1c3096b0b0c2f0440586be0d5c1278165080a00f21afc361047a11420d3c3e7003a029c24083ad06be11342688049034e1d4a15bc1c1056d0d7e1d681c3017e22ac2dd416786b20bac44f8167027e04dc053876702ca0d7405e835905be04bc00a82a908260d7c123818f025a183a1afc54f0e1606141af83d909e2202c004435f8bc617642e985d70b82228408b86f88347120428b4167814e04dc3b3816507ce11341f6860f026e029c1ac82df06ba02f43b3816507ce11340cf83ed04ee153c38583230b9e01241f3844d090222b209bc35f0a0e029c00a8745108e0d8443381670e6600a427f85a3047a129425a88bf026e068a0b3c0a70e8a211c433835f038200540b38733113e00ec09f80a70e8a211c2ae83608e8b141c13a4167848e059c45f47338a0e04bc21c45b38d76136c360450787ce141c1af455d816e09c2283c0f3014d101e1ac835d05d602dc01e439984f219621afc0a710fe211c37085df074e13842f04277814e1d9c13084fe828313642e5412f884a029c13a886110ce104c09f842d00521b841d38277057600ec097814084ef0aa42f185d90092174c2e0811704220f8c283859d099a14643f385a30a0105061d281c107aa09dc0a0800886470584089414f8d6218d4325814f0cbd090e1218632856f05b4127413f814e00540da835f027e0bdc191870f0b861d14214413f856e10ac1af832700f2173405382b7073206d400a8861057609d435183a5057a04fc22b8336873306d41f384c8856f0d7c2e6861d06be029c3a48015064e0adc4308886856f01e403f81b5056e170c01e824702ca05842e784db0bbd0d7e1ad802882d302f41cc835e827f1ccc10c8169027d0d6e05383e7113509de422800884cf14ec27c40a7814e099c0ec828b05ee2184116426783b200a20edc1b30432220426481090be5076621880a683ab076c0ea8223010502a629b8406814f02a405383730ed9029e0538425015215740ec835b06d21db20ecc55d0152029c1f6841308661db419181d903e319bc26f86c083b30da428685b303b6076412881fb099a167c2a587f10ce21b1435481f104ce09dc30f455d802a15721ffc13307fd157645887070622)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c2098523041201d429c80b50b2e1584298826b0a5a04540d1828508060f84338877d0c910f862c188b307c2137c277863901e21932296c15f0f0114ae05d8527900e0caa291c07509ae0e9c24082770b7a059422781a305be0a0c015401d87ae0b8400e451b817e1f241a7420989ae08241ed837504c9082626b80010411114622885ce8a0f12a4282c3a70a1d135e26b813e88c7118c34144e98116008226bc07508df14e424083970a1d10161578379047213f21f5c0bf00950f8e15784fe840306cc41981e5104a0e941d4820283bb17b413b41d783ba1c3a0b0c20103c5044e0b68112819f033406781d68283142427c4075828201d40b08693080a20b20b0c3430d85046e0b0811b0f010c8e0e0832286870d0c342434d8382093219dc2ad0d0900be1f1871f005d0bf60cc824882f30dcc38c86ef09f20ce428480c90f7905ce1ed8485102d05060bc880502f20bf40b984e906760dcc0a0845882e70bf423783eb02f20d3403a82fd08de05cc19243eb827e14fc2c6434d85fa01d4237834d10de0d621a6c13f0a7e11620bcc2fd07d605e41a6845d0002141426b80ff096613e226bc45d0a0a1d820bcc3eb05fa135c3478681067a05e4353450586420d4c1aa850088df0db4237450184c2059446484c704990fae17e845d00020faa26bc45d00020dcc1ae835909fe1bc427c832b05b212942c880bb04c2201a1f5c17907d604fa17ec52105fa135c410440586d2221c430840489af140426b84d911851406053807506d20c940008861111a0f6a26bc4d90d05029e05382fd89b21b02153c2fd06c50826202850083bf012c172418b87ae0b84153854909ad058e26f8666816b133410480b50692077a08cc11902c6062a278c3d705c217b2231c4df0cc1114626f85ac88670b6406a803c86d7070c1b58603000d0fb61eb82e10a3e0d9c00a40a789b2029a1f5c37306490e461ec81c109e10e360e1836a85fb155405f85e284ef1c3c3b3426580fe0c9a0ecc22f0ccd05e61b6853f0ddd03fe16c82fc81b705e428240c581b6031407f414189520004192407582821b0c03a8685062e23320a0c075073211ac0a0827703b20f2c1fa8127023e0c84309846305b209920ecc07508d6050427281d884ef01d42358141073213a423583cb07ea09dc27c857f030a0c8218bc46b06da21da12bc0910221022604480208423032c1b14209866220cc19a83e90c3a0d641b1836f0ba1077e32082010ca902d631d82010c9d01d618b8399082610cc1c883cb08b60fac31a868504220fd408a8127023e184c16c82e1007a1e1c2f080b500ea01ac1c680870d861ae432f81330412022c0ef80270c41084636286730866116c1e583990c96095c1fa86c30c6a192c1088413022a071c2b085970b5e13321f5c31710410e661f5800087230c5c3ff43578d0a0d0c349433b872604fa18bc14108b61482160c70f06b90a4e1e783cd08660a4c0d583ab058106ae141827f0502001c0d542c1809602fc1b183e9116106c617286e081e71c1400083f5036210cc07984330bd205040c2811d069e15341608293035709cc140828303550b061f686d0835716dc1c886ff0db2172c10481aa85270e9c00d428b87561bea0d8c14100020fd40d8870508660a2c079c0f302510a2e21985e90a32061408e828b069e1534139850b05020a0c16084c90016090416d8362836300041fa82930e0a10cc0a085e9062e04a4387828f03610c5e21985e9028205fc0c2811d06761cd4145834f05020a0c37f429380020fd414981270a450a4e21981410bd20a4c19d81290e1e06c63ea81c1049a091c05b8281106a00f40d8848d062e130219dc4330bd205040bf8185023a0d7c1a7854d051609cc14082830676163c160433b8016123416d84c10606151a145c28b06aa006a149c4330bd20e5c147817f030a0d3c2a68819003609cc14082830e6a172c36c83910b6e06ae2948862828300040a081ab07960fd4228826304ef0f2c21984a50bd21132131c29309f108de130832083e709f413d8008835705041c1882d100a05041c181ab08de1d220d5c507079e0f342638141070609dc2198001082606ac1d2846f09f213fc259826304c200f417e8357046e0cec0f9827d0a3507ce12788a503e50cee40d84e1073218ba11bc4e10bbd06ae40d83cf079a131c293833b0a9e13fc1ae81ab0dce177c2eb8023046e08340fc85b4867717d41bb87b90675149e025846f0a9d141e2838141070620b2283c14100020fd422884330826141c35a86bb0c62191c105820d03de196a106c133041a15c2283c50703821c02283c433028200041fa8451070604a40c284ff08df0dcc09f434f83860d3a228c749024e0c821b5c0bf0a9e222c12483630e1e0a3c06b82ed071d050600084330a4205043e383cb0a3e0d9c3cf80bd08a20adc1b5445184e609f42d7881086d70fd4145c5e9051604a20a0c36b0a420f2c219800102820fd408f83a907960d9c28f800b08dd05061e583670a3e1dac36e845106ae050407682b70a0e093a1b5c521086600041b587c70796147c1b3852507ea02f41e585e90dba114429382d90ece17a42938129007a070406b824c8a4f061408e824d0386178a292c0070dfd0dae29083cb00020dac1fa81270ece148e387828f027d0dae29083cb086600043b5851f0dba) (ReplayFast.packedGroup 6 0xb0c04e83c5063212ac25b85f5021a1322062c39306620fa41b1854103de147c2fa80c506320f12024c0db069e0704024416383861d1a084c0d9017a0e3415b804681b30134027846c80bb017401ac53501b2133a009c03500250326047821d0a4a209202ec05d01920a2417f884e820f0aac33840c980ba08cc1d28109034e10fc29d817301920ddc1bc8321020e0c7419c843709f60604260847b112208bc210866a819313f427c8269067203241b0816305c9069e0d3850d008710dc02141a785fe0a9a0b9c05d04660ea41d2853b05b61bbc21b832106a605cc1178610821314ac02e801f04020d040ec40db85fa0932041c6b70c9218cc0f3865c80bb077429084b3046e01740da81dd034e15243f681f5074a0ea404184d9109d020e28385cf0b9611ec0b5834f0b86117c16c844e80e301c4088405d836a13242028219012201740848523079a076c06d808303a508de11b884e855b0d0430d83450cf108de0ee8521046e0d9c11b81a70966101426c86910d5e1a0c15687fc846f14ec11b44b38966213a0fac1b50fda1fcc264850103ea0124023802a896710dc02184b306cd15260e0886a896714ec259452b843600c21b3c54906830d9c33a83410c290d9e19e834b0c2d0b0e198833507d214aa0d3c3cb094a116c41d8367034e0d8c1b082c30ed9152626c86a88843189c33484210c990806100808f043a0244042454782e2092a29ec3630c020d7229bc3a507521fba0f1c1fd03c514b61bc8321065a048c1f8452b88ae0d8a293c18904e110160dd8833011e087441283a503e6005a11bc405046d149610181f68a47008401181f68a3f20cc04781ef074a17d419b451b85be0d820e9c1d30499140605f851b0a020d8a283c6b70d5e1b1431984210cb904ae06d812b030a0d3a282c0750079140616c85c289df00dc093830089af1b6c14844d187ea00041f844c5911605c2259c10708b112a610d87de894b10c41f744a1875a11ce1418512862b18ac1058651062a1ec211bc4f9046e13ea236c2e1002907e6170845283bb14ec0ee845883eb0b7c24187ed0dea012a085c1bb03ea042c0fc436b809a02f41ae836305da1f541af838f049a03541b5846d05ca00440b8446d85c205b4023446989be214a1f7c3cb07dd1146142845088c7130c25084bc88a314d42478510887f14ec3a04091801a024221cc4690a0110a61eb88b686ff00b41bf44078a7e1d541c0876486d702fc1b54091837e0242106c20b04190d6e0da835a880716843ca43ed888216fa0c3c03b030d0f860da877483170eac0c5423d807608f21e7c3a70b01085e1ba88968403085c1004173806e05ca034c0690de10dfe0c4877886930f543c5431787b214f208ec3cf02390c461e4846c85ff140c410402d831200b2090c45b02410b6e29d86ef020f0db41bb837906420ce427d8181098a1e8418e4067866a0f2c22d84c907e2019c08386e4854f0a9c34942ab8cba0ffc31942a7907a1aaa152c5e90db900d601a85e48527084428b40c7866a0cc429b85c48107018c06380828123024400b42898a761d54190876484df15d41ff423384660cd2131c00f012508ce19883e90461052e00d8519029508c61ac855b06c5047623b811d07e9084602782888183013c00782db01820d8a104c0c9007905ee18886ce82b713443fc804881ef144c0d080f681e70b9c0bd826e80eb0b6421f403f8a6205e200dc03f00ea006c079846b02b503ce01f801b00ea036425480f282b714c413140f3852603ca090c3cb0a3d006e03a83a7007e0e6403a812108d60c5c29881a30dc6154437e832106ee0de40c08185063a0fd426083cd091e006c0ad82e51129048603a8121003507c61768362824301d406c84a5095200fc1cc81210ffd05d61ae832b01ca201a090c3cb1026113407e83f4807f01d40ba8121007d077619084730b7100fe03a83a700ea006c03a803f01b1062e16f818b04221b4a0e2c2df03b900fe2548075007e05d414082830a4a1b040e284db0d75046e12d811a838b0b7c1f682a682eb05d403a853101b1068e298818d8902143a0c5c3db0a3d05d601f81f0826b06ec09a403f80ea00fc06c413584fe1e1437941218ea20c8423982610aa103661d380d8807f01d41d3803e816b0d54203403f80ea12a40008539007e0c9409f405583220d6201fc0750a7204fc2548001094a01d429c8531016a01541b8870f087201d436f87070f1209cc140803f0d9204841bf8428807f00ac17f81750826100c26685970b2a167c2c186d70a9600fc26d865d1072078a01fc6ad0d661af4322860b0bd61724352867f0cb21ea415585a7026a00fa0b1c00f00220a940e2415b8466002c2bd40b5816a052e03a88b1074e03fe2e2833481ef0a1c2e540d9803620241d387d2816b01d429887ff00ab01d4240850700a9017e293835c80ab01d4240850500ea0e9c29184b309ae000403a848100aa1bc41ae80ff0a5501562098523041201d429c80b50b3a02e42cb85610872052c298826b09ae0004240835106ea1c3c0ba80ad03460f840b186b70ce219243548253041e1dfc0c5811508a21e0402f815b003603642cf854b0b2a1b5c2cb857304e60a1c14b8299046219740c680f700a9058e03a85310a72148c231834902c50f861f082df06c6201c19443e1800e002c22841a389ae)) (q (ReplayFast.packedGroup 6 0x230425182650b51008e215874b00460b241e4842b008e04940ba41778fd200f20bac3c90aca011a011c42b07921f14011412587f2128c092416f81a21d34027829482c70bfc2a485208293222c0a48248815b02b4193832905ee0aec007829b102a024c0758330815b133c28c84d503f602b40b781750d8a1aa430f865d0c9203e413c8163053105d626c885f0d5505be03685790ac6056c0b784d90c9105be03685790ac607240b1c2591091056e325889d0d89051e12985530f0503f606d829081cb03ac14a40c780c2031c068c8790669031e063804f01d61d3419840c7852a024c193800f070a0aea056c437015714ec267406186520204030800f066a05bc19b407f86961aaa034c07f04461c34055405f80a610bc06240538436014c110822500d1014e112805f0d56014c35040698c96197c3108693002619cc12987770abe1b5c2ff80870e720a9a02fc88f0c4100fe1ce80c680371a4c19d86b0800f001c237801a806b11843f184bc800f006c1cb803500d2001c0bd850e800f00d402f801b072e1da401f800681530dbc147806f82460c02034c03500361284404876880cf09fc289405f80360e5c01a87690342143a01ac53900370e9c01a801b0326031202ac8c103a9012e05e853c808f0f242128408807f03a407280250e35001e00381d8806b00d400d8588806b006c09f4025804a0d8a015c7e10d8e191a012c309054214f200dc3a7007e006c28c818c80370e9c01f801b090214e4287401b874e00fc01280350902006c0338055008e00ac1e5845b02420fbc277846507e2113417882c102b603f2023c04f01760dd4387837107b602b418e84bf02ee06040bf86dd0372011a015c05500ce009401a801b007e12041d3805f06ea1c3c1ed802b015a014416f80a90096113c400807901fa1f3a02ac067004a00d400d803f09020e9c068870700d2015415e802b01d21c6a02ac4810da60b7c1ba870f079e0f6c1818054805700fc1d384810e0e0094037802a81771bc41ac835d05b202c41ed80ba81a30f2c22d81210ee20fc422684bf01fa06b42f4405f8de209d402f406f80d2065413a817506ea0dc41ed81d080cf009401a801b007e0e9c0d1848104ee019c01d8461063a12fc0d781ab0a2d019e24b82df0dea034202ac44f02ee12fa01fc3a7004a00fc1b48332807f00d402a803f0b65015602a84db053d015602a83731189015e20a84190cf5015601283a700a900961d380570f6a0094034806f084a019a037c05707a2062c1d387b5004a01a4248827500de0dd41ed88130fa6100a037c1750f69009624883d1074e00940e286df0805015e1d381470792121c21287070ec6015c0374147874e121c3838163009a015c216814682c70e9c0e9848703ae0dc40b181db07a606a20b1c3a700a20b2c0cb879b02c5076e383820306ea0e9c20882c90a7a1e3c26441d783a6121c38383a706b221840ba41d3890e0e9c01286df03a506a60d4833483a7074c2014057809e015a0a3c04f01ca0a1c29e836300220f4c150814683a30c7425f41c384b21bda0d8c7bf064906a611882e50a7a00e42e840578a2e039429e83630542015a0cbc49b0525064e243851482c717e41f381e703bd04060dd80b481a30eac24b82df038a0d8c1eb83ea819b040406680d08003173403e822303ae088c364800109a905160f58000825313dc1f9812900760ae2060c49508a502a61b183590196030202cc0c5002601641d6828309421ed4054852f03b602f414183ad009a066c0da835d04020d7c2a34059802603142158535025e0a2c2438058819f033c080402585021272009c0c5004a064c1e983d507a2004c05e80ed0351004e0e18163018a064c2638025074a0324009800704f60512009c3d507a6004a0b1c1c303ba0314215819307a20f541e984c7004a07c405f819700a2122c06d81b103a2103c101816283a30cbc03581d109a906c60fa87d5036107c61ea83d30969070e38980c4832f0a440cd4163832e058a0d4c04d008e070c0cd41a7835200220c9c025018a10ac0d3819303520ea4004419f84f219720c9c0c5004a0ea421581a700de067c01180070326058a0cfc42b034e003c0cf41a7861e0c4c204419f8f5605720cdc4c5049d064e0cb819b081500960628713004905c60b284610899009606281dd004a0f541e881a7017e153c0c9836306be01441698170832702fc0cf854e804b03142158763018a10ac0f881c103ba00940c9806e84031f541ae41f580721f420f8c0c5085607c4244810d08120d8c16383ea83e3077401280c5085601bc07480bd03260d8c0e1804705421c9a0b8c38f02e2035c1a741e7861a0c241a4419f83e21ee20c9c70506d501be0ae82030daa102a012c0c5085607741c681a70ec6076c0ee838d018a10ac037802303ce067c150801506c6122c05b840b071e064c17d82f3097d008e01180250819079e1ac835d017a0574150802480df0e34037847f07b6119c05b8724833f07741af80c508561034204848b033e05c405e87050faa092a0edc1c10ff5076600580090dc9074e1658330834f0f4c1ea86e482e71a4c34283450c4101be1c6810900de002c00480250f4e0d920aec40d033e1022086c30d06121022062c05d013b0e4c1198393066a0cc42a084cf09a601541f48431086e0a3c1b1815d018a) (ReplayFast.packedGroup 6 0x30a0cfc7cb0ea5065e0cf86c483171cdc19841878126033e2398008812311a41da4085811e087400f8091019e02120bcc01f00d301a43af417380fa22ea0a8c08f01a1053e0ff841703d1050e09981ff082e11d209ec13d04c208e41f284f8827b13f41c3859880d3088c2e68069077e1eb207ac76311360b2406e401180220b240cb40c9843a20cc36582cb027a03b407a84c7019104f62d2813c81eb1b2c165883301da032436a81bd037e03d209ec7ab065e050a019c08d0065017e003805e821b043400380130a41043600980ab8d3602ac35e4105899e229c26940c7875e1bea055c4e70d3d011e24b84990011006e1a080468027004c29d873d018e14ec009881f003605e4055842b087e0544269813d00c1031e29d8013103e006c1c1810d06821a22009c105018e004c00d80ab086e104c21f853b0d1619d43158651059e1d7c349863d01720c52063c01b015610ac082868c8027031c29d8471018e004c00d817902a1031e00d8179018e043434382cf029d031e00d8179018e054634384eb0cc5031e055842b087e031a00dc2cf02f2006c33b84e30d09006e00d840702a20c7c1564151803614ec3af401b8a76006c40f817902a20d1430c4151863e14ec00d881f029f138c0b9413d81a207b438c84c904d21752082c1050a761d7c00d41058a7602ac215843f08e2031a00dc179087e0b3c00d869709c61ac200dc0ab08560b3c0bc801b0d32138c35c401b859e05440c3853b087e02ac21b842b027a006c32f810503161932082c0ab086e0e0c0868655067a0c5200dc0ab086e17f421582cf087e068c082810d0036053a0d1c179015610dc13c82d509c618b20c3c53b087e02ac21b842b027a188c31b83ff0c720e0c0868641067a18f20a8c2cf02f2054432584e30c7d05462b585610b0614ec21f80ab086e10ac167813d0bfa054431281870ede094441b4151859e05e40558437082602e431684e30c6902e62b780b90ab215ac2c1813307fa045c0a882d110b504f633d863b0c52193c33e8685022e07fc09982790f6204f42b584550ac21e4c27d4179815610ac29d81790189050638c837d028221d2086c53b021a1c620c5c4e50cbd01ae0358110830f18dc32b85ef0c4905f615a83f4821f0e841d180088093012406d810f071105a62418485001101460278050827b1dbc3ab82d4827706d412641398b0a1e92095c50f0a221f6c0768008824b0bdc194411f84f616c2086c75d0a760e1422c410985060a04004407780ee0442082c6b90cbe18d41ff867281f705b41a640dd866e037419840f58f561044451820281770be417d8324806b20b4216847f006a041405d845f063612fa05dc0350a7e041421683d1027602ec230811f085a03d408283d1027604e405d83db095a11fc204879701f604e408440b181620d8205dc47f097e0ef41dc8319001202ec1e88124820b12e42578105077606b4216847f07a2112c086859b0011041623f83d1085a102c0d7847f07a2041401e81ad0272112c176810987360f0a082c1af085a11fc1e88039020a04242254105835a10b41e8812a806b10b41e88035035a0414095c7630011041623f842d07a20414205411f851e1a82082c035035a06bc216813908fe0f44082844b09760ba4084410587b612c407d839b078900d6216847f006a1b0c25e82f509860c6408f8009020a118423f83d108a604260848840820b10b423f84c3063212f422a845b0d62117408f80090d0a1184082865f07a21104205841f0a8a171c2cb85830ef61a4c1bd81690d41047e1e8813a806b00d42d741098c120b8a01ac51907a21b0c23f842d006a099c1c086ee820b04f421680f587a221ea065c2f701ae0e2a049c3b1075e0022041c287001101460288290802714ec0094055864a0c9c17c85908027097c27e808300aa001c1b980128107097c27d84fd05f6020c0da800d0126166401e83e100c6061a049c03701aa001202ac25f09f613f417d8083036a03d40be83e5007a015406a81050009020e0da825f09f613f438b832d08ee032c460811f06b500260048858810311ac3714027834a02040d1802681031c8404986a90cba1b1413c812d0c9206a40d180810ada078c043852101a21292040c6490c3e197413c85790fba138c27082510d3e1af404180808127010c09540838c860ea408440818106062c2e5816b069e020404980d083170c3c161412b886e02b2041c331066e0ea41d284570b420b3406d40278d6e187c32e86c50c6604cc0958649044e020c26a856f082610c42ac86830d5e009c0a8412b8d6e197431981330d52187c07c8205025a04aa0b1c18b065104ae36282790a420bfc0b181e1036a15b43a987ed0af2173c14c825102550576388815c83530bfc36241a38c3e1c4c0aec8550d51022e35085210e1e0f4423f81708043023404581a70041037619780eb02b901a6111806900fa0372067c223036615a441280df019d065e1e48565104504de01680d707ae0bdc14e81370079064e26e865f000e194a0c6c3a90661062e17b832682ff1c4c21584d902fe1cac355417f89b205fc3a1885c82ff21c411184d90e861882095c1b5001a01e40958329064e001417b817b806e0e2a0bac34b0ced04ae09581b8824b210423f82e30895011e156868880471cfc011811f109a10ac1e48301036e))) (q (q (ReplayFast.packedGroup 6 0x7e008821d001e06cc03e817300a617ca008c01102f218cc32e86b702660284362800f0d5e192402080b90d050046215865d0c66028426a819703f6088c324800f0d5e004435b80a10d8a043417f83d101e9004605482d4801f016c007843107921d8c04180dd05921832007c05b0182028435080c9002210c41e487630046007c388803301ba069c00780cd0251016e060863308621c4434180a10d8a1adc20e80cf00b61354324821d0cba083427186bd0d3e0f2c22d812100ba085c01980e10011033e30f843102b9030621887110d521a0c02187f4814314d43a180a108f6123424780090126144c07b8283034a1cac2098437027102863a186b70a6a1a0c01f86a90a2a031c288810f012601340ca865d08c610dc2188633020e1abc05c86490ebe1fd200ac3d111360b8406780c10029022e1c3833880430084350406587b2022a022c10d014218b4088863f0416042c34b811700261a7c032853509021d6428884df034a1f6c095827f060a194c0c180450856157c34c86d701f10446032853502221cf43294111823a0694088869900261a7c0328535007e1a54050862d02321d7c30c411d825e019208cc26f04a90446009817f0d3d028605080430c3102860ba80a10d29042e3a0810b0a6a0002085c50300cb019435040e784fe14441898451026a03ac073810a80cb132c03241038a821cf200bc60704ae005a07cc13305aa1ec41398167000103ce07982b5035903ce0d688690351036601d817a819f124c2294083899e15043958026809b0a1404140258a6e0094198404b809602f40268537004a0632025c04b01b20b841eb88670e1e059446481890f31031604d8328816302f4026888b0492066c0588270816b029405181530451013e36186b107f61ae2025c0bd00961f2c16087d31115012e02587cb01da03ac05a80c510cd012e3e5804f009603b405a80bd0361031605e824911160b6415b80b1007902b605f83608153053c2b5406980d2068a006c00d066d025626c819281170b9c0b680f280d31f94275869e80cb004c34e405f8a7201943ed848d019d014e08181e480631aac000882e805f1c3c0884001800202840174001800200bc21b805309a90006009852100261a8401780690d56017c193806d011619cc11682d905c2000431080f9012a00c43254095805e14ac0a3865e8063088401840018026000410b807304d60f6c01e81af0231022e017808b00861882045c05f03a20c9c32f802f040a0254036805f00d2004c36286ab0e42152432588650f5e09641b0815b05c2158444d8577093e1572037c45b0796134202fc007005e10dc037805e8063001c018802e80df001c00c806f005e0da4056406f800e14ac0174019800e01bc00c84a9005d0066003882d06d201bc0038019111101be003865f01161ae4054806f0d8a0db41b9832106f206e408e81db02be03140938123098e0f34361863503a60e544488273017e222a054c00702960774017406f89da001c03783cb0a4101be003808b00de1b0c054864b09de0762037c007005e01bc06240a9800e13b40458259025a1a4c06286c30f6e0cfc355836f000e022c35c865f01520c0431a8115083603c2096c00701161ae432f837506d201bc180812d0d0a00bc31a81150d861074078408b800e0f240f386c303be1aac212815f067e022c34941df800e0da434981e703be1b0a0f3c007005e0f2421a806f00bd077e003834280df1c3c1ba806e83bb10d40a541db83720cb41fb41d9851e1c3c3e141b9800e0db41b986ab0d2606e41e4805d107d074e003826683730e640afc00706e61a4c1b686ab0a5a00bc41f4151885a052a058c0d701a602c4170806a828701cc19440e1890a11340af87d680ff1a8402c8090805f007c0a1807f03b21a4c01780c902a215a441987e901c101a6009812c805f074c00f807f03b21a4c0348143112200bc21585e709b606e435f402f803e01fc0ec869300d2192c31a865f0d0a1ae420e81db0d62045c01741db828613b400f807f03b21a4c0348891021a1a8422d83cb033e0a9426841d98d0a050c425407f8d0a18840a1807e837b0cc419b80eb0379050e0098713013900be12c814f005e155c2c5814305a21fda0ebc0130d410756039832683a7004c362407180e201aa072c32701ca0ca2066c0cd00e6028a0e8c1bb0fda07bc43687af017e030c1b085ab001218142ae41cf86620cdc1cf82628023109c008403587ba132c4068415006a1ae20e2c1c501b60d741b0830b0011071605e86ec838721940a4410f8a1e14441408092819f043c06741bf839e072c3b941bd852a098c15d8328813b00fc04e86a083730f4444d41398cba1adc319813907fd061e0d082b282df0e7439485c5066103fe1ce853901fe0cc2072c2f70ba90346193832502de03440728330825f14d409780c7030d06de01c831b05ee0f020d6c21d04320182056c4370e42010c05640e3829612ea032c53900431f6c087850e801f0b241658020801b003c071800c801f0194071800e80f31fcc03c41ab853a0c920d4c25701a1069600981a38ce2024400387e4810b032404240b9884602e20a3c1fd028d047e29481c28117022c0484111800e1f02061c1bb023d01e603c8110816702cc088407380e6044205fc0bf0221018e0318110801f003c061400d801a) (ReplayFast.packedGroup 6 0x192432e801b004601c2007c003000e16bc0098091002a096c2e1825d05b2019400780ac802b004c00380910f960054061801b004601ac06981490a4e08d413e80328047001c048801304ae006e37a82b705be07ca00ac0030c921b041288013000e02443e581970cba005400d806500b6035c22d86af003e0454078841f0d05007e0038091056e0f640ce84d68037006c00380910f9601ac04381e30ada15e414c809909d2187a00dc0030d82001c04887cb0dee07242af85610dae15dc0f08161052e0a640988087029a03bc04b86330c3e02940518155003e01aa00ac0030c921b04128806d01a6052437b8527046a11341e883cb00ae1ada009c003000e02443e5847b00260b6416f8443088e10ec127824d1026061c02e82510b8600242d7804b01be09f4015835d01ae009c162801500d601b40538017800e000400c864b0d6200d437b4015800600ac00385af012211e41918131002e136400c8015009d005e00186c10d220d1c05a861e80270d8c00380910f960174127816b0a6d0046003809105c21c941b0800f0017002c278400f80061b04147870f0fd5002e18983d702ca23240c4824b0f320684005400d80061a8404881bb02a20f5c035854301aa0f6c25d40058d8a00041c1882a8007000c0d284df001d000e08680130006001402c84dd0041001600d800500221524023800d002e02cc01d40178fd200dc01c83d7056a0a7414d81bd101e0cdc198821700f61e340c5808d06260eca006c0470a92006c002800d007a058c00b802300771f2c222889a80471524023800d007a058c00b82b105ae0c9435183e500c2008200bc0630fda0f5c16b826c801b011c2a4800502ca00341928327007e131c3e5829d119100360028047001a09840b2803b0022005c44584c70f96232436e813705420e2c19b8331039e03141db84d2802f0014023800d04c2096c0b2803b0a92004411d87ed0ea6008c00b400d82ca091c12584c70f96232436e82a10019011e00d8005087a0dfc12583db006e087c02a401b800a00441c8801b02ca011c010804d098e1f2c02880bb007a1fa415a829b037a01ec19383e500c31374001405188961b3416b8176809b00141c880110fda13241e8804d03aa0342026c005009a092400d816501ae00f417b8329003600141c88165009a092406b803d05ee13241e887ed00f201cc030404d803600141c887ed02ca02cc031803d024a00141c887ed00c60c9a023c16b02ca012c13b870f00120c2c2d580ad048a1fb200dc0050722006c01184c703f21f2a011c7ed017e093a00dc0050722006c011803f8fda018c12740238046131c3e581ab08a5008e00d8005043e008c1ed8391031e11342e1875d098e0f5c031814880370c9c00d802385f60bb4227401b800a0c9c10f803d02e2001401e823d0722004426383d707960f1c193801780460e2a002c0050482152426487ed0ea6018c07240058a92001400b801100361fb41eb823f0c86011c229829d05420b7419287e906520cc419b81bf02120ecc1db809b09a5006e3e5889b00361124126803f027a1d7427a82eb064900fe3e5889b003611241268005002e00fc0fa828101260b8c198401b9136067c026801b0a1603942be83348037013400d810e809b006c44d87cb0022014401f843907ca013400480e9085201dc15783e3046a113a026c19901b608e4227403f802201440cf87cb000a005c011804d0c8600fa026c7cb002201cc0ea806b01b203a401380fc8047008c0ea872f0285006e0088643008d00160da87ed0022152438287c700f201ac074801b008e01340b282350009013609d844f0dd6170a023c047060d006e224813b0b860bb4175832a802f1524025800700220a44183801706c20b8444d81d507a2004406840178e1e13c444d804907a200b440b8353032100460dd801b0022012c00b87ed10da02fc06180258e62002200bc0130376006c264804d002e087410c802503860392012c01704320044026821d0376006c264827b004a2194072404d802e06ec00d84c9079203ca00bc52b0376004400d84c909aa134c0a2832506521fa4387804d054610042fa830f002e20cc08d81ca809b006c008804b10fa0cc413d8100804f035c13840118022075a00fc3d90099004613f801f0021006e29580130006009c042801a80cf0694337400180021b0a02dc3d908f901161e6817c80430114010869f00b60e0c332405d834203b4189800880b7207407f80458d2a0114418402180421f92029c697000e1ac2026c1c10225010e01484f90a120c9a014c471008609a404583e5030201340148053091e024c3814053863a1302026c3e50302022c238804304d2014c026802980521bf2029c08b0422014c00485fb0519014e18e87a280871d6c3a840418c5a001c31a402189da1a8434d85390902008201fc00907660cd414a8457064e0ca406580da806700cc2274027807e136400040238a82041200fc5350e59004629a80e700cd003e0098003814201fc05080110046000c04e80268007007c3548541000618cc00786af0046040c121864900221adc03082a9036e216c2ea85870ace17c40f7867080670b7c00440238e261aa400fc01110aa187a008c0430022207c00f80330376008a019c0a10a821472011c011043a20cc365808f104a0c3c0fb80ed0405)) (q (ReplayFast.packedGroup 5 0x5c00280130a6202043dd80c707ca0e140c28181063a011426082bd091e024c00488a30e05005e00283c90022004c2988311005d004e23580048023004c00a882b002a13940084013802e20a42718012802f004c00a88848027001423580250069001600280150a62010c38c400f804a117427f80190eb9001600a803109c600140128327064a2184007400589da001427184ed000a009401680230036004c012816b0066117400b87608027005427080128033005c0108019004e05a201bc53302dd00ce0b48714805f10942c9402d90de00ca015c4f909fa0624019802f05de082200cc02b00320c5c016401980320f5c22540298a62020401487ba806b13fc3c8875c8037008c00d8008801f00cc2538020801b0004270800e8007000c19e800c80430d84010403386b20082017c35d004100b605f8020805702dc0104027817a0082012c3730041008e1d48020803f0e4c010401d86da008200dc3a5004100661708020802f0b6401040158a7e0502009c29f001d004615f80668007000c353400f80061aea006c0030d01002e001868e800f002c05580070a41002e001800b0042137436080690d42017c41380ae8017001c048800b017a00343e580bf02da0f64007845307be016c1f682df03e60a42007c0070122002c05e8168801b001c048800b017a02dc170800d06b205a41eb84f10a0900360038091001602dc1aa83db0039002e0038091001a0b84392801106c21364000802f0e4a0b84005400d800e02443e5800d0092092412680fb02ca071401280ed01d20d8c219806a801b000c00980070122003412d85c304ba0b6403280ad005a0a3c17980750a860f44071400d8006001c0488013001e13642d7800104a2192c006806500b6006c06b845b012a007c3588115006a03c2006c003000e0244009800f03ea16bc00687cb002a1ebc28d80170186002407680eb0161005e001851b0f5e001c26c864b000209443e58351012a005c01e80d300d6021c075800902d6093c13981e30ad613cc2b0859f038e073408a803500de014a00bc003012a146c00384d90c9600043e5835102ca222c0c0818503121134139860504060f441e5814b0d721ac41ca80350082047c0ab815900da08ac04f806a802b000c003800f09b2192c04880130b5e003400082510f96009c0168019002e059444586b100da113c139803500d60b7c26680870e3a165400486d70186058404a400d800e003c26c80011126001c00784d90002004c048835104b6170c12e82d900ca084c10a8207015a0104310865f051e0bcc03a80890019003e0018013000e02443e586c1001e085410782070c3e) (ReplayFast.packedGroup 2 0xe0024002800b0002000a004c005027e000601b80050012002c000800280130004002813e800300340048000801b0034004c4e3001100360028356801314fc00e801f0055001600a800500520024000800d09ca019a006c00d00120004271800e801b0034004c0150022)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h96 h100 h105 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1379,Z2623,Z3994⟩,⟨Z468,Z1575,(R u120 Z2834 120),(R Z4110 u100 100)⟩,⟨(R Z789 u96 96),(R u7 Z1977 7),(R Z3210 u122 122),(R Z789 u96 96)⟩,⟨(R u70 Z1097 70),Z2369,Z3775,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1416,Z2662,Z4031⟩,⟨Z574,(R u65 Z1679 65),(R u120 Z2886 120),Z4139⟩,⟨Z882,(R (R Z2142 u41 41) u58 58),Z3270,Z882⟩,⟨(R u71 Z1156 71),Z2416,Z3875,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1466,Z2736,Z4055⟩,⟨(R Z627 u69 69),(R Z1745 u100 100),(R u120 Z2909 120),Z4165⟩,⟨Z937,(R u44 Z2236 44),(R u120 Z3307 120),Z937⟩,⟨(R u121 Z1260 121),(R Z2482 u108 108),Z3922,(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z396 65),Z1516,(R u120 Z2783 120),(R Z4078 u100 100)⟩,⟨(R u71 Z721 71),Z1895,(R u61 (R u57 Z3116 57) 61),(R u71 Z721 71)⟩,⟨Z1035,(R (R Z2327 u105 105) u125 125),Z3564,Z1035⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z2563 u49 49) u58 58),Z3958,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1384,(R Z2641 u123 123),Z4004⟩,⟨Z503,(R Z1581 u96 96),(R u120 Z2838 120),Z4115⟩,⟨(R u65 Z828 65),(R u71 Z1997 71),Z3246,(R u65 Z828 65)⟩,⟨(R u70 Z1103 70),Z2377,Z3784,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1423 u96 96),Z2677,(R Z4036 u100 100)⟩,⟨(R Z578 u108 108),Z1693,(R u120 Z2896 120),Z4145⟩,⟨Z892,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u32 Z3277 32),Z892⟩,⟨(R Z1186 u56 56),(R u107 Z2421 107),Z3883,(R Z1186 u56 56)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1477 u125 125),Z2745,Z4061⟩,⟨(R u70 Z667 70),(R u107 Z1786 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z667 70)⟩,⟨Z947,(R u44 Z2240 44),Z3335,Z947⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 Z2516 121),Z3929,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1528 u96 96),Z2788,Z4083⟩,⟨(R u71 Z729 71),(R u70 Z1935 70),(R u61 (R u57 Z3123 57) 61),(R u71 Z729 71)⟩,⟨Z1043,Z2356,Z3572,Z1043⟩,⟨Z1349,Z2573,Z3968,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1390,(R Z2646 u123 123),Z4012⟩,⟨(R u107 Z516 107),(R Z1585 u96 96),Z2843,Z4121⟩,⟨(R u65 Z837 65),(R u71 Z2003 71),(R (R Z3259 u123 123) u125 125),(R u65 Z837 65)⟩,⟨(R u71 Z1139 71),Z2382,Z3823,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1449 u25 25),(R u120 Z2684 120),Z4045⟩,⟨Z610,Z1724,(R u120 Z2901 120),Z4152⟩,⟨Z898,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z3292 120),Z898⟩,⟨(R Z1210 u96 96),(R u107 Z2427 107),Z3902,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 Z313 71),Z1481,(R Z2751 u125 125),Z4066⟩,⟨(R u70 Z674 70),Z1803,(R (R Z3100 u122 122) u123 123),(R u70 Z674 70)⟩,⟨Z975,Z2276,Z3384,Z975⟩,⟨Z1307,(R u121 Z2525 121),Z3938,Z1307⟩⟩,⟨⟨Z450,(R Z1533 u96 96),(R u120 Z2793 120),Z4088⟩,⟨(R u32 Z745 32),(R u70 Z1944 70),(R Z3184 u58 58),(R u32 Z745 32)⟩,⟨(R Z1053 u69 69),Z2360,Z3579,(R Z1053 u69 69)⟩,⟨Z1360,(R Z2589 u122 122),Z3976,Z1360⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1405,Z2655,Z4023⟩,⟨(R u44 Z540 44),(R u32 Z1610 32),Z2847,Z4134⟩,⟨Z872,(R u120 Z2045 120),Z3264,Z872⟩,⟨(R u71 Z1150 71),Z2412,Z3860,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1459,(R Z2697 u100 100),Z4049⟩,⟨Z618,(R Z1741 u100 100),(R u120 Z2905 120),Z4157⟩,⟨Z928,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z3298 120),Z928⟩,⟨(R u121 Z1252 121),Z2469,Z3910,(R u121 Z1252 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1494 32),Z2770,Z4072⟩,⟨Z686,Z1886,(R u61 (R u57 Z3106 57) 61),Z686⟩,⟨Z1000,(R (R Z2323 u105 105) u125 125),Z3512,Z1000⟩,⟨(R Z1319 u122 122),(R u121 Z2532 121),Z3948,(R Z1319 u122 122)⟩⟩,⟨⟨Z457,(R u32 Z1541 32),Z2804,(R Z4105 u100 100)⟩,⟨(R u32 Z758 32),(R u70 Z1950 70),(R (R Z3205 u122 122) u125 125),(R u32 Z758 32)⟩,⟨(R u70 Z1089 70),Z2365,Z3616,(R u70 Z1089 70)⟩,⟨(R Z1374 u123 123),(R (R Z2615 u49 49) u59 59),Z3984,(R Z1374 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1380 32),Z2624,Z3998⟩,⟨Z469,Z1576,(R u120 Z2835 120),(R Z4111 u100 100)⟩,⟨(R u65 Z821 65),(R u71 Z1991 71),Z3211,(R u65 Z821 65)⟩,⟨(R u70 Z1099 70),Z2371,Z3776,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1417,Z2663,Z4032⟩,⟨(R Z575 u108 108),(R u65 Z1682 65),(R u120 Z2887 120),Z4141⟩,⟨Z884,Z2161,(R u32 Z3271 32),Z884⟩,⟨Z1158,Z2418,Z3876,Z1158⟩⟩,⟨⟨(R u71 Z302 71),Z1468,Z2738,Z4057⟩,⟨(R Z628 u69 69),Z1746,(R u120 Z2910 120),Z4166⟩,⟨Z939,(R u44 Z2237 44),(R Z3313 u96 96),Z939⟩,⟨(R u121 Z1261 121),(R Z2483 u108 108),Z3924,(R u121 Z1261 121)⟩⟩,⟨⟨(R u65 Z399 65),Z1517,Z2784,Z4079⟩,⟨(R u71 Z723 71),(R Z1900 u69 69),(R u61 (R u57 Z3117 57) 61),(R u71 Z723 71)⟩,⟨Z1037,(R (R Z2328 u105 105) u125 125),Z3566,Z1037⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2565 u49 49) u58 58),Z3962,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1386 32),(R Z2642 u123 123),Z4005⟩,⟨(R u107 Z504 107),(R Z1582 u96 96),(R u120 Z2839 120),Z4116⟩,⟨(R u65 Z830 65),(R u71 Z1999 71),Z3247,(R u65 Z830 65)⟩,⟨Z1105,Z2379,Z3786,Z1105⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1424 u96 96),(R u120 Z2678 120),Z4037⟩,⟨(R Z579 u108 108),Z1705,(R u120 Z2897 120),Z4146⟩,⟨Z894,(R (R Z2168 u105 105) u122 122),(R u32 Z3280 32),Z894⟩,⟨(R u120 Z1193 120),Z2422,Z3897,(R u120 Z1193 120)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1478 u125 125),(R Z2747 u125 125),Z4062⟩,⟨(R u70 Z668 70),(R u107 Z1789 107),Z3052,(R u70 Z668 70)⟩,⟨Z951,(R u44 Z2241 44),Z3339,Z951⟩,⟨(R (R Z1293 u25 25) u58 58),(R u121 Z2519 121),Z3930,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z417 u105 105),(R Z1529 u96 96),(R u120 Z2790 120),Z4084⟩,⟨(R u71 Z730 71),(R u70 Z1938 70),(R u61 (R u57 Z3124 57) 61),(R u71 Z730 71)⟩,⟨Z1045,Z2357,Z3574,Z1045⟩,⟨Z1350,Z2579,Z3969,Z1350⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1393 32),Z2647,Z4014⟩,⟨Z521,Z1586,Z2844,Z4122⟩,⟨Z840,(R u71 Z2004 71),(R (R Z3260 u123 123) u125 125),Z840⟩,⟨(R u71 Z1142 71),(R u107 Z2409 107),Z3830,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z274 70),Z1455,(R u120 Z2686 120),Z4046⟩,⟨Z612,Z1725,(R u120 Z2902 120),Z4153⟩,⟨Z907,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3293,Z907⟩,⟨(R u121 Z1246 121),Z2432,Z3904,(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1482 32),(R Z2752 u125 125),Z4068⟩,⟨(R u70 Z676 70),Z1880,(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z676 70)⟩,⟨Z985,Z2304,Z3446,Z985⟩,⟨Z1312,(R u121 Z2528 121),Z3942,Z1312⟩⟩,⟨⟨Z451,Z1534,(R u120 Z2794 120),Z4089⟩,⟨(R u32 Z749 32),(R u70 Z1946 70),Z3198,(R u32 Z749 32)⟩,⟨(R Z1055 u69 69),Z2361,Z3591,(R Z1055 u69 69)⟩,⟨(R Z1370 u123 123),(R Z2591 u122 122),Z3978,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1410,Z2656,Z4024⟩,⟨Z556,(R u65 Z1670 65),Z2849,Z4135⟩,⟨Z876,(R u120 Z2051 120),Z3265,Z876⟩,⟨(R u71 Z1152 71),(R u107 Z2413 107),Z3861,(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1460,Z2729,(R Z4051 u100 100)⟩,⟨Z619,(R Z1742 u100 100),(R u120 Z2906 120),Z4159⟩,⟨Z931,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z3301 120),Z931⟩,⟨(R u121 Z1255 121),Z2471,Z3912,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1512,(R u120 Z2780 120),Z4074⟩,⟨(R u71 Z714 71),Z1889,(R u61 (R u57 Z3110 57) 61),(R u71 Z714 71)⟩,⟨Z1004,(R Z2324 u105 105),Z3515,Z1004⟩,⟨(R Z1320 u122 122),Z2537,Z3950,(R Z1320 u122 122)⟩⟩,⟨⟨Z460,Z1571,Z2806,(R Z4106 u100 100)⟩,⟨Z769,(R u70 Z1951 70),(R (R Z3206 u122 122) u125 125),Z769⟩,⟨(R u70 Z1091 70),Z2366,Z3619,(R u70 Z1091 70)⟩,⟨Z1375,(R (R Z2616 u49 49) u59 59),Z3986,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z1381 32),Z2626,Z4000⟩,⟨Z472,Z1578,(R u120 Z2836 120),(R Z4112 u100 100)⟩,⟨(R u65 Z824 65),(R u71 Z1993 71),(R Z3236 u59 59),(R u65 Z824 65)⟩,⟨(R u70 Z1100 70),Z2372,Z3780,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1421,(R u120 Z2674 120),Z4033⟩,⟨(R Z576 u108 108),(R u65 Z1685 65),(R u120 Z2890 120),Z4142⟩,⟨Z886,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u32 Z3274 32),Z886⟩,⟨(R u32 Z1168 32),(R u107 Z2419 107),Z3880,(R u32 Z1168 32)⟩⟩,⟨⟨(R u71 Z303 71),Z1471,Z2739,Z4058⟩,⟨(R u70 Z661 70),(R u107 Z1783 107),(R u120 Z2911 120),Z4167⟩,⟨Z942,(R u44 Z2238 44),Z3320,Z942⟩,⟨Z1263,(R Z2486 u108 108),Z3926,Z1263⟩⟩,⟨⟨(R u65 Z405 65),Z1525,Z2785,Z4081⟩,⟨(R u71 Z726 71),(R Z1901 u69 69),(R u61 (R u57 Z3118 57) 61),(R u71 Z726 71)⟩,⟨Z1039,Z2329,Z3568,Z1039⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z2567 u58 58),Z3964,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1387 32),(R Z2644 u123 123),Z4006⟩,⟨(R u107 Z507 107),(R Z1583 u96 96),(R u120 Z2840 120),Z4117⟩,⟨(R u65 Z832 65),(R u71 Z2000 71),Z3257,(R u65 Z832 65)⟩,⟨(R u7 Z1116 7),Z2380,Z3789,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1427 u96 96),(R u120 Z2680 120),Z4039⟩,⟨(R Z602 u5 5),Z1707,(R u120 Z2899 120),Z4148⟩,⟨Z895,(R (R Z2169 u108 108) u122 122),(R u32 Z3283 32),Z895⟩,⟨(R u120 Z1196 120),Z2424,Z3898,(R u120 Z1196 120)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1479 u125 125),(R Z2748 u125 125),Z4063⟩,⟨(R u70 Z670 70),(R Z1795 u100 100),(R (R Z3074 u58 58) u59 59),(R u70 Z670 70)⟩,⟨Z958,(R u44 Z2242 44),Z3341,Z958⟩,⟨(R Z1295 u58 58),(R u121 Z2522 121),Z3934,(R Z1295 u58 58)⟩⟩,⟨⟨Z421,(R Z1530 u96 96),(R u120 Z2791 120),Z4085⟩,⟨(R u71 Z732 71),(R u70 Z1940 70),Z3158,(R u71 Z732 71)⟩,⟨Z1048,Z2358,Z3575,Z1048⟩,⟨Z1351,Z2583,Z3970,Z1351⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1394 32),Z2649,(R Z4020 u100 100)⟩,⟨Z527,(R u32 Z1589 32),Z2845,Z4132⟩,⟨Z845,Z2005,(R Z3261 u125 125),Z845⟩,⟨(R u71 Z1144 71),Z2410,Z3858,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z275 70),Z1456,Z2688,Z4047⟩,⟨Z613,Z1727,(R u120 Z2903 120),Z4155⟩,⟨Z916,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z3295 120),Z916⟩,⟨(R u121 Z1249 121),Z2463,Z3906,(R u121 Z1249 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1485 32),Z2753,Z4069⟩,⟨(R u70 Z677 70),Z1881,(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 Z677 70)⟩,⟨Z991,Z2306,Z3508,Z991⟩,⟨(R Z1317 u122 122),(R u121 Z2529 121),Z3944,(R Z1317 u122 122)⟩⟩,⟨⟨Z453,(R u32 Z1535 32),Z2796,(R Z4102 u100 100)⟩,⟨(R u32 Z751 32),(R u70 Z1947 70),Z3200,(R u32 Z751 32)⟩,⟨Z1057,Z2362,Z3614,Z1057⟩,⟨(R Z1371 u123 123),(R Z2592 u122 122),Z3980,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1411,Z2657,Z4029⟩,⟨Z559,(R u65 Z1673 65),Z2850,Z4137⟩,⟨Z878,(R Z2059 u100 100),Z3267,Z878⟩,⟨(R u71 Z1153 71),(R u107 Z2414 107),Z3862,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1462,Z2730,Z4052⟩,⟨Z622,(R Z1743 u100 100),(R u120 Z2907 120),Z4160⟩,⟨Z933,(R u44 Z2234 44),Z3302,Z933⟩,⟨(R u121 Z1257 121),Z2475,(R Z3916 u100 100),(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1513,(R u120 Z2781 120),Z4075⟩,⟨(R u71 Z717 71),Z1890,(R u61 (R u57 Z3111 57) 61),(R u71 Z717 71)⟩,⟨Z1032,(R (R Z2325 u105 105) u125 125),Z3548,Z1032⟩,⟨(R Z1321 u122 122),Z2541,Z3952,(R Z1321 u122 122)⟩⟩,⟨⟨Z463,Z1572,Z2817,(R Z4107 u100 100)⟩,⟨Z772,Z1952,(R (R Z3207 u122 122) u125 125),Z772⟩,⟨(R u70 Z1093 70),Z2367,Z3620,(R u70 Z1093 70)⟩,⟨(R u32 Z1376 32),(R (R Z2618 u49 49) u59 59),Z3988,(R u32 Z1376 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1382 32),Z2632,Z4002⟩,⟨Z474,Z1579,(R u120 Z2837 120),Z4114⟩,⟨(R u65 Z826 65),(R u71 Z1994 71),Z3245,(R u65 Z826 65)⟩,⟨(R u70 Z1102 70),Z2374,Z3783,(R u70 Z1102 70)⟩⟩,⟨⟨Z161,(R Z1422 u96 96),Z2675,Z4034⟩,⟨(R Z577 u108 108),(R Z1687 u105 105),(R u120 Z2892 120),Z4144⟩,⟨Z889,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3276,Z889⟩,⟨(R u32 Z1174 32),(R u107 Z2420 107),Z3881,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1476 u125 125),Z2742,Z4060⟩,⟨(R u70 Z664 70),Z1784,(R u121 Z2943 121),(R u70 Z664 70)⟩,⟨Z945,(R u44 Z2239 44),Z3333,Z945⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2487 u108 108),Z3928,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z408 65),Z1526,Z2787,Z4082⟩,⟨(R u71 Z727 71),(R u6 Z1925 6),(R u61 (R u57 Z3122 57) 61),(R u71 Z727 71)⟩,⟨Z1041,Z2341,Z3570,Z1041⟩,⟨(R Z1347 u59 59),Z2570,Z3966,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1388 32),(R Z2645 u123 123),Z4010⟩,⟨(R u107 Z510 107),(R Z1584 u96 96),(R u120 Z2841 120),Z4120⟩,⟨(R u65 Z835 65),(R u71 Z2002 71),(R (R Z3258 u123 123) u125 125),(R u65 Z835 65)⟩,⟨(R u7 Z1118 7),Z2381,Z3792,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1428,Z2682,Z4043⟩,⟨Z609,Z1710,(R u120 Z2900 120),Z4151⟩,⟨Z897,(R u107 Z2214 107),Z3291,Z897⟩,⟨(R u120 Z1202 120),(R u107 Z2425 107),Z3901,(R u120 Z1202 120)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1480 u125 125),(R Z2750 u125 125),(R Z4065 u100 100)⟩,⟨(R u70 Z673 70),(R u44 Z1801 44),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 Z673 70)⟩,⟨Z973,(R u44 Z2243 44),Z3373,Z973⟩,⟨Z1296,(R u121 Z2523 121),Z3936,Z1296⟩⟩,⟨⟨Z437,(R Z1531 u96 96),(R u120 Z2792 120),Z4087⟩,⟨Z739,(R u70 Z1941 70),(R u61 Z3167 61),Z739⟩,⟨(R Z1051 u69 69),Z2359,Z3577,(R Z1051 u69 69)⟩,⟨Z1354,(R Z2588 u122 122),Z3974,Z1354⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1404,Z2651,Z4021⟩,⟨(R u44 Z534 44),(R u32 Z1609 32),Z2846,Z4133⟩,⟨Z860,(R u120 Z2040 120),(R (R Z3263 u123 123) u125 125),Z860⟩,⟨(R u71 Z1148 71),Z2411,Z3859,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1457,(R u120 Z2691 120),Z4048⟩,⟨Z616,Z1736,(R u120 Z2904 120),Z4156⟩,⟨Z925,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3296,Z925⟩,⟨(R u121 Z1251 121),Z2464,Z3908,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1488,Z2758,Z4070⟩,⟨(R u70 Z679 70),Z1884,(R (R Z3104 u108 108) u122 122),(R u70 Z679 70)⟩,⟨Z999,Z2317,Z3509,Z999⟩,⟨(R Z1318 u122 122),(R u121 Z2531 121),Z3946,(R Z1318 u122 122)⟩⟩,⟨⟨Z454,(R u32 Z1538 32),Z2797,(R Z4104 u100 100)⟩,⟨(R u32 Z755 32),(R u70 Z1949 70),Z3204,(R u32 Z755 32)⟩,⟨(R u70 Z1086 70),Z2363,Z3615,(R u70 Z1086 70)⟩,⟨(R Z1372 u123 123),(R Z2593 u122 122),Z3982,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1415,Z2661,Z4030⟩,⟨Z561,(R u65 Z1676 65),Z2858,Z4138⟩,⟨Z880,Z2117,(R u32 Z3268 32),Z880⟩,⟨(R u71 Z1155 71),(R u107 Z2415 107),Z3864,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1465,Z2733,Z4054⟩,⟨Z625,Z1744,(R u120 Z2908 120),Z4161⟩,⟨Z935,(R u44 Z2235 44),(R u120 Z3304 120),Z935⟩,⟨(R u121 Z1258 121),Z2477,Z3918,(R u121 Z1258 121)⟩⟩,⟨⟨Z368,Z1514,(R u120 Z2782 120),Z4076⟩,⟨(R u71 Z720 71),Z1892,(R u61 (R u57 Z3112 57) 61),(R u71 Z720 71)⟩,⟨Z1034,(R Z2326 u125 125),Z3563,Z1034⟩,⟨Z1322,(R (R Z2562 u49 49) u58 58),(R Z3956 u100 100),Z1322⟩⟩,⟨⟨Z466,Z1573,(R u120 Z2833 120),(R Z4108 u100 100)⟩,⟨(R Z786 u96 96),Z1958,(R (R Z3209 u122 122) u125 125),(R Z786 u96 96)⟩,⟨(R u70 Z1095 70),Z2368,Z3708,(R u70 Z1095 70)⟩,⟨Z1377,(R Z2619 u59 59),(R Z3992 u100 100),Z1377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
