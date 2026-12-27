import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293453) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 15301640209) (lf 31339370061863) (lf 31339370061863)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 647175) (lf 3440961) (lf 647175) (lf 647175)) (node (lf 3288719399) (lf 128657088397396) (lf 3288719399) (lf 3288719399)) (lf 5436465227) (lf 62129722712109)) (node (node (lf 18143619768329) (lf 3424615) (lf 18143619768329) (lf 18143619768329)) (lf 16711622809) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 1441185969646010400) (lf 69825364418591) (lf 1711436586065690684))) (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502125705) (lf 132506789404901)) (node (node (lf 139273) (lf 3293511) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 16107913328) (lf 16040452263) (lf 16040452263)) (lf 16040714443) (lf 139104396091627)) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 136903762043081) (lf 13577312605488510795824)) (node (node (lf 725166411895472272) (lf 16912523388) (lf 725166411895472272) (lf 725166411895472272)) (lf 1663171) (lf 140202699612319) (lf 1720444884831944766))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 84672462880915) (lf 3244369) (lf 84672462880915) (lf 84672462880915)) (node (lf 1080961229026328720) (lf 136355146301546) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16174948553) (lf 8855504637150434525356)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 16980091067) (lf 121510733373595) (lf 1007699)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182403) (lf 1153043565163249872) (lf 141304358969585))) (node (node (node (lf 630813) (lf 3309873) (lf 630813) (lf 630813)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 7315529805) (lf 13355992207901063725098)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (lf 104465954029718) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 12819325087) (lf 14832853149) (lf 140754200232120)) (node (node (lf 56628003266595) (lf 17046683655) (lf 56628003266595) (lf 56628003266595)) (lf 56630151012419) (lf 1876069) (lf 3293443)))) (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 15704342545) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120453641) (lf 196819964190758)) (node (node (lf 9961593105864873607174) (lf 3359043) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 5302214727) (lf 68726792478797)) (node (node (lf 10330428896601853558792) (lf 3359083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 14966579355) (lf 1785989) (lf 14966579355) (lf 14966579355)) (lf 1597507) (lf 14967070927) (lf 141304224653501))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 128107668971721) (lf 136905372803303)) (node (node (lf 1187977) (lf 3424585) (lf 1187977) (lf 1187977)) (node (lf 3288719401) (lf 126459138850916) (lf 3288719401) (lf 3288719401)) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 16711885013) (lf 141303419363561)) (node (node (lf 3422855203) (lf 1105937) (lf 3422855203) (lf 3422855203)) (lf 55531042021443) (lf 14967087321) (lf 141304358887647))) (node (node (node (lf 79790579942186610048679940) (lf 3375401) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206509461699) (lf 9150666052579048063176)) (node (node (lf 10182728842672787832836) (lf 3391829) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 138554572243056) (lf 3959840787) (lf 3959840787)) (lf 5704933395) (lf 62129856929895)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 16980091037) (lf 999920078253801626) (lf 2039929)) (node (node (lf 10773348923200854310916) (lf 15301640199) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377247941) (lf 1153043564894748832) (lf 17249050873))) (node (node (node (lf 1417361) (lf 3277107) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 14631370824) (lf 11611234469) (lf 11611234469)) (lf 100344827939109294114947140) (lf 15906726091)) (node (node (lf 10256777031044682629126) (lf 3244383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465954029718) (lf 120960776315076) (lf 110620845065368920025317422)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 17114325167) (lf 139103053766861) (lf 8523849851)) (node (node (lf 11342766243) (lf 11274616849) (lf 11342766243) (lf 11342766243)) (lf 98531217785703672605851654) (lf 195719848296484) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 16643981329) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1477220814650114056) (lf 1612349146650951718)) (node (node (lf 1302663) (lf 3490115) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 7449731143) (lf 62129722662957)) (node (node (lf 119307280507029) (lf 3178861) (lf 119307280507029) (lf 119307280507029)) (lf 34638576115755) (lf 122060220711062) (lf 9372026984762097385646)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5033746499) (lf 17114587351) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3326241) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 12396576851988690042896) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 136903762026649) (lf 141303419314385)) (node (node (lf 10699336765825203077155) (lf 11274616839) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 55531042086981) (lf 14967054497) (lf 140754603065566))) (node (node (node (lf 6198790635083801870468) (lf 3506473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 116560715481146) (lf 3288703019) (lf 3288703019)) (lf 1053955576194228418) (lf 9150666052579047833768)) (node (node (lf 10537312403) (lf 3539285) (lf 10537312403) (lf 10537312403)) (node (lf 12617973924) (lf 139654889193596) (lf 12617973924) (lf 12617973924)) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 4228341791) (lf 68725718556749) (lf 25233924152)) (node (node (lf 11611218085) (lf 15704342535) (lf 11611218085) (lf 11611218085)) (lf 8412670172895966150788) (lf 1876163) (lf 3162371))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 131954818023496) (lf 12685025453) (lf 12685025453)) (lf 15906480331) (lf 16040943787)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (lf 8120639529) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 4228358193) (lf 14832803997) (lf 8523833403)) (node (node (lf 11745419427) (lf 13422362641) (lf 11745419427) (lf 11745419427)) (lf 127007083520195) (lf 15638241477) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 17046683665) (lf 128104447385737) (lf 128104447385737)) (lf 110514274869385) (lf 131407277777063)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 14966989007) (lf 68726792429613)) (node (node (lf 119309428007061) (lf 3309935) (lf 119309428007061) (lf 119309428007061)) (lf 94905178115550791936065562) (lf 119311441764505) (lf 62129856946225)) (node (node (lf 2214830105) (lf 16107217008) (lf 2214830105) (lf 2214830105)) (lf 13624713411) (lf 122610245099727) (lf 69827243663455))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 1486246156383649867) (lf 132506789388457)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (lf 16174948559) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 8389107741) (lf 136903761928345) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 13422362631) (lf 11476983971) (lf 11476983971)) (lf 112713432342723) (lf 17248788697) (lf 140203706269886))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 6241755211) (lf 61030211084331)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (lf 103366442385556) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 1567320846287601692) (lf 141303956054201)) (node (node (lf 8412490009117514285188) (lf 16643981319) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56629748359235) (lf 1892515) (lf 3227907))) (node (node (node (lf 253969) (lf 3277119) (lf 253969) (lf 253969)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 15906480325) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515673) (lf 52232641470487) (lf 132507192058031)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 4094107697) (lf 139103053717661) (lf 68727732019261)) (node (node (lf 1384489) (lf 14362001425) (lf 1384489) (lf 1384489)) (lf 118211393151171) (lf 130307766132933) (lf 3178765))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 15302008932) (lf 26940786663433) (lf 26940786663433)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 385055) (lf 3473729) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 5436465223) (lf 68726792478821)) (node (node (lf 18143619751945) (lf 3457383) (lf 18143619751945) (lf 18143619751945)) (lf 12416524441) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 1441185969645944864) (lf 1576312102153994270) (lf 1711436586065559612))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 270353) (lf 3342663) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 16644784248) (lf 16040583343) (lf 16040583343)) (lf 14966972615) (lf 132507057873101)) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637226) (lf 119311441666201) (lf 1657386792661942320)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 140202699579599) (lf 14093884496544365527102))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 1220629) (lf 3260753) (lf 1220629) (lf 1220629)) (node (lf 1080961229026295952) (lf 138554169589866) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 122610245001371) (lf 1007667)) (node (node (lf 55528357404707) (lf 14362402902) (lf 55528357404707) (lf 55528357404707)) (lf 117111747322053) (lf 999920078052524192) (lf 17249067257))) (node (node (node (lf 630829) (lf 3162419) (lf 630829) (lf 630829)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 6241755205) (lf 13355992209000575352874)) (node (node (lf 47830433718291) (lf 3342685) (lf 47830433718291) (lf 47830433718291)) (lf 12752191654) (lf 121510599237781) (lf 69826438324271)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 17114325179) (lf 121510733455565) (lf 136904768684216)) (node (node (lf 10846892702916925472774) (lf 17046757502) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 56630687883331) (lf 59930162274341) (lf 3326211)))) (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 10920688686960707141640) (lf 15704662122) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 1302673) (lf 3391811) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 14631485526) (lf 7449468971) (lf 7449468971)) (lf 6375989323) (lf 68726792478765)) (node (node (lf 10330428900450345598984) (lf 3391851) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1531963) (lf 122060287959190) (lf 9372026984762366017710)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 4765294659) (lf 17114587355) (lf 141304224522429))) (node (node (node (lf 565253) (lf 3178785) (lf 565253) (lf 565253)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 1712209) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 14564368537) (lf 132507192074449)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 17248805085) (lf 141304358887615))) (node (node (node (lf 79791760533807327459983364) (lf 3408169) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578930204834) (lf 138549740404776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314800843) (lf 9150666052579048063144)) (node (node (lf 10182981046450943836164) (lf 3424597) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1378133375235407890) (lf 139654083887216) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 5839151171) (lf 69826572574827)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (lf 1135011022429847708) (lf 120960977551514) (lf 3080313)) (node (node (lf 11342749859) (lf 15301927012) (lf 11342749859) (lf 11342749859)) (lf 7822338331541218279556) (lf 1153042465383121056) (lf 17249050865))) (node (node (node (lf 1679505) (lf 3309875) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 15906726059)) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (lf 12752044182) (lf 990910679573102740) (lf 110621361578709332567638062)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 17114325151) (lf 139103053766813) (lf 8389615723)) (node (node (lf 11745435815) (lf 11275477032) (lf 11745435815) (lf 11745435815)) (lf 98531217821735768159698950) (lf 1603340847750348836) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 16644186232) (lf 128104447402149) (lf 128104447402149)) (lf 1477224663142154248) (lf 16040927463)) (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 68727060930637)) (node (node (lf 88520954912905) (lf 3342701) (lf 88520954912905) (lf 88520954912905)) (lf 94905178124558541550665770) (lf 14564384981) (lf 9372022478413690945710)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 5570617411) (lf 14967038111) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3457315) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 7583703085) (lf 139653278580836) (lf 7583703085) (lf 7583703085)) (lf 12396716465226540220432) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 16711885001) (lf 141303419314353)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 97926090784102505085681668) (lf 17248805073) (lf 140754603065534))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 117660227125306) (lf 3020251173) (lf 3020251173)) (lf 1679437) (lf 9150666052578913616040)) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (lf 12617973908) (lf 51132995624981) (lf 62129856897103)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 8523341883) (lf 68725718556701) (lf 25233924152)) (node (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172896167501956) (lf 1876131) (lf 3187075))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 118208171532435) (lf 3375461) (lf 118208171532435) (lf 118208171532435)) (lf 8120639513) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 4228358177) (lf 16980353229) (lf 8255266875)) (node (node (lf 15503515811) (lf 13422960712) (lf 15503515811) (lf 15503515811)) (lf 118211393167559) (lf 15638241445) (lf 3178761)))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035271) (lf 15503777959)) (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 15302606948) (lf 12819226795) (lf 12819226795)) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124557991190806554) (lf 14564384969) (lf 62129856716849)) (node (node (lf 10625473221738958618640) (lf 16643981317) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1614019) (lf 140202699612375) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 1486246156383641666) (lf 136904835899593)) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 14027432137) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658900734477227884572) (lf 9150562459341049888920) (lf 9445818464107209818288)) (node (node (lf 1368227) (lf 13422878792) (lf 1368227) (lf 1368227)) (lf 117111478853827) (lf 17248788689) (lf 141304359002361))) (node (node (node (lf 630801) (lf 3457325) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 7315497035) (lf 13355992209000642732106)) (node (node (lf 14295441557) (lf 3490135) (lf 14295441557) (lf 14295441557)) (lf 12819308711) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 14832853205) (lf 136904835801273)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 1925315) (lf 3252619))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 14631469140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906611405) (lf 62129722712165)) (node (node (lf 1253401) (lf 3506533) (lf 1253401) (lf 1253401)) (lf 2039993) (lf 1540282755446358086) (lf 140203907735759)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 4094042145) (lf 9298154428528259072156) (lf 68727731888189)) (node (node (lf 26940786663461) (lf 14362484822) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 130307766132901) (lf 3195149))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 15435874321) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 61029808136231)) (node (node (lf 647199) (lf 3522881) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 6376005711) (lf 59930565189709)) (node (node (lf 84626873552489231146975240) (lf 3506535) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16711622825) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 1441185969377509408) (lf 1576329145188204574) (lf 14020088513050138345532))) (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 401425) (lf 3375433) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 16913219708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714439) (lf 132507057873069)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 136903762043033) (lf 1657386792527724592)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 46734143692867) (lf 140202699579551) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961228892078224) (lf 139653681234026) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5839167571) (lf 9298240007367613317292)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 139100906021021) (lf 122060556427466) (lf 679987)) (node (node (lf 55528357437477) (lf 1785863) (lf 55528357437477) (lf 55528357437477)) (lf 125907840344261) (lf 1153043565163249824) (lf 17249067249))) (node (node (node (lf 9887797121271134814212) (lf 3195187) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 90673421238059478307651620) (lf 116561655005256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497029) (lf 16040960235)) (node (node (lf 47830836387863) (lf 3162463) (lf 47830836387863) (lf 47830836387863)) (lf 12752191638) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 140200551866543) (lf 139103053766869) (lf 1153058409375531192)) (node (node (lf 10847144907794593103878) (lf 10200743953) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56630687948871) (lf 195720318328900) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724715757726105608) (lf 16107044881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12101424440460528091144) (lf 196819494158374)) (node (node (lf 1433745) (lf 3424579) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 7449731147) (lf 68727060930661)) (node (node (lf 10330428900450345582600) (lf 3441003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638710399027) (lf 118761685827734) (lf 8855513644349823500462)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 5033730115) (lf 14967070879) (lf 140754468831452))) (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (node (lf 7583703087) (lf 131956697071716) (lf 7583703087) (lf 7583703087)) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 136903762026697) (lf 141303419347177)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 55530505183301) (lf 14967054545) (lf 141304358756543))) (node (node (node (lf 79791760605864921497911300) (lf 3424553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 139649252048936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129207314768067) (lf 8855486620552901755048)) (node (node (lf 10268876947) (lf 3473749) (lf 10268876947) (lf 10268876947)) (node (lf 12685090965) (lf 138555109113976) (lf 12685090965) (lf 12685090965)) (lf 5839151123) (lf 62129856929871)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 122060489179290) (lf 25233924152)) (node (node (lf 11611185315) (lf 15435874311) (lf 11611185315) (lf 11611185315)) (lf 8412634141899923931268) (lf 1892581) (lf 17249018097))) (node (node (node (lf 1286277) (lf 3326259) (lf 1286277) (lf 1286277)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 120960776315028) (lf 132507192090855)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 1144019321196232862) (lf 14832804045) (lf 8389615675)) (node (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 113812943986883) (lf 1603340847750348836) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 16912449553) (lf 128105521160359) (lf 128105521160359)) (lf 1477224663142137864) (lf 15638257863)) (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 101715631349909) (lf 3211631) (lf 101715631349909) (lf 101715631349909)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 1974385)) (node (node (lf 2214846493) (lf 15704563818) (lf 2214846493) (lf 2214846493)) (lf 11880072519325024026691) (lf 17114587343) (lf 1153060608667254972))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1663051) (lf 136905372803301)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (node (lf 7583703081) (lf 128658296356966) (lf 7583703081) (lf 7583703081)) (lf 14027448521) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 14564270233) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 97926681079912863791333380) (lf 14966988961) (lf 140754602934462))) (node (node (node (lf 7379454313395251101828) (lf 3162411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009387) (lf 14631256122) (lf 4094009387) (lf 4094009387)) (lf 5436448843) (lf 1925227)) (node (node (lf 14295408787) (lf 3408215) (lf 14295408787) (lf 14295408787)) (lf 12349374612) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 8523341871) (lf 1567303803253391388) (lf 141303956185305)) (node (node (lf 15369314469) (lf 16107044871) (lf 15369314469) (lf 15369314469)) (lf 1630279) (lf 1925351) (lf 3195139))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 138551887888456) (lf 12684992677) (lf 12684992677)) (lf 15906513101) (lf 15772246187)) (node (node (lf 14429642899) (lf 3391845) (lf 14429642899) (lf 14429642899)) (lf 66524279021593) (lf 1761367) (lf 140203907735783)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 4228325425) (lf 16980353181) (lf 2072701)) (node (node (lf 15503581351) (lf 14227767313) (lf 15503581351) (lf 15503581351)) (lf 127007486189767) (lf 15906676933) (lf 3211529)))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 15436824678) (lf 16040452267) (lf 16040452267)) (lf 13893198023) (lf 110016824881924623630434348)) (node (node (lf 7969822190145161576596) (lf 3375473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559963) (lf 16711885015) (lf 1657386792662171728)) (node (node (lf 10805829785) (lf 16644087928) (lf 10805829785) (lf 10805829785)) (lf 13624729795) (lf 122610245099679) (lf 1720444884832075870))) (node (node (node (lf 581639) (lf 3326245) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107373) (lf 122610379350219) (lf 9445818464106941382832)) (node (node (lf 1400995) (lf 14227767303) (lf 1400995) (lf 1400995)) (lf 125907571876035) (lf 17248788641) (lf 141304359002353))) (node (node (node (lf 368645) (lf 3178801) (lf 368645) (lf 368645)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 13355992209000642732074)) (node (node (lf 14295474325) (lf 3178845) (lf 14295474325) (lf 14295474325)) (lf 12819308695) (lf 12544200348022960848916) (lf 61030076833871)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 11732696719070832476190) (lf 14832853197) (lf 140754200363224)) (node (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 56630151028807) (lf 1925283) (lf 3260675))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 18143619768341) (lf 3359079) (lf 18143619768341) (lf 18143619768341)) (lf 12416524441) (lf 1540282755446358038) (lf 140203907735727)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 11806195463340117327904) (lf 1826911) (lf 68726792364093)) (node (node (lf 31338833174565) (lf 1785873) (lf 31338833174565) (lf 31338833174565)) (lf 127008023109831) (lf 128108474179749) (lf 3244301))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 15436226662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 44535120453701) (lf 196819964190790)) (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 7449747535) (lf 59930565189677)) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 12819095707) (lf 1785861) (lf 12819095707) (lf 12819095707)) (lf 1441184869865881632) (lf 14967070935) (lf 1711436585126035516))) (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 14630977560) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 663569) (lf 3408201) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 17047437438) (lf 1450033) (lf 1450033)) (lf 16040845519) (lf 139104127639781)) (node (node (lf 1270031589472165906) (lf 3506545) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366643761306) (lf 14564368585) (lf 132507192107241)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 55530236715075) (lf 9371950412022486253726) (lf 14093884496544365527102))) (node (node (node (lf 40134926082057) (lf 3326247) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 136355548954736) (lf 3959840803) (lf 3959840803)) (lf 5704933443) (lf 1957999)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 16980091053) (lf 122060556427418) (lf 203417839091762)) (node (node (lf 10773096719422698307588) (lf 1785991) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 125908377215173) (lf 1153043565163184288) (lf 141304224751857))) (node (node (node (lf 1286289) (lf 3227955) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 7315628109) (lf 131407546245291)) (node (node (lf 10256524826167014998022) (lf 3211615) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12349390998) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 121510733455517) (lf 1153058409375531192)) (node (node (lf 96218610196643) (lf 10201735192) (lf 96218610196643) (lf 96218610196643)) (lf 98530627489893313900199942) (lf 195720318328868) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 16107315312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12101424440460528091144) (lf 1612349146650951718)) (node (node (lf 1695889) (lf 3457347) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 6375989319) (lf 62129722662989)) (node (node (lf 88520954929301) (lf 3457387) (lf 88520954929301) (lf 88520954929301)) (lf 33539064487979) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 5570601027) (lf 14967038159) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 58827831861283) (lf 131951596797976) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 1712273) (lf 3539273) (lf 1712273) (lf 1712273)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 119311307448473) (lf 132507057856721)) (node (node (lf 3422904355) (lf 10201653272) (lf 3422904355) (lf 3422904355)) (lf 55531042054213) (lf 17248805081) (lf 140203773386943))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 981897982156300482) (lf 9150634525732254580904)) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684927125) (lf 139654620758136) (lf 12684927125) (lf 12684927125)) (lf 1744981) (lf 62129856929839)) (node (node (lf 6241361941) (lf 3473789) (lf 6241361941) (lf 6241361941)) (lf 4228341807) (lf 1810525) (lf 25233924152)) (node (node (lf 15369281699) (lf 15436144742) (lf 15369281699) (lf 15369281699)) (lf 8412670170696942895236) (lf 1925349) (lf 1157564759124410608))) (node (node (node (lf 1417349) (lf 3359035) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 14832738507) (lf 16040943819)) (node (node (lf 14429659287) (lf 3342687) (lf 14429659287) (lf 14429659287)) (lf 3825541145) (lf 118761551593620) (lf 140203907735787)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 4228358201) (lf 16980353237) (lf 8523833451)) (node (node (lf 15503532199) (lf 12483436602) (lf 15503532199) (lf 15503532199)) (lf 118210990497987) (lf 15906709733) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 128106595147973) (lf 15638257831)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 68726792429645)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (lf 94905178124558541550600218) (lf 136903762043093) (lf 62129856946257)) (node (node (lf 2214846489) (lf 16107044869) (lf 2214846489) (lf 2214846489)) (lf 13356277955) (lf 17114587295) (lf 2089087))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 1486230763086635074) (lf 132506789388489)) (node (node (lf 3422740499) (lf 3293515) (lf 3422740499) (lf 3422740499)) (node (lf 91882494582086001678942224) (lf 131956831289446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 16711884953) (lf 9445818464107210014896)) (node (node (lf 1351843) (lf 12483354682) (lf 1351843) (lf 1351843)) (lf 97926681115943859833552900) (lf 17248805025) (lf 1153061708313116862))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 5167996997) (lf 61030211084363)) (node (node (lf 10537345173) (lf 3424599) (lf 10537345173) (lf 10537345173)) (lf 12617810068) (lf 1531274456545771588) (lf 69826572574799)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 8523341855) (lf 1567320846287667228) (lf 141303956185273)) (node (node (lf 15369347237) (lf 16107233392) (lf 15369347237) (lf 15369347237)) (lf 47833655337027) (lf 1892547) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3309885) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 14429708439) (lf 3424613) (lf 14429708439) (lf 14429708439)) (lf 1515689) (lf 52232641470535) (lf 132507192058063)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 4228259873) (lf 139103053717709) (lf 68727732019293)) (node (node (lf 8486285992611741450374) (lf 14228267092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 15369543845) (lf 3227913)))) (node (node (node (node (lf 1597603) (lf 3473689) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 15705260138) (lf 12819226791) (lf 12819226791)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 7969822186296669536392) (lf 3408241) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 14564384921) (lf 1657386792662171696)) (node (node (lf 10805813401) (lf 16912449541) (lf 10805813401) (lf 10805813401)) (lf 1630403) (lf 140202699612367) (lf 1720444884832075838))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 14631108648) (lf 129205167038635) (lf 129205167038635)) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 131957099724906) (lf 797232803100295312) (lf 797232803100295312)) (lf 16174948557) (lf 9298240007368016167084)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 12685107357) (lf 122610379350171) (lf 9445818463007429755056)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 117111747289283) (lf 17248755921) (lf 17249067261))) (node (node (node (lf 368669) (lf 3211569) (lf 368669) (lf 368669)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 6241787981) (lf 109412288176133265261412394)) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416508055) (lf 1531274456545656852) (lf 61030076833839)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 12819325103) (lf 16980353243) (lf 140754200363192)) (node (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 1053968771944300706) (lf 3285391))) (node (node (node (lf 253959) (lf 3408193) (lf 253959) (lf 253959)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (lf 1695823) (lf 62129722712141)) (node (node (lf 13745439023113) (lf 3408231) (lf 13745439023113) (lf 13745439023113)) (lf 16711622825) (lf 1540278906820018198) (lf 140203773485287)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 1441185969646010416) (lf 69825364418639) (lf 1711436586065690716)) (node (node (lf 22542605918217) (lf 1786001) (lf 22542605918217) (lf 22542605918217)) (lf 7896134315035445444742) (lf 130307497435301) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc4758510974712146054b6d9752144c1a6850b05d6163c5d6496792ce0d345b3c2eb05ca076c5d24b118e9e2e9c4bf85910056009c0128937127a1f9c3f588c911562c445c648e592862392588c51b09be25ec2a78b0f8a22171c1ea84ab081923ae015802507aa0fdc5d1480f980a14423f2c0890fca203a3efc80b0fbe23ac2c1420781c230f41038b0f184e2f4a587c96912c2008c5e482fb17ba267c3dd89a30ee21dbc4bb898713260d045b6844b05a60b4458882ef160225cc09c80d103a22c3a588cb5903b62f52103cc3d01c2081c6138b6717922d641a682ef12e607bc4c787c30a52268c4bf8baf16222f2a5d9cc330f392d9e176876316b22d9c177897296cf00ac0128bed0c6225ec5b3898e903f23f44aa88a4840f038461e8bd3005200943e487cd133e265c40f8bc916b20bec5d9834d03b614a44bf8bd717960cac1bd88c9119a0b443f387eb109623e41038be912e52ece3e189a30f9a265c3e4899f005600a40128bc916b20bec3b1834d03b62f644b9820d1766212c4c787e70c4623d4611481f804e0094086881b103a207c3f387e90fd62324440884f184200a40128bc916b20bec1a681db0ec60e04195820d05a2084c4b94c4582721532621cc2d131531061cb8400987f0d340708bc8987b260c28e898301c22e3261dc2fb0ec530e609c8328986f1ac403b48538fde214a61ac6e50f392eb64b4896103ea2eb2426c93b109930ce5c188f2975b2eb404e4c31853e0db2617cb97169530b601580290bd1300635a8c00984f0bb4015802505de25cc5ac81ef0ebe263c323897b16cf309c1ef8b67120930ae56d88ca98531b443034c2783b607bc323898f12f630961ef860c9847262c34685ec984314a45e5897e983f1b443044bd396b2076c5e94c1d8bd2306e601884a98331c143d84c1783de2e6260ac29f01392c465888952982718a43ae4c1187aa181a607c2fb0ec1303641087ed127e1d3a605c4870f3930265b5879c980f161c2854c0587aa1042601c94b11e9300635b807697ff04345fec93f17f723c44104bf98b221ed25fbc6db0c212fd61e184e897e71fa449c4825928620925f8c939127622025f7c7e912721d325f6c64717212fae3d084930f3d209e4a2882697d300a40ea898b17cf1a342f34be58c5207da5f1c74f170a1e825f0c4fb09221e725efc6d70f392f763b6876912ee0d8c4d14bdb86820c925ebc7c313461f344cb8029004a2f5c5e5897f0a521d8c5ec8973041a0ad4427837f0fd6220a5ecc7c3134607bc323898f12f62ebc1ef895b164e18325e5c02b004e2f2a5ebc8c71192232c3f887e70fd2254c43f894d0f3e0dfc38c878097ab1f245e9c02b0052009c0128b5905f61d84294853312fe25ec26284db11921f9c42588a7041a10444b983df03de263a5e8c67d0d1a264c2e7898a979f1d3c49e8b270c112f361e480769797131426d4bc985f60b925e3c3310f052f163f5884e974b0bdc5d24bc38b32112c2a64bc1877e13a25dfc6bb00ed2ef637a87b297770fec2884bb9926e2ede4a58948976b145c3b04bb38052009417d8761175e0834599cb3312a52ec60f782e6975f1f343cf86d1132d2eb62c9850a975715f43d04ba98f42144c2be850a974f144c2c8850a974b25cc0148025173f2d94106496792ce257c3a789350fe2254c3d0879f09262e7a5d1c41112f50b8617b82e09743156c2a34b9f8dce02225cec8c90fce2e6e49b874e97330bdc17348cf8fda233a5cbc4db172b23e449288cc9727252c4644b91860a1d8a5c7c513171b142c2c3898697171b445c4c753170f1e7c5c2c935170725544a94b818b9a2dec4c54b7f8c0e2df65a7893496f700ac01485e916f32ca43a84b77927224ec4904b758b3614425b9c3dd0c0d2dc6455892512792dae5b5895296df24cc421486f8fe221ba5b2cb65109d2db64b4896106c20d7c04e4b6b8fe224d43a84b69878e10ca428c8ad10a12d9e20888ad8fda22b25b2c7eb127a1d4a5b1c6a70f1d2d86296875c96bf0f9427d84930c0d2d7646b893b12b1227e499889e8a2b14542864b5b8dea1cf25acc2fb05cd2d5e28e8b558c522d4e3e6875c96a30f9436e8606969f255447e4b4d88ee01da5a5c3af0bd12cbe2378b2e9693145c285427f84fe08c25a3c38d08ae10dc1da88b11286224a59ec4a516792d1633d865c9687030c0df82d696831a0c32d4b3f928e24264aa8908967b0a8c04e4b3b8bb2008259cc47104da01da59bc3630f712cd61a08792966725544244b3186821e42597c4710f192cb62e9802096571bec3de87b0965323d44a58936964f24944814ae195c20032592c36306492c8e192818f0a8d2c8609c8546963f0f542544b1d927a2c6e2f28b198fd623e258bc741075e135a58ac4fd09b22c4e4698b118fe2231a587c54b161b15a403b4b0b868a2ba23fdc06503361fec4a2882c9613201c583c0650fae1fea582c6c90c112c0e3e8800c9603176c2ee802095ff003457ec0650fa2250c3fc4afb8f761ec257cc08909622bbe577880495ef1eec3d94af591a62bce3f88af1926a1d2a577c94311792bb647e860695d70d8c1914ae98d5a1aac03b4ae788962b962cf854495c70fdc2834ae181121f544a2880695bf201c0444add8efe2b6e3f4894c95b324a44aa893495af03bc2864ad581b613ba569c0db05a9) (q (ReplayFast.packedGroup 6 0x23d45058c8913ee331450b868318e6146c4f94cc591ea08844f581c5038227ec6408c8913ee279c4648a0b198a0b3428d89f318e60ebc33c867b193e283c2a78ccb8f961e52662c8f5191608844f581bf038a07044fd8c8913ee23244f38a0b0bc202bc05680ab011a022c28d89f318e60ebc33c867b193e283c2a787cb0b8e0b5c62d873b0a0616441a0864f06da18641754c938cf21e4a640c949037e282c64988f51192282c28981bf13ee32fc6628a0f0a363202664c685198f0ec42f24cc5815e02ac3e5851b13e60ebc26f854f18be171a65ec387040a043264fc5e509be135c3428cc2991708844f581c1038a23d446481bf1416327c65e8c8b13f6149428b89e713ee179433c86830d0a19ec50b8a0f1952153c26f84d71987131c6574c8b998227dc50585e50cf21a0c33d8a17141e322c6544cc1898a136c65fc0c305a932f650587590eb6179462dc0af015a19e433d8c5a9977285c65cc76b196f1a0c3c04c9f993e32d629989f299670bec16a4caf934e25a404f80c5018e2bfa64fcca70bc608844a481bf075e27dc64f8a0f05f632ba658c3a108a132be2f08531011a022c4d5806b00d232bc36182d50f8e035407c82e70ebe18a40dd81f6995f282c16a82d109c60cac6548a170ed61e02654c7c70f19327e1d789f7194e178c4a481bf1416178403580690e2a1b04298808b13560bec16a82d109c6035419580f9179232a464f8cad811a022c1a0836d19571eec3c64ca98ede1dcc50d836313dd329e290851713e60ebc4fb4ca58cf61792110c221140e06fc05680a903de3252651c34d05d532864a287d496132c240444c9f8f02285a64ec0af015a01ac03486f516b6326e36187388c17097c12c83868443282c1108a0f0cf61b2447a81bf015a02a42f2860b14261d2c49a87f111fa182464cc1db192b0bdc10e460b8c1627cc1d78aed8a5227da421c95515d9182e05680a90c8e182a110c1bf192a08823edc08910121f6c42181e2992f198c32e845b086d325650582f7129202b4054821d044e076c3aa8a130e9624d43f888fd0c121b6c50d87bd1927285c3b586830f02324619582d08443282c11086790d06285c643878c991f076c6474c8d93ee322e2b289fe990f157c4ff422191ea06fc2f283a3044227cc1d789f7190e284c6468c8a991f1824579caf311f9323617682f315a6279a645c1bf074608844f983af13ee321c50980ad01521d4449a87f111fa0bdc10e81db0c1a0f7c644c51313f5321e05680a90c86182e17f8226844302bc05680a90c8a1cf4110842f044e1b1c0ed83d505da182c47e87f1126a1d4417f8a12990b1b1c641c1db0c112d6e05780ad0f7a2d6a640c9f318ff19ec6394c7d8b3627fa63dc7f900c931e6176875098db15f46364c7797de1e0a56ecadd127131d631982f513d531ce1d785e498e30ebc637cc0b0bc931b62a289fe98d70a2c1184c69869a0c8a633cb970bc931962e38c638b1627fa581c7d3160531864fd8c5f8b0e27fa62ec3df09f5316662c893e98b71cfc5074c59919e13625f7cbef1299315e2f28c5595ba23da629c76b0cfa31463bf8c4f97ae25225cac3af0bca2e5426b491981121ba440688ed12311e8e1a987a29163250c4584c4d873211b41e84c4b8f221e3c2bc8c00989307bc11243cb88ee0f2a623c47707a130f637c873c984f01a403580af0d861cfa611c047021930862a685450a2202fc2b5813a961b15ac5864c0d8ede1e72605cb290e95301639f82970e692f665ec897e97d307a41734bd997b22f2a5eec4db17b323245ebc7e717ab24dc3a54bd38f422f464ac8baf97e61d2a5d6c92511552e1e5c3874a9753074416a4ba5927a1d2a5c7c58f07e6143a5c6c9930d06262a5c0c74f17962dee5c9893696db1b4427c4b67860e1d82588c7f111a613ea587c77f12cf2e0c4a348eb8a4a1d8a46bc5b70a1521e65ae84fa902f24ec46b480f92aa234a103c2b5042103a65a788f28003081c4cd82f301d2081c4cd80e10002203c4d1896912c22d9c5ee836b06c60da44cf809d12ee1efc2ca87730f621c044c9480f8ee21da43b78977133e261c4c9802b00520d043a789370fce232447a8bcb12fe15943c986790d4e17ac4c540039016245c43c400181d2081c4cd80e10002268c01380250e9e24dc49f87e70fda23244a48821179604344bf819316ce25a44b0836b06c60da44bb809d0b2a000c3d8849b0b8e153c2b78bc7133d13e61ef860680071efc3e2899f132e0cc45e887808003081c4cd80011702263a000c0e9040e266c3a789350fe2254c49480e501c2259c40387d710ca00045b3834d0f4213e43a34001800600041658b7b06a6262c3cf86db0b9e264a074c20713360bcc4c180e901c2081c4cd874f0e8200ac01389370fce232426d8b8f12fd03a6103899b05e6260c0708027004a203c07489a3181a04340c98b1081d3203c103899b05e6260c070802b004e0094000895f0e9e24d449b893d127e1fc43f387eb0fda254c46488ab104204340c9816b01d2205c3ed880912ce263c5b6897f09be2e342a7851b130e25ec2c38b0e901f081c4cd82f31306038447589a30b2200ac012874d127a1fac4558b8d0a36203c4bd48eb840e266c179898301c2009c012800112be1d3c49e893f0fd61fb44558821021a05ac07488170fb620244b3898f171a) (ReplayFast.packedGroup 6 0x1d6e65a8a0b02221d6c50b86830bce23e43f588cd0eaa02bc055852913ee13141d784d70a9e3192668c58b0b8d309e3208c2713e51d6e0888a0b0eb6179c33d8a0f0c8227cc5a58cd08eb723cc3f8875b0c8218a44f98a0719ae1314668c9f719a227fa646c4c509ad1d6e3aa80690bc201ac360878d191a153c47c87eb119a1d6c11085e100d225b426284d7075e27cc32382d5036e0762576c53315d93376363860699b702b405482ff18913366365879c95db2bb44f94cd18a62279c4f9822102221784505806b00d225b43e08cd10d861594278839b0799334605780ad0e7e1cec32186290d8e27ac503804707be181c47e87f1114a23cc20885e707461a0c2788565142d2bb60888cd115d9335e1ef87c111a623f427d86070afa335636387b099a70bfc1734c5b8d06316c3e38a168443044411089e701b627dc061851f0a6a27ec4f98cd1898a0ebc61747d798162d2a110c0c302221f5c65d822114253316182875e9983131426c422182220882613c06b00d2178436180af015a309c39d86290d8e13e45034cbd815a02a41768c489977302c2f34cad8ea62ca42f34ca9898a2b663a38ad90ea1329e314881b140d327e2af87908443147411089fa97cb04442f347d794161a0c33d8a17141e1f2c3eb482188a215323ebc7d70cf2282c341878f142d1f5e07d80c3141602bc056806712da1f5c5098be50cf21a0c33d8a17141e20841a089ef172e24d449b87f10fce23f44a988c9193e286c3de8c810e76153c27186c70dea27dc06f8a0709b202ec30384c507aa27ec5ba89fe993f02bc05683530f3e1b1c645c7cb0e7532063de878c97cb1f5c50981110bce23d43f38937172f0bcc3a848ab98e60ebc5cb47d781f6030c088808f00d6019c4b687d713f6145c65389f701be006c00e80bd08a222ac2f588f90fd6233426f854f19a522ae2f08a0b015e02b433c86830cf6285c50787c70e7e18a42ef47d7865603ec2f08a0b015e02b4033896d0fae22ac33c867b141e1f1c39f8ca90c52138c06f8adb803600742ef48ab81860444110488592ba0e043f7c7ef110920865058773068227ba40dc3df0ff31b6c30347d78222282c50b86198d0632e41bec94d0fd223dc2f342218a6614a44f989f7098a0ebc5cb85ea8223282c2f080af015a01ac03481bf04421f9c40d884b10fe23fc4ab87d3142622ac3fc89eb02220b5416880c30682285c361876b0a6e279c177882101c20b941a6836314361e7c36386cb141e1f3439d4111837e1fe405780ad00d2019c56d80c30a3a27ec1be89e70a6214e408889f713e613141d784db119a1fac47c85e505a219e433d8b5905ca0d2c6568a0f03b61e2c39d875f0d8e18643eb437d93d62b6c06181bf011a022c4d5806900ce25b407d82ef10420384168832b06962d6417281db069a0db43dd875f06fa04041078529056a037c507801b17c90df6177810d040a0df25ebc2ef02192b6e0df82d491571f4c17d8a12904304240238cb4900f07ec38f47f9815a02a410e822703b6190c3188a0f160a281a3f6cadb11ed1f5617d82d08fa72f5c11047d18db61822110ca0b1256252411089eb1916284c6408c9f0faa1f4c17c89e706560bb43a8893d0fd622ac49c87e9110224d43f888fd0382071447a8cb9142e0d044f78773197a1fb44d38969013e066429389f3008e1f423f6c381070e0d341a982b503f6286c50787bd0f661b1c37a87d78c12281a3e9c7d50fa60be44f347d3837e0b5c6458a13190208844f587d505da1d4449f87ed104224f43f588ab193e07040e288f51416269c4b4809f0186201c07187d7021a066429389f30fa3213c00687d10fa61fe40328afd8d0a2b4e1d685e4909f0e9c1eb84108faf08844f587d7193d201e17681090faf011c29389f28fab06fc1688c9f1902322c509822113d625244958a0b065632ec3ea8a170ed61a0c3c247d5837e13d456989e705ea1d4449f87ed104224f43f588ab109e07044d38969013e022c4d5834113de1dcc65e852713e6011c16a80c301aa043408480f902d62bf41eb83db001a1f5417387d703b6201c10782a901112bf602384110826117457e4cbb865608844f58c81193e322c5098949125623d4505854f19760d044f782f10ee61d4449f87ed104232f4668854f0746118c27880c301b62bf44f34cbd899a0b243a34cbb9976282a57ec2f5038207144d38969013e149c4f98047074e0434006819915f9327e6458a13190208844f588f5119206fc505806712da27dc2628cc9193e330416a82d1075e030c19589f309b214d44f380df05ea02c43a88939127e1fa43f68881104232f264fca0b119208844f581c50382320447a89f7098a06fc047806b00ce25b417c89e7193e153c66282d701be007405e845119a7152c4ff4c9f9992327c26c83a9195d331650581bf119223d44a4822113d607140e08c8b1426320449589f7098a33241768cc5142e0d044f787730e8e0b2419582f913ce1d4449f87ed104224e43f488810a9e32f4668cca50bca283c667c679199b1f2c3c64cbd838207144d38969013e0ea426a800d0fa21f4c3fc8065033232f2662c9f7199213144d38969013e019c4b6876b0d06179463983a913e614d44f38caf09b2154c03287f90fa61f4400680b101be0b5c65bc32b196d322617c82d4990327ec64082f913f6))) (q (q (ReplayFast.packedGroup 6 0x280c3ad837d15da339c3c58759196d0df63ad8a0b00d6023c3f389ff1676346c4f787730a9e17345018a171416316c088837d0efd1d6e2e68a030eb60dba629c93b11ed2c06337854c903b24ec40e48a99962256a1b7c9fb06de284c4ff87e70ab61474285850701ea33a44b689ab05f60b543b18b3b16020e7c2f981b70bbd19c63b4868d1852343c3bf457b927622a21b7c9fb190e1d2c338857b1436285c3b48c53141e02bc056854f126e24e44a5893b129225643bf87830cf2329c39d86c706de1e7a338c74f142e19c4653c57b14361da42a78937129625243bf878304c624f44928903119227fc3f3896d1356156c2dc89f70a16141c07a80ef13ce329c1fd83f70b9a00844f98a0303460ebc34b8b7b1986137a653c3d5140e286c4b689ab194e181a338c57b1436285c3b48c53141e02bc056808d011e153c3a789371272252c49d894912b21dfc3c186791a920cac39d87130d8e1e7c1a68bc713de19c41914d49815e02b433c873b0e7e1bb43108a0b0d06280a658cb270c0d329e36d8d4e984303d4596c96d13562c022bdcc53141e27fc3f3808b011e01ac2bd87bd194e35243da87b1140e1b1c3a5893d124a240c30383d506c632c4610457b942e27fc6298a0f0fce023c035854f0e9624dc49e894b124a2524481857b0d8e1bd43778a071416181c3b583d50efe14443418a031aba17444b689ab1659357600e80bf104115ee3f38a170e9624dc4a589490a9e1ec45e3857a98a727fc2ad8c529ab71dbc3cf4d598cea0ca26abc6d10d96281c6aac5d51415314e4ff855f18a5354617c82e698a727dc6a88a170a36314c4f94cf18dfe1ec2629c54f0e96314c49b8a0b129623d46788d538d1a31ca6a8c7e712da26ac2a78c87142e142c07a874b126e252c4a48d1f1a9f2c04505457b8af627ba6a6cb3b1a9730a45034d498f7a1bd43d84d4789f6181c6a2cb2711b1350e05780a91356023c21884330776100a6a0ca070db6282a69fc9eb0c8e10c269ecc2919da1e8269dcced0f3934e605780ad0cf21a0c39c86ed141534de363879e9a6b0d341714d3399ae1d4a5b4c0af01522da2698c925124534be09189e69a5b17343864b7b8e962dec26b4d2b86a61e7a68bca0b0222345a694c6d107be349e43c879c8fa7282c33d87d30bcd202640480889a4b0f7c27f4d2396fe1d2a690c63913d532f617a8cbd13d515ee1b1857a9a3f1dac33e877e9a37007409c88208ce710b44f9457b8af61f9c3398d1b0dde1ee268dc323011a01a40de82489a2f19ec2f34b3f967e1972339c57b0fce0234045806900ce1ee419183250ce604f400d8d168ce704e468d457b8f161f143f3808f00d6019c3dc8b150ce615ea68ec68d0bc919ce68d801d02721534194867308a1346e047808d135625b459d8b010e1934662948c0e9a2f19c41244d15837e179a689c74109f91f9e63187e6978f1db45e34d1186c61eca58ac55b13fd1f9e3f38b15011e022c2ad85a695bb1d343468adc9a1f2d3c4a34d0d8e3a34264a98cff92aa247263cc0db02451f9e63c8a130fce1d2a63ec9670f051fc64b3879c8fcf34245078c7d19fe285c50d87690afa153c05780ad126a24dc3f887e712a625243ce877f0d8e19e42d5873a9a172b743a64d0998fa33fc50b8c791426286c58a854f0ed234244a487e7126e33e667c874c9a131dfc346867d1406341e2e78a0a9a0b1b44681cbd10f3931e658a851718f13406180812099ff15bc58a4cfd8d92181a66ec3d519b933ee1a686c70f6533e605580a905da0bcc4f380ef0a32048267bc0db13cd33d62928b6699e702bc05687c70c521cf266cc76f19b133c62e78a0299df19e42f24c5f8a421d8a58acc5f162933b64ac89019276240262ccc590ea133ae06184dc99d3019c4b680ef01ea037a673c2fb0ebd2c4e26283df075e13ec58984d699cb02bc054808f135601ac4b6840307a210ba59dc9ab12da175c59d4b1593ee27ec262857d0a9e02bc05485a9162a31e45098ce50e9e24d449b87f10fce234c46484fb09ae0f541d1842d13e60f7c1d78a070b9a280a672c0ab01520bb4179812113cd338e3a78b7b1981337e195878298f316ac6074c75856a083a58ac9f70afa153c2d58b1518ea303c5094c7581c227ec26284fd11a61fc4463893509ae0e8c66f801d01d6279c63c8c7513e60ebc50182d503aa27ac670c2f50ea131d605780a9011e26ac219842d080631d43a84cdf815602a404589ab01f20be40914b1581c227ec06184c51629335e4078934996f030c1694ca7815e02b437786a10e75319650581110eb6316c2f388f30fe223f43f485e1015e02b4054806b12da1f0464e873d140e1b1c30383d507be27cc296842f07360f4262dc67b18b6283a61fc9eb0fd70ad438f47e98eb608840888a0b015e02ac50d876f0a6614a44f989f7098a0ebc5a588f311ee23e43f887e90fd6234c4a9894d119a135c2a78c65141e1b2c61f857d0b8e1d643e482d3196e285a632c0af015a02ac3e6873d0b8e1b1c2be8c3f8f4e30fc27e4c278d8e1ce23adcc270eb6286c3aa81111416178403580690a6614a44f989f7098a0ebc5a588f311f21fc43f588fd119a329c26b86c10a9e1e32613c75b1436282c3b78755022202bc0558a170d06179c47988f70fe21fa447e8953129a309c50786cb0f3a1dfc2be854f0b8d) (ReplayFast.packedGroup 6 0x3643e800c906321f4418483d90fa20f2423c87d108d022647680888fc323b43f048b391da22da450c8ed11411ffe48b87fe8fc7245c3f147dd922e1f72448c9171185202e499880a8fb324cc3ec4839926620e2409c93310251fde49987f690672514419488f928a237a446c9451165215e4a28856906f251441b480d9286203242ac94310a920fe4a1883e911324ec44448679276219a443c94b125521a64a5886890e3252c438486d92aa21b2431c95510c5208e443882290cb23c4432488b91e2236a234c92508d10e56492839484cb249413241b1924a06c23a3c9310e8d2226496874690db24a43a3486b925e1d1a234c8bb08d10e56447839490d3222c1ca4867911a0e52432c8910729218e4448394859721b4165485b90d20b2a419c8650595203643182ca9017219c165480390d60b2a132c85b04c906c641981b08113203404447ff90160222032c80300c91ff63fe80648fc71ffc032400d8fc600323f0c7e100191f763ee800c8fb31f640064497808a125a3d1c7710f45373e36484f89adf01146b742b7814a0ada0cdc0a30335032e01380ca839300a40e441c78052071a073c03901cd078e01d81e283cb00ec0f243e7807a0f9a1f5c03d07d50fa601e83e8876b00ac1da4b4780562d1a1d9c02b07650ede01583b68963029c258404b804a012a024c025009112ce05384b2809b009402640c9804e03226e6c7690f3d2d063b58b4098bf18ec62f4c41808a31021e5c0330795311e0198c468807011420143ff808a0ffa200c04508010f3e01983ce80ab00fc02a44c3815e130a06fc02f01bd0afe05682be858702b416142c5815a0b120d0c0ab0341014601f805080a700fc029427f84a209fa59ec045167903e602080f8858302b416041f7808607da1e8c03307a10f3601983cc87a700cc1e941d980620762657c46d195d31360198c4c9b9718f43b14dc99a121e7a6e3c4070e39371602784309b87112c254490f924a243a6e0c3f70a3610aa4a4c9490e9d36fe28d85069b7b013c0914dbb8cda152a485c94b121536e61e286009293252449b4db783120c926dac6a30d4a01da6d9cae90f1d36c611f8322900b20140444daf84da09226d6c413082a0e2c1db47df8fbe0222400c06511da20026d5c71f175e24826d4c76b1b4f19f43c04da5865636026d1c9671a3d36863b487808007000c0444ca1994200326cfc54f0a89225e49988969b3b1b1c38f4895928a22526c1c1bf1b05366e33d8a809b3306e41914d979a121c7a4a4c94b12921e026cac2690645364e37f87b89b231b1c3dc4d8f85320ca26c6c4bb0b851d9632385210ec9362e36d879c95df2bbc0444d89848a0c8a6c3c57d0a0d36162cd87b89b07076c10e4d138c7a1d7a67fc7690d1a1e0249cc68d1b0123f667f88fc91a724d44aa88d3127224ec4ac8d130f39360638f8781176e247a61bc0e105d11afe3598c368d7b1af403a86be9137250c44d4d7f83de0b8a6bec1f305d535ee03980710d8135e62b287911aef151c2a2827902ae2cbc03b4d7587be1d2c66b85009ae716043d04d718e8622a43cf449787fe125c25287389adf0d8459e4d6d8af215dc03b4d6b8ae615d403b4d69890613ea6b3c18f06d935963a68d6396fa18326b0c2d505a2058406f4d5f8662296a6a7c643198924ae49587469a7334e42f24c15808630526a4c6fd06ca1eca69cc3af14d1341e017803309dd33a64e3809c99b7145c2764cc38316144265bc36b0f6932c60ab854a900b250c4024caf87321142653c60701d2179261fc02f006613c2576ca07187e286c4ff8c87142e0df45098a0306de1f9c2a7855b13ee1314576876d0ed627bc50586ff166d30fe5038c87142e0df45098a0306de27fc2a787690ab627dc2628aed8e962dec49b83af129627cc4a4877f0d1a283c3158d3892a70224073880b122e2062491c0e109fd240e1b182ea86fb321c1be48f9941623de3b586830efd23d63b4877e86fb27fc2ad837c919b0ad439248c993de1e162a78bc68ce7179447a894b123e1faa338c0af01520f541ef867286fb285c1b7837d140e1f9c05780ab0a9e27dc26286710b9214dc29989e713e60f7c4668a030f0a283c46486070d8e1b443d88a1a9193131404689ab11fe240c4a589251192236426c84ff018603845ac82fb0ebe0b5431e81cf03ed1e1650384c507be233450180af015a18d439f873d0cf21a7c3638a0b0f0a252c47f86068f0b1dac4648949121624ac26b84d90f0a19743a383ab074a06bc12a8cae919b02bc05683af09ae231c46488cd12aa252c49288fd114e23e430384111aa61b1c0238a0f13d6190c39e467186de0df450384f5015e02a44d5808f0a9e16e43e187cd1436283c3b4892313e6254c501868d0ce21dfc1ea894d085a24ec1d188f70bc9254e31d843308620ef4201492386fa281c50d8a0f0da21da41b784c50a9e0f7c3388a03124625544a38d1f1a0d248e46988fd12a613fc307879f01c2076c65148cb8d1a0ebc3bf8c2b09ad1d6649d88ca86fb17541b789ff0a9e282c1be86230c5218bc5018a0f13e619ec3ac856513ee1d6e2628b948eb319ec50b876b13fe153c3bf894d127623dc2f283af0eb50df61be875d0f9a1d623adc55b13ed1d665058c87142e283c33e876b0a9e1dfc3e1894f14362494365892319b630fa1bec36f0b9a)) (q (ReplayFast.packedGroup 6 0x1e7c1b887809def00f436887690d1a248448f891d18a62edc5c185e70bca30b43bf87810f3e097c1d681511de63bd65838eec880f00f436887690d1a1c7438f84af080e17944798b191706253c3cf877f0f023bcc776815104b62c1a779c6d10d1a0a341418c1f11fb23f438f4ef18e0a1ee2777c5d70bb224a2776c48f1dd705ec56f4ee989960f5c27f4ee783de0bfc1114bcd89da13bc0b28bcc9dcb005c00c80409ce30f5c1ed8e709883128c6204ee3874613a24c4c55f13fe2622770c411137138ee05380a11c7526264c48d6a9dbf15bc2ad8aa49dbb069c12982329a4f1b5c1ed8d269a67131469984fc9db715fc54a4ed981863b3a76bc68d0e392c463a684c516213b563e4856f09e6172c2e2849908e61d7421184c29da7131451d4ed1882e0e5c1e64ecf8ab613b2766c39d093a0ffa765c90109f13b2645e84b09d8f164c2c78e0e9d8b32946198cd89d87030c26d4ec1963221aa743c0a71d0d3afe05580af06de171a75ec77106b23aee36c879e977f1ae45df4eb98756102a75aceb5015602bc3f385ca9d6f15bc2764eb5815602bc2e44eb3807a00e427f4eb189623abe03288c49d5b146c755c56f1c713aa6293855b1c712b8e28d8ae29d4f0ccc34a8780900f307c34688070bcd3a96142828f041d3a8e0ee86089d4313a474fc39908da0f3274ec3df08153a6e3fb87fc9d3315942744e97869e0d445704e859d0a102a745c3d71d153a562e686509d2715942764e679cce066a748c53912853a3e236854a9d1b19043b148a98dca0f744548c349d17132c27d4e8985621a5438f4e87814a1c8a742c80f11493a0e31187629d031a6458348eb860223aa73fc0e11c2539f61ea8e7b898a13ea1f5c04707d5252e29c894a9a0303bc2928d009cf314e43178e7786021d8a1f5ce0908260e941f54e759386152a739c52d1c7139a673485449ce3328472f4e6f895e19fc38e4e6d8656324a735c047082139a60c4854a9ccf1ffc4174e5d808e3972732c1f105c5398e35387929bab1dc46ea4e6186661e0412b83129cbf0d6c1ac8ade9cbb2e8c24884129cb71a6449d4e5986260c5c16481269caf1d3c49b8bb7178d39566fb86089ca71d3c5514e5194fe1b445414e4f8506083a726c17702da042a725c5550fc62382724c01711bd391e00b892c8173140427d80b901cd39163f687809c8702cc26684fc9c831b6c55c4e3f804e009400081089c7b0f1c3004e3b882a27c271cc3c709d138de1e084e8905320a40934e35964e21aa5f0c57f17c138ce24884fa90f315fc43c8c349c630ec45844e2f85922c0a716c0c7021938ae3c8878f0d762c32714c3af0821389e26384c9194106e60dc82469c4b14946fc4e23898a2a62291c0ef0a460fdc2864e2183e60ff47074e1f8d962b0270ec0a1014a084270dc5231bf138661d785ec9bc314846f04e17955a1b2c5554e1583b61f42709c4c509f9384626288889c1f006400a80429c1b011c1074e0b8cba116c3314e09808e10526bcc6850cb935de3c88d770f1932c62b287910f1a09e461f8d7919621a9c35c807702ae05842a584f11c0f127c6574cb18aca1e443c68279187e35e4658816100ee2cbc2a580bd138532c613c8565187e13b4278852d08f20f3403b8399196138161d184da9c07131c2648b029c030d4c6ffc2f117c537f634e8065122537ee50289cd161137e6077850a9bef077c0ee8ae09beb1b6c6044df38e962a8a6f8c6cb154137be15a837e9bdb03bc17241e58422083c0d281e49bd70ad43914de9916231ea588cb111269379e1ef8d469bcb1b6c44389570f3909961ad8359161108ae0e2832d055e08ac1324de38a622d9a6f0c62f0eb933a64ff8ce89bbf0ea41f442658d0e09926eec771154d376e01e848907d200344514dd98762135a45ac7d91169375e49a8b831bab0d4c3d04dd38ee229526e8c2390ced278e17a80470421277e3b6876b14b5276e02280410a19275e251840293a71dac54f49bf937e273e56286831565272e5628acb157a271e364865a9387062409d49bf8bca2aca110c221140526ee34185e4935326a455f8683155926de018802f05a926ce3b6876914c526be0c680f8935706dc1684055815201524d4c67d0d1a2aaa4d0c5db0bba00824bac0f505c925b63b68a5492cb01cc09d496185aa0b4c13a81d892ab14b44a5c62f0ec5251629689438c761d8a49dc1c50bcd00864cc8020926726144994931930224c2497c9a1125d24b64ce892c925726944954929932a24a2492c97d1249245e4b8891691e3264447848ed931a23b246fc97511bd236e4bc88da91872624461409d92da027245dc96d117522de4b588b6807f00b401f403592c600d243ec02310f90156016805480a300b40284053805a014a025c0a1009501260508048809b0284026404b806e012a024c0370091013601b804c813b259404e40198032027200bc0170139005600a809c8043275c010493393860082498c9bf004124be4ef8020925b276c010492b93c60082494c9d3004124964dd8020922f26bc01048f1939e0082476c9cb0041237e4d9802091b726dc01048c3938e008245dc9ab004122de4d480208127024c010409181220082022c0450041010e0218020807f00fc0104035806a008243ec9610041025604a80208083010401042cb90fa0b2a032c87d00c9) (ReplayFast.packedGroup 6 0x3cf40168f5f126100b64ca898d0026004400789b71e7a32cc17d892d0e9624f45d6891711be00b46038f630a363d2a016c995131a004c008800f136e3e6c79e8f35134a161c65982fb125a1d2c49f8bfb126a2e0c49e8b27175a24dc6018d071f0e24bc20389990ed2245c46f860312d601b401180e105ba0b7c07b8f61034200b44be83af1696011c6398e0904c2042434b8fbb018e3aba016c0130022003c28d802d0982141c2e483d507e61ccc3fc809d054a090c4944f9798062d2a7b0cf9f132a004c0088f610de2177a7b0c9950026004404e86f30bbd3cd679e8d070026004400788df0c060d8c2cd8f9f0f6a1ee43638f35004226544c680130022003c3e187bf125a24bc3a5868d1f2d341e27a80130022003c4db8f9b12f20bec17c892d122e1d2c49a894117061fbc7b08d0713493d867c483530ee234ac1c086e7032e3d82683c0130022003c4db88df1e7a0bec49682f9122e26544c6874b1a0e260449e8b27175a01b42cd8fd10a3625f40238f6305ba03dc3da813b1fa716e42a34fd18b36141c28583d505ba36443034d078a26341a7e7c34d0f693e7e008809701ee3e7a7e6c0f705d53f2e0728fc981c63c4a7e3c57f18693f1620380209f871b6c6ad4fc1854e1ce27dfc995131a12ac260897d075e3a727dec3d51ac93eee5d184b29f73134c43680b5035220327dbc7410eee2dea7dac7f300913ece29487c30ec13ec61ab8b089dcf18c47734faf898a13fa7d6c1ef1afe3e9c10e4fab8e02167c3dc4fa982da05bc3d04fa7852a0b027d2c7b90e521ed2659c0ef0a3e301a4cec29f03ed26564ca899d005e00c46594fa386fe1e047d0cbb710fd3e663a98f97927a34c43f54995932a17344c84f958d9634aa595c1db05d52be63df87b2932b004c008800f1f2a237c7cd8749006600bc01886031656008415a874d127a25046988b270fde3e5c33c86010b9e19444ca84050d9219fc39186070c12120c0ef8f1712d6258c1c3837f02da2be27cbc0130022003c7ca88df1f361d3449e8d311656008415a871f0d923e5a595c5cf132a180c0098011001e3e547cd896b12c600cc017802300621d4c49b893d126a2edc5938b8305ae0cac59589a50db63e643cf879d0ff234ac1ab8355091e236c4028f87125e25243c1868b0d12153c63d84f10aa62602595c06f0f8a3e82037c06f00da0d8c1b4836b06962cac04e4fa180221ecc3da8f350dfa06347cfc1f705d53e763b587829f370bb44db4f9980260044007876f1f2f173c4944f95805e00c47c9c2f705a93e4642081e29f1f0a34140837e9f1b0bdc1714f8b890612ca7c4c02f00623c5a7c3c02f00623e161a082d69f07150c33b4f818ed6221a7bfc96b12c6008c306860909222b7c58383b10bd217940e084671c4e135a7bec60509f53dee1b283229ef309641bf45198a3213ba7bbc24306513dd624786069ee7090c1b283289ee309241934f6f8f8a1ec27b6c74f17e20e027b5c57f07b613ea7b4c6cb1ab53d9e3f188e10ab13d9631887629ec7161c60385110a360f54714897c9ec325ac4b18f399e721e827afc55b09e13d7634687869eb71b844024f59875a117c2054f578e9e335e66b84fe805b00cc01684c10a3610ca43ac7e310e93d562a8877e9ea70a1c4024f51891a0e361c6843695e321b45784f4f85da08727a6c6d70afe1e927a5c04712f905261c2814906fd3d263df87b09e8f117422f8c8c9e8b3d0c1c0814b028e33027a1c151029a3302693c57f1a4d3d062c587b49e7f2c1c0bc8ade9e7b003c008801311853cee2b284f09e732fac3ef4d2b8ee234aa79bc88d086d3cae4988033005e3caa595c59516553cae79584f09e6b1bf437d809c9e67380c41a81c69e6334c438f4f2f8ed21b446c04f2d8b8e1d542e14f2b8aca230a794c60d01ca37da793c3690f653c9634680209e470ec41d48afe9e43127c2a545b1834216c40c087b49e3f144c2764f1d860e3c6e06d82d29e3301cc03886c29e2f0cac16b4d4589fe35143064f158c8210ca789c3e307ca2b82788c347069201da5a6c78f0f1a0d1c1a48b4c9e1f32c42b287910f1a0d0c1a2847900ed3c3626084309e170e5c2014f09929a3c1e62985e49e0b0c9413583289e071c745bb874c9e0305f42e14eff850e06ac1184efd864a0c9c14d8dae9dc73b8c2f246738d9619ca77dc33903320e1a758c45f1c9534263c0877f06720cdc22f8eb08f471e8c68487ea9dab15bc3c6879104f23b5403b84751de717042e5818303413b560ae81611da93b0617d8b5905c602ec1b080f8900f3b042f244078ed21a3436888070f3e101c30388ff12022edc490878106e21c7a203c6d10ed2201c3cf8ef3069a1e7434684071242247c629890117e62edc2f385e5185a307c3bf878103b6118c0a8825f1dea1d2c5088ef985f60b8a77ac03d1de9101e3b486d1100e1e742478407007a1e7c779817b0d1a3a1c38e8805117a3be42f28b19129e1dfc22f84b09df3123c22e84b0900f1b443b4868d12b2255c4ad8c5312022edc69885e70bca30b460f88070efe1e04743825f034a118c0a88dc7900220ec0e344078da21da434684070f3a25644ad8c531a62371c2f2440787be0f54368857d080e3a1c4fc892118a62fcc6a989f50e96284477bc5170a0d101e36887690d1a3bdc38f8407185a23cc58c8b83129e)))) (q (q (ReplayFast.packedGroup 6 0xe8c33847db927a2c9c49b8c03015e02a43e58a0f183e30a41ea83df0ce227cc1d184310bd2069449a8b83127a2c9c30185e1134e02bc055809f190e1f2c2e18a0f0c9615f43688c1f185207e43d2897107ca0d543ed4fcb86820c8a7e4c67b0cb53efe173899d05c93e7e00e80de9f0f0b5416881611f0d3e6e1688f89867a0cfc03b4f8784f201da75dc2831d753dfe3188b909edf1dfc3c18693066a31ea794cb4f101e210c27d85010dca132c2668f289ec70c1418380509ec311ec0b280769e97054c09d4f3d9e6a15d46838c0106861e3a79ac7910f1a0d146004f2b95d20d243c84f218982149c2e04ad38d2e2b4a788c79f17d63ea41428ade9e1f00ac01485ec9dd725bc4f288009dcb0194489869a9dab1d345948ca49d8f3c842a34eaf93ce005c00c8015122d2d361598b08801f003c5a64e81801e3c3a718c00f1e2138ae0078ec69c43003c7724bbf801e2efa6d9c00f1b652f360078bcc9c1f003c76a4d77801e35da6dac00f1c5535b60078e209ad7003c7074093801e024a048c00f012101060078040812b003c04a4043801e010a4edc00f13b5011600780449ac3003c6b646bf801e1afa683c00f1ad533ee0078db499a3003c6b04c4b801e312a600c00f18012c360078b0c9673003c59c4077801e01da574c00f15d12c2e0078b0a98d3166c6744c3f99d202bc0558cd095f32bcc6e749b788f20f324ccc00f1331269613882c09333145c4ed499582ae04ea4c8c269048d26360ac813c92f31214775466d8cda003c45d86ad12f2003c45d8ae9069226063df87908cdb003c45d8ae90692260449686a100422634495874d0cda1b442ea88f0931b0bb417982d301ae245a336c92b126a2e0c336498585a60b5c18281d89303003c020804316b125e658688c28cdb003c45d8d2b11b60d044bc86a70d5a2ba44c087a50afa230c09883270cda2c342a44981801e0d040218041069a2f6c0aa82e905ae0bdc0ec4979801e024c4948daf18d2356a4b8c58106ae1e924b5c7bf0f1921965af83e3087221924b1c4c10c5610ba32bc4ff091e13f2016c5e7127600b22e4c0e509fa05bc08345b58326171a037c1fb040a1834304810d02120a140b58fc8805f0714016c1c115fd008e32081fe802703dc17240118b6a10b2007c9b7001e0be44b8400f805a26444db8f9b132a26340098011001e0bec17b892d11be1d4c4a087ef0cae3e244c08023134a00bc3df8021056a19ec1bf8929069a1bfc3d94023930226dc0378199032e195c7c389791f1217247cd80130022003c17d892d132a263417b88df0ea625043f78935170600b44b5896300460d4c3b88beb0f3e0dfc14282b515be1f94583891b0d0a1ba24c0c9b700de06640cb86571f0e25e47c485c91f36004c008800f05f624b44ca898d05ee237c3a989410fde24d45c18937180600b44b58963004626144d283530ee22fac3cf837f050a1f9415a8adf12361ba45838cc9130126164db86571f123e6c0098011001e0bec49682f711be1d4c4a087ef127a34c401787bf00420ad43f58cfb06fd260632b80130022003c795406f936e195c7c389791f123e6c0098011001e0bec49682f711be1d4c4a087ef07020e1c1a982b5134a00bc4cc4031890e12c2017c657005e00c416b802d13221bd403787bd0f65195e01780311e2e195a4bec0471c123e2c2084657805a26440098011001e24bc4db8f9b05f624b44ca898d0ea624dc5db8cb90baa24a22e4cf9b0026004400789b705f624b44ca898d05ee237c3a98937180607142e4892f0d32179a2e4c0130022003c4db82f711be0abc7cd82fb125a26544c6875312821fbc49e802d13223e1c4bc8f8904560dfc494834d06a6269437f8af885bf061407c41ff8a661d72016c9b705ee00b207fc4010a2102760ed803381c20baa001c00306b900b60098011001e230c4db803313020be40168985098a26544c680130022003c46f89b71f36245c17d892d0e9624dc49e893518062e4c5e28bad164e203c5af82df013a182436381ff01ca25f42e481c10bce0834104867901fe0a9c15a8657198226642a98fbf0e761f2c497497d8d8e1b9c36a89a51332162c7b741ff932a26347cd80130022003c46f89b705f624b43a5893d178a245c04e8c3f005a261459386090d8e0b7c2628935101e2d7c4a087ef127e2fec49b8b931806384c2be81ff12fa06647bf86e70daa26947b78998987f0abc0e2820892fb00b44c28995131a004c008800f11be3e6c4b589630046041c08580c7018a195c1c28209052207047894657932a26344b5896300460abc15482051c6217a20ffc19702f63e241c0409d85be00b44c284c50026004400788df0e9624f45938935101e2d7c4a087ef127e2fec5e289371726300c7cd81df03ba1724709809d032e05ec0858203070902760ef81dd0b9213144ca898d12d6258c0118adf1e26223c0628cc109b6027408383b103fe06642ac8e810bcd17264b5896300463f2a16fc02d130a13144ca898d0026004400788df0e9624f45938935101e2d7c49b8c03127e3e6c4b58963004613fc6b2860701ca038c0ef8df715be0ea4432888d0bca116c32b8438813b26544c684c509b60ea44b589630046042408680e501c606646fb820d041e07141548f7e80db0f7c1d78e6a8067156c61f402d806600bc0098011001e) (q (ReplayFast.packedGroup 6 0x3542764221844213a23f4c06d175e284a338c68d18ad01b6338806d19690df6046808b0afa1f6a036c06d1406173450385cf14161fa450786c900d6023c2e884510ce20df4046808b0a5227dc63285af0fb51fa60368a030b9e17341be80af015a0234045808f0c6a1f3439e8c3f0e25199606a84f080db19c42948b2d0fd2283c2f08671015e02a403589f71fc201b44f985210c823392036c7e9141e199432189eb0ce21d541d78b2d140e02bc0568c9b0e7619e42f288fb115a147429b89fb00da279a64dc6650ce21d545968a070d8e31961be80af015614742e389fb0afa316e2628de68ccb1fa45078671015e02b469f89fb18ca316c33287cd0e7d316e05780ad0f9a1cf2596c7e9141e1784338837d011e01ac2ea85d70c52282c0888c9d165a114462d8a1b0d8e1dbc2f388f3170631b43ce4b2d815e02b4034806b19e6326a110c4f10442035459647e98fd232ac50b8a07080e286c1be808d0116023c7f18c3e99cb33941cf842e9a2f19bc2a24cab8fd2281c38a85e10ce20df4034806b19561e3433c86c10cca345c50d8afb0afa395268bc37d19561e441a089ef0f1a19e469f89fb0fd2281c05680a91aae34ac4ac895b120234c46148c1f0fd60f7c0ed89eb13e6191c182822499571fa47f18a068fd334fc4fd87150bc219c41be806900d617542ec8a0b0d8208844c2832b0fd2345c58c894f197232aa69fc51d0ce132ae6558a168ce30df433889f709da3fa41be867113ee13a41cd84ed1a7e35362ee80d5117534fe7ec8a031f42283c503806b06fa19c44fb84e907360f341d18c0f14162b6c33d86c91a7e286c3dd8a171376300c48f87eb17da27aa69fcfa1141e1b247ec8a030cf601ac1be867113ee13a41cd83cd015e02a465e8cd912b2256c4808d311a9a1fac1ea8d3e9f430df433889f709d2303c05780ad011a023c3e08fdb140617342e785f10bea3e827edc37d0ce227dc2768fdb1fd3035459d4fdb80d60df433889f709d20e6c2f083cd0c82303c3e087c709da02bc056808d00d2023c06a88bb0bba1b0c7d0c7130e71352e7d083808ce3303c7ed8c0f1fb2280c3388d4b13e60ebc2f288f317060df405780ab0b861f0c7f3c57d1fcb3f7450d4fe38f921f0c50b84071435352e03584cf1fb23f84607837d1a961f0c50d4c91837e32426a5ccbd1a962c9c4ad8fdc9fc30e6c1e84d4b815e02a4219842d0c2a0f546a54fdd9aae33643ce8a0b0ee23f744f746719fb2280c2678c0f06fa0234045808f00d61a3433d8a1714161eec2ea85dd0bb6286c50388bb07a2355c3388c29164e256c69589ef1fba15f47efcb2119d13f762ee85db11760234045808f0f4a0d3467481391ab2152a338c3d50ce227ec07a850c9fb3303c7ec8fdb8f9a283a7ecc5d30ba222ec035808f0b9e11445058c0f06fa02bc055808d011639c450b876b0cfa170c3e1857d143633644ab8bb70f020cc467489ef1faf04e42a54e718f92303a62acced0f3d2e561d78b950bca1d0462a4e558a5214cc57689f713e613141ef83af09f6179460188d49aab0e6c4db4aed93f6164475f4625901e2e0c7b586d70e821e72037c62513e601bc50389a7013e25a403585d50b9a175c59d8a0b14062bb41e680b10ede32f4274874b13ee24dc49a84c5075e300c5c1880f09f6221c2f487a107ae06a473887dd8fba216a697c5cd15d934861cd83cc8c4b01bc3128d210e9624d45c18a070c56283c5768cbd140e33646aa4d2180de18945768cbd1406281c4d380af015a02a404f896900d610c421983d5072e0e8c1e88b690e9e24dc49a8c031706203c27d85010e82133426580e10f3a1e84363834d052205dc17581ef13d617942f4867903821ce46508a0f0dae2b7a65ec0af015615f42e14b69815602a41768cbd18f2279a312c06f140e02bc05580a90c4a2da4218843313ee0f541d184c51a4223544458b93127e136c3a780c305da32f46974d21898a01bc50380af015602a427d84ff0afa03842e1854f09ae2e4c49b874f05da048465e89e680df269c05780a9013e25a47eb874b126e24f449a8b93164e2e0c407806f1a4227cc7ec89f7098a384c27d83d507c60f943388431074618fc31b84db13d6283c72186d10f4a05dc72a4d21901e2e0c4d380af015a027c4b483df18ba14044218741099a132c36386d10db61b943d0860d141e282c0bb869f1bee348439c4fd98c0613d46a18637078e283c33886d110853f5e3a58935169e2e0c045808d011e33a4055857d015e170c2ad89f7098a157c50b87690a9e15fc2c089a7013e25a43a58b7b126e0e8c5c98bb70ce2136447a8783029a11941318b0715be1b9c307828d1b9901be501806f1d693f462a38ce88fb7151467440b981b613b2037c74b00de24dc5c9860309ea02bc054808f0a9e27fc2ad89f7098a135c1d183af13e63f54216406f926a2e0c3a487db142e1da47e387970f9e25043f7893f17f6203c49e8b27126e300c4d380af0156027c4b485c30afa1e841a6835706aa1ffc402881900de27cc1ef8d750c1a02e479480e103b60b844f5406f8c0613d405780a9011e01bc785c4311e1610ca037c60309ea17844d380af0152027c4b4808f00d619144f582f11cb63f447ea842d07460e6c2f485e507a21a5c2768c7b0186036c4f3806f1df53f561cf84029fa307040ee85e91aca) (ReplayFast.packedGroup 6 0xb940dd899d0c8a283c3e985db11760bcc3de89e680cf0dbc501806d142601bc4fb89fb0e9625043f7893d164e24dc5c98069142e321c04f8969042a02b433c87930656328c7a2837f04ba019c64687db08ce04443fe80650caa20e4489869d04420ad430481a5038d019e0568069142e321c33c8793065601b4509806f13ee27ec3a589410fde0d044f78ca306fe097449b8b931e8a1e34262808d0116019c04787e901620b2409d88870ee2286c67482eb0f5a151a3f4c06f13ee0dbc50183a9076201a450b8c870cf21e4c1a089ef0f1a01b450989fb0e9624dc26289a7013e25a43fe87d9058e221c3b887bf14351ef6066811a8cd709741bf40ad86de280c0368a130e9625043f789371726300c2f285e705d60dbc50181110bba176c45d80b1037e01bc4fb83a9076227ec4d3809f12d20d3405689eb1e8a00ba056c0ad0152325210ac36f140601b4509806f13ee1d2c49e8b27098a24d44078b5f12821fbc49f8bfb126e2e4c6018603011a076c0dd860903ee19141098215141e0b943e986d5069a176c45d82d500de27dc7a284c5134e027c4b480c31982136c23180cd05a2279c19585c9169a0dfa110c6790e321e4c195837e80df01a450b8c8704420e6c33584ed1a9a01ba28ac2eb042a0b92037ca0b0cd601ac1b782211a420e8c50180af015201bc4fd851508620f541fb8a070f7a283c364867b194d1ef61b7806d142601ac1108d210cd602bc054843107ee281c1ea87bd164e24f467c47bd80d2285c05780ad0ff2181c50d86c70f7a1cf228ac06f13f6282c0348a1706de321c33584ed00d60884690839b074601b450984170a2a02ec59d88bb036e06ec4ff864513d61fa458c893d0e9a0bd467b47e984420e8c1b78a0300d2285c6438ccf0bc901be505866b04420e6c1d1806d14260dbc5018069142e321c0378a1b0fd223e42ef81b7037627fc640867918dd27fe1b78a0300da284c05680a9141e192c7a78ed491f31fa41b78a0300da284c03582211a420e8c3a5862b126e283c6018ca48fd301b4509866b00de286c27a806b06de088469083a3140601a450b8d4316b62da476a8a0e8fb71d2c59485e88cd701ac1b78cb5044301a450b836f190e08821b7c06b011e173c2e88451011a022c1b7854f0fb60dbc2a787e912b2173c50585cd140e01b45098b0113f627fc2f788f9141e19ac57c89eb0c7e27ca4ffc5cd0ba2023c580840313f615f41b7854f0fd225640368a13140e173c5058069142e02bc05489ff141e3f7450d8af913e610bc2fa896a960315f41b7854f0fd225642e685cf00d2285c046808b011e2c544ff8b00962b15f41b7854f0fd22564046808b011e17bc47c8b01941e3f746348a1a95db3f9450748c9964e24f45cb436f8fd225640348a170b9a173c46489ff141e2c041b789fb0b9a174c2e888bb0b9e282c0348a17011e2bb43df8a1b19b215f465e851b01ea03fa576c36f1d7e2bb47f34b018b9a174404784f5080601a450b85cf119227fc507806d1426281c50580af01521d2c49b893d17262c9c6e789f3085e0e8c1e38c8d13ed27fe05780ad011a023c35787390e7e1ef438948c98fd225640368a130b9a281c2e78a0b00d2285c05780ad0bde1d2c49e8b271192283c31b89f311f20dbc1ef86070ff21b1c50d87bd0e7523e6035808f0b9e17442288a0b00d2285c6408a1b18da318460648c980d2285c64385cd140e01b4509874b127a2c9c2e78a0b0d92181c1ea85ef0ba6174445d8069142e1e3433589eb0c7e27cc1ef89fb01ea14342d785108fcf065c1c0466b80d2285c2f7879306561734503806d14261fa43a5893d164e173c50586c90c12076c30388810ba6174445d80b1134e027c4b48ea303be0ad4178838706fe05b41a68f1305d603d44fd406980da284c62780690ba6174445d866b0fce27fc035808f0b9e346c46440698cd60dbc6798b1513ee1314035806d142613d44ff87e70a9e02bc054808f14063f843a5893716f62edc1d788f913e623dc50585db080622ec21685b900d21da43b68a1b13de1ec409c8b0080d301b4509866b06de33cc58a89f70a9e13145038a0300d62dec7f0874b126e2edc5c984d9018623e403487830efe0cac2f182d7193a0762679c6031a5d2c5658a866a99cb04e41934cdd8d06179a655c8bb187f02fc7e8466b8cd602ac0578c3f0b8523e62e985dd11f2280a61fc66b011a022c047806b187e173c2e88c6588a21f6a61fcc3f0bb6177445d806b18ca32ac2788cb58a4e3482655c5db0bba22ec50185d5140e31943358775011a022c0348067011e01ac4fb8fe1196a07646554cb598ca19ac3ba808d011601a4033808f193a06fc655c2d71fbe0d2a64ec06d14261d2c49e8b27126e300c05780ad01522f9c65d8b4b141e19e44f98645085e337439c4c658cd60234045808f017a3f42631c0f50a2130fe501806d193a284a335c06d1426318c50d8769187e3194501866b0baa327650581110d0632ea335c06d1426318c50d8769187e3194501857d015e02b450384070e96283c49b893518062edc5c1879d0f4230d436386db141619ac64dc5af0e7519ae1a68769134e027c4b486790cd623d43c085e50bce0cac0a8825f08c60c8c13289ee98cb01b45098a1b0afa340c630c5cd0b9e350262bcbd11fb930fe0368a1318c6286c0378c60965b))) (q (q (ReplayFast.packedGroup 6 0x32c26b6c0671ad9005e0338016802b019c00a401980ce00626b0c0671ac11afe03386be9adf019c6b74cfb80ce33ea625c067189530060338c00961b019c5864b3980ce2ce2028c06700a1014e0338052967b019c59e407780ce01da574c06715d12c2e0338b0a931b0c9c19181871319416e31586f720b30fd430f505780ce35ac00a8019002e011430f50558d4219da829c0670ace158c03b415f81b6057c2764ba7974e164428980f501ee1ee428384a51fa240d414e832902ae04f2828c2fd1bd9413e2e885d3125941360338e310f1e412e13b82d69c8f019c00c8e46a0931ecc823cebf05d53e260338f88a08b09d40b2834aa08709e413b82d8a083175c2ec88dea07f11042a24e4980ce0064724503d83aa0b5281dc4a1207315345ba8545206f05647ea503586ca0c8c14e87b89b6f063c6db4e859d0a13fa819c4ed09e2149c1e6503180ce15b42b88076a05f006c5ac82fb01762582816c5630a9540ae55390298ed22a92813cac90ed22b2a336c067002a0064336502580ce005c00a801911b5341e033901d20420d1c68350238cee177414d8246a043019c80e901f1b661e3c0b18b63153619e416b82d3037e0bec65d8aa2a03f019c2b4856b1c6236ca80ec0671e561e32224c01f08920922095c067088a01dc2b0812b0a8d406e07a82eaa0330ffc80bc01d01f1405638387b89fab06147ea501382b60682808c18f2009403e1d7840aa01b32e434188f70bce2b4c0a8825f1c95402e0988326a0130a5439c50078a4e13042e15005830e151a801c6d51d4d400619b82b306fd3ffe25783ad08153ff60e387e110753fee37d87b09ff310943274ff7929a1d646464ff5898a232a7a5c185017e3d2a7f9c2290cb93fc6695896702213fbe28e85069fdb0ebc65347f18ed61fc447b4feb835e08ca7f4c6db194d3f9e0888fe592ce37527f1c3af1fbf0f7c6534fdd88de11427edc54d0a8a056409d4fd994ba1a3452b4fd5817e04ea765c0670f6a3b2c3d84fd180ce00547104e359c6a33f27d0c1eb05c53c4e1b48f129eb3168c79fc7010f613c4e38187b29ddf0a8c3864eed80ce005c00c8015125d3b2e0c58b3c9d7f0a846b54eb581ee142a6b5c0671ad519ce33d86728e17019c0aa80768e131c2404d870a805f00a40174ea7807a3c4a730c76d1cc137963b78de49bef00ec6fb4dfb931e37ea72ac76d1d4d376e1c88dda92f3029c4bc4e33807a3bb26aac5131d6d06e614c81b89603127458045f58bea35524c8c1b51321379e2ea8eee9baf019c00b8015003223c216fc0bf05bd30560338c149ad7005c6b54dc9904623426abc01b039e33426a8ccaf0a89353602382ef0421350e1b182e29a8303bc6a84d3f99a2023400d8fbe9a5f007409d4cf981b633de18182d499e70bdc1684cbd836a076243ac875067532d606182d89957036c2784c9d83d20b8a649c381070e0a0c15b4c8785e6031c503874118b131b600d81b319a131a61e8843298cb06942f34c618dce3734146860898af313c3c14c3f8cf630860df8cba981b0ec45bd4be584ba098c1c34be184b60ada5b4c2f905a12d6e3418cb91922179a5a6c1b303b12cee3488c7a962b1b2c6e487ea96030e742004aed8d421e3250dc14b0701285e76589589427006c09d4a0f8f42282e0bb84fc940f0ce42a98782875715441d584d694070ab45a649ff8d2a0acc38f49fb8192066c0b78e4293ef13145bd49f3875e2dea4f7c2f10ea127ae311875e93cf1f944d3c8ef0b0925a619b8695129123e61da87d9016a136a45dc0e50b0213f23f4c4931c651f4e4078b8317c11ef60e782d6840f011c177820686fb1a34628436f80ca23ba088c76d06621e02057c33706fd02b624284930e3902ae2268544811f1d3c3b88dd680df0ad41c3406d886a1512035c6790fd501a61a08c9280cf01a450b836f140601bc4fb8067140e1754505806d011e01ac4f983af1d6a1f2c3df8a0f1d8a286a054c35506ae3d6a035c06d00ce281c035836f00de3f8405780a908661854216408f80d6023c0338a070baa175c2288069142e321c1be406d80ce281c2ea836f140604440368a131976019c50385d5141601a450b836f190e280c33c867b199a283a045c67b1975019e1b78a0300da284c03789f701161d2c49a8b83126e300c055806700d2285c643851b13e631cc33c878d12d61f2c576408b8156019c0368a1300d2285c643808b1d6a16443e58a1b18ae283a046c2d501763342045c0670a0e142c1cf80ad00d2285c643808d0116023c03588bb0bba3192056c069142e321c046808b011e30fa055c57d00ce0dbc501806d1426180c03789f7011e1d2c49b8c03015627cc5a580ad042b0e7c20040ad8a22141c61081108157019c0348a17190e146c65e409f8a361002033c36f140601b4509806f13ee269c04f896913f613143a58937127a24d46018b93175a2c9c4078b5f00ce27cc5a58c73075e0f7c62e8261191a136c303860d09fe3d640a7828f1e7d019e04786031faa0dbc501806d142601bc4fb89fb0e9624d44078937180613140358fe100d2285c64380af01520234045842f085a019c07084fd0afa02ac50787d30bba176c65540ab86de280c0368a130e9624dc6018069142e321c3e5878d0cf21a845f2406786de280c0368a130e9624dc6018603015602a403382ed05ce) (ReplayFast.packedGroup 6 0x109414a82a3228a0e8c39d862b0c8a19041a687ad225644b42be8b29220e1e842c385b7037e25645f9874d05da453c0908961017a33428a7c0bf01f2449c091514d93521e028a5c7ed022145262038ac6a28f26fc56843d3879e0f4c00e8964a28b108c23983d2a28701cc03a834a9ceb105c1cb83ce9c3f39d470f9011226d45063ab89aa9ff33c6c05c83031ff139d670f9011002e174c73a513d935244f45584e758bba025c73a801f0036437c09d9127227f01cc89cd123079939d62e98e751c3e313489c818f226d44f6561867b159144ee3c9831d0a952ca65688b29226544e62a48137226f0d7c00b5093a1e2424a89ac9ef147944ce4f78a4c9ceb007c00d85f107a231340398e750a8944c64d9877114c144be8968a4d15a22acc55e8a63158a2b2c15a86c9066224e2896c9b32127424c568512b98662b3a883c57d220e17a44798b19170624f43d08a4d13de2b3a883d107156544a64798b19170624f43d0874d159d44960c781870a9144561b58369002d387e70f9115224a109404c801b1d8e13b4893c155027544962e980991c3e007c00d83cd00e604ec7634c2595322af46128a76a2471094276512195622b246528ac2a22b174c88a511f9572292452f8ac1159a1dcc15a86c90cfa360288eca83098a2a4a88dca53098a294288cc7711715445e20b8506a22b387c04d8099003e006c1e88c4d00e604ec1b6859f0a91387e2e98e1ea22725643d0511195562a34554881b14d5387e2c48e1ea21f2b0455789bb1599424e3b4876f1585387e70f8ec7063a1e4c0988321003e006c2a2843d092a0f3403b84250c8a17040e6909298672b045578ab9159a3f0c61989ba96532ca44df5107a20e44343ed8e419c822b02886caab0db62aa2885c7c50b8144263a58ab8a20f1e7c4ac8c5317e617a43a58aaea20b43c43cf51038b12151287fc2d105ae0be406f4e1f8ba6162470f50fb860a0b427f4c9a915962adc55f8aad152643dc7f44e1f9c3e3b1c18e81310642007c2a2843d079a01dc32381b701360b0c13d50f7956e0f7c53850f38ede41fa878c7690ed62b1270fc5d306c6007c7638e1f087a150c24a83cd084a43c42e04e1fa1f63b1c18e879302620c841b183a30bba15142be90f3078601dc87b834d0afa26a488189a90afa0d3470f81bf21fe26fc2f6876917a62aba70fc27b054e43fc4df87690f4225644ad8bf31a621d2c70f871ea2072b2c556902722031e8461985e4a1ff23cc58c8b83127a1d2c5608f69159d43ee00f83d1189a01cc87d50fd9586022c55850fb8a960c742ec864b036e006c87cc2d105ae0c0c06f50f795922b445618ec5156143d65468a93194a2a42879c5d90c9143c621e801b0a8e0c8418e81310f261f3c31d8647036e424a877c34500ed36be36886cb1bce23c232fc229116e21f404a80931b5e0924494824f00ea09ac3b786cb08a21e4c2a28eed0afa19f43ce8957176e242c32f878111ea054422c8e4aa1db04c40b08326a1d7156c29384c11d9e404c2e14fc59f8a23b2805cf89201543a60918dcb00a9439e48588fea1cb077c36fc6df0c1142e600b90b8a1c711cc23b85caa1c30d1c35b878ea1bf3b1c657854a96fb2df43a850dd859221b286dc1d105b1436643d835c8a33036c28c50d785e237ba84dc3f7213543561b585970f71434e02182eaa1a3030c78f50cf81de147c2878bf90f620dac59e50cd90c2324a865c1eb05d543261b4836b0031431e2d785ab09d141663199058a18b16547a450c386d207ac80d50c186d603c417550598e0a416285fc0ed05d142ee1fd80449f9b0dac7e64d6f87fa35bc1af8361214942de85b90baa17b03d484f50bb831e129c15190b9802a006449550b7894e063c15180169c5b066471650b58e7a1cd413982bea1673fcc19150b185ee35fa857c3310cfa42b615a8d80a1570fec1fe8015008942a60ae81a0a14f006400a80171265429682b86150a213cc649e867d1e61428e0fa8d6d0a213e2e2088f8b08290b06112822304de0b02850c2f71f41427e2ec85d70081427666880df00e207625fec2f5008e1d4c5fe8108973f0bd40238b9ea13718cc30f50998a5640c42765097839e0b52095c58d02553d6e3718f5a9d733d1c75c4cd7898a335c3a550959a921ecc37d8fd0a127026c04c8077027a112c84882c30d7a09ea848c7330e5a09ea847c5470a8a04c422280769b630d0c6d849818ade2602846c7bf17f1422e323852d1721422617b8f86a10f0bcc51650858ee62952841c78f0f1a15dc718508186360c5c16382c9066a0ccc57f507f8db634ec3e8507d95261b44547507b83960b4283cc7910f1a41de35a8e30a0eb19ac5838f10a0e70dfc15682b50e32078c30450718ade25aa837c7070f6541b65df87928e631cc42e2506b864e061c09e5069905e066a833c345068601da79ec7cb1e79419665c8683167d3bc62ca8ef0a0c70bc451e49198f3e2fac48c466b84c619aa7bcc25f1ef1418611d8322a0bf1d345c2cb851a55417637886f300293d862ed85dd11bd019e0338f609ec7019c7b14f8780ce3e1a7cdc0671f353cae0338f2a9e7b019c79e4f3580ce3cd2007c067001d3a060338e809c63019c7184e2b80ce38aa710c0671c412efe0338bbe9b67019c6d94bcd80ce2f32707c0671c1d35de0338d769b6b019c6da4cb180ce)) (q (ReplayFast.packedGroup 6 0x15f44e185cb003607648a1896505da0b624b2d14f12c92ca65948ace84971ccc8d4919507a60f34039807504951e9e67687a68497161c2c48caf0b1a15f48a783a3236a193c2a589c3232e006c15d81eb04960a94363910f0f3a2f448ce51b58a963f548cb91b383ea0baa8d6c0151c4235ac175496592ca1d3449b893518062e0c3ce910d235a466a8d8c61705d546be3a58bdd126e13146018a8d152e26ec54851ad8db626ec55d514795662b1456891470fda23da8d5c425084617028d4d195234f15148c98c4ca34b15242e1817d22b946461a98a56a1d702e42a2919121d5468e74f83cd08ee15128d0c35314c1467e36d8d2aa33b297c1a9912aa3370d4c52d51998aca311a8cbc015027546562ad8c46a32715148bb9191813232ba399c3d323223e942d0859f0bbe06f400b81bb0dfa1ecc39982a4a32318ac37a8e9f079a0f3c3d987b900e601d481687330b42167c09d801b002a092c30b82a4a31f408c3c188f71abd454e8a986d10d962ad28a9cab70db62afa254c589095143d631a864107993dc614d829504f5387e1af8f70994b387c87a8a7d1506329454050f59c3e43d474789f722a5463631c86450799462e7e186890dc637ea8c4c8ed0fb624b28c3c59b230a2cf43d84dc38b3e1c046e151858b36141a8c1c5f1188d46060c58fd087a717c41e9517f8ac201da8beca87098a2a5a8bdca8115123f0c53f416582c6059416b5179958629d454b8abb1b9e2b228b9c2a30f612e765ce8c8ca2e3062c0c380c1012144ee3b68670a0472f1c52b43d387a6156c811512584de09c416b50919faa1532596d09117aa44f459650b78d06441c58c89baa1232abc5668671158d408e1e984771fc13fe604d836c9d1f29f44fb8aae9c3f23ec58c88cf127a1d2c5428c8d152933865438a9713ee2b32596cc03176e1dfc890499982b2061c09d43d38be20f4a3d7cf8905ad0f4e59683d30f260d0c1a2831d1d1e01da1e9d1250f5e40445968ce11ff245bc1e98e1f069a26641dd88ed012a24ac49790230c8218bc01084071bad408e495892f0ed202542be9178933340448b7857d069a3a7c8bd86c7094e42dc00c8eed0ed2249481185d51bae1e9c4ac890109f226648534ff986be2cb2670c7af20222cb41e98e1f074602ac590908f0a8e151404988ed012a08fc18e8e9f0f2610947769125125617546eb8407004219043228e4711be3c848488b19127a3fe46708916a24b0d8c59650919dc617a434681bf212200823d7cb2d07a6387c1a68c4d224a3f5c2a2917122f61ebc85b84a7003244ec2be83cf012a24bc3b491730c8218bc388517b8cee0c842a551718736024a596c5f11659408e00a917082e305c45844b2d965a4044811836ca2f32f4c723502387a6408c808858b22ef15142a38e9f0b96448a596ce1f07a6408c8bb839b1d3e024c2128b2ca2932abc5678acd22922ae2811cc4d224a45dc39d8545094e3f8403a90228e77313439d5177854637448115171925615f48b8517599da3f0a47ec2b50d9219f447e5173925a2f4c49551718f422f44496516f802a127c7eb516d96420e642a2516b958a29dc5658abd15f22a628b3ca6f148a2ad45489167145945a652c86d114b90f4e2f883d29a8f2b1453b8acb15322af41ef84c50d92351a8b3c3df1cd5459604682e6a2c72b3c5608a73152a2ae48b0cfc307be38fe67687f892df38fc4b75101958a19f456543d387a6387c86f81390732151418e8793202215f41a683a306be0d8c8498589217200648804399995e0e6404a4d518a2635428aed15d0a91440677688ed12521a0c880510f95662b4454c8a77139e3f7c55e4d518a16141c7e880f507f201121e9d10f07a6404470f836d1aa24584294915aa2c345843248425077613b406a8092a2c3175c86f80930b9602fc7678c17084a194a8afc2ff0ec145762e584ec9aa30f4c808910f06da0a8c14a8d511936456e86f85cb1d9d326e2d68c9a9aa3026c6a85159817e03e274ec8fb163222b449e875114e62a5474e8ab8a27f2b0c36d8abaa21f0f4c86f81870b96443c2cf83690032005489f813aa273296c52b8a5f1daa2972894c30305a5443e1e990df030e172c2a2846d073244e21e9c3d3189a44ec88783d31c3e44a28abc015004144a6894839b079e18bc2ef512986c63134892834d074644a42a2857d0b1242e400c8015125223b47628020a2530e8c894857d0b12006400a8e47079e19144b2915585e23922894cc4d0a89443e1af83d299172b14565914715322af453b88f3169e373a4b2d0932252451c3d0895917e61d3488743d387a63134892836d189a2b9439dc54b084f006400a896507a10f4e626854b084e025c1e9873b0c5e2b6c4ca87928e77313421385450e76453c2be8295054645141a683a3191645443d0895918a62fcc3a58aaf22a72b046528ac6a2a32b3c60587aca29f453c3b8876f14b5453e531877315891eb65598ac5194a2b2a39dc7ad0f19109e6268e1f0a96151439d84268b9702f48934427989a152c2a28369012e0f4c21384250afa0a7c1a683a30b9618bc323912f0b0e44b43d0895912ae314c5db9121229a0cac17d8b59205e0b4c07c810f229d172e626854b07a6109c21291450f9e172c0a981a102763f5405e82f9023d44b64ef8a610ee62b0a883c94f02211cee04b83d3084e) (ReplayFast.packedGroup 6 0x18ac0dc8b3507a60e647eb85d51b4a18cc31583a31652176446f892911da19cc0104da587a201d46d2520593761fb465c5199959a292c55d86db23313d865578a41221a466268ec92d012602540488d1c849717c41e8845303722cd48a283cf07a60e647eb83a323b24804125864522163d842ef8545037616244b282eb05f24702901cac113de29127dccc6116113d8618585dd1ec224b449888ed10fa22dc497892b12661da44fb874b098a1f6c2a98bdd126a07147dc8c7a849706e41e98399240217c459a8e75228a3f5c32591cb23fa177438484a90495480609b858d0a91472e2c58544a35f2abc8d78a7c9d0b0f7c7424d0f9a1e369a778d09315a22af45658a4d158a440436490ac9b4b3f5c2c58ef10a92364c3dc9015026e1b1c00b8e491dda24a40108249056a1dac33e8da5064546661788c08a217162c88546138bfa0f147c48325026243fa1ccc46d189a3e242fe8323064a1ebc09c870b047e08ec1cc41b98c2617c48cc81b90f260d24718846d07a6472c5e451c1a38203e28ffd1b509d947f6049809501223f128fbc40714ad184e0dc91f70be246542948ecf0c2618bc8c951fb83ea0b8a309c1b923ee14a476785f1232a184c32091939d3e46d287ac4271f7d184e0dc91f70a523b3c06a85f1232a184c87a90cb063217740498fc4a3071774495515d8eb2136a6a3cd47151143d68da90df195e40b604c85ca8933130c04c849922b9184e0dc83d3230640b4311862f1d3e0f341e78477236a13b430990f4a30706e43dd8cb123061e3287ac7550f6540b62f883d3037247dc8c9864121ea1f047d28e9f00e640b43d985a10b3e1bf48cb5193a3263a7c1e6864d08ee450c18291b505a5464e323919309ce47e617d82d5036e25828c9c425232613b42ee8427179147de0dc85f1188e0f44626914300ea46d416b81b7130947d616b82d1060e037a7a0c7c31e8106e62f881b89fcb3f945e351f387aa1fe28f8c9b30f0547be52f8967978e259c69551eda25a47a48bc4ff78a9e3fdc5e351eb81da3f428f4c7830efe357c33e8bc714b9479e0f28047033547966fb860c96ff1b6c5bf51e386a6293a8f0c52b0171477e0a58386a3b71e848ed919aa3bb35ac7e882e8a3b71b6c8e34b718e962dc470451d98b0e15128ebc67d0e3d475622f8e08a3a7030c16b51d1a026171288fd11f158d473e52d87d114b1473605f8040924f22b449351cb9faa152a88fd11f14be0cc456651c9959e1d2c49e8b271849471e1a98a5882e7296c5278a5902e629728e0c18d238147165318ad1220204428e1d16b159d47060c285489c47388c54451a7825e151a8c6c72b0b8d440e3688020a197163420b85468633112c88141739b9e294a093c319062605cc0934f018e962dfe1ef8b7e9d272f740a78b7a84970bdc4b241b9849646640dc8e69013232bc33ac445057338c43c941b98496466415c81b90f261e348bb85af1d9e46d42228e3083730ae4125919903720f4c62685d50a8a152c32585890b0e270a213c0bb00810ae6125919903720f4c8d38589195e152c33a83d1084e0ae4039864b1faa432a33ace930ca716bc3c642b9a31a0f42125d195049616348d18547084a108c780424b8372092c8e1919507a647142c48587238e19243258fc5084a17740498653078613b48da80d30cde19d403b82b92381194e62686530a95471e2ea824aa38b46542a291771899470e8ca858b234615142a38425084631342e1817d22ed3f1600a8eed1bae005c7e290b89a3b302c68e51c183d60a9268ec0151a3946fe2ee80929a3b3bb400b88ed1a3a00828d6c135012144ee52f8aaf159a44ec56349c3a35a194e0f582e305d60bf48ac424b837244b41e983a30496270c32990df232610941e68649231b01cc8c651a983a20b425d9c5870a0d2cb63e785c702fa0682329c3d1079e3134039863317661512125c1b907a60e8c32984250496464c2a7912d1659464e8c990df22b613b28cec4a1195d46367ea91b09387153c596424b8c96311c1e88c4d00e615142a589c3017e46c20dcc24b0372466482ec7cb15d9276e1e18e30935f143405d89da8373465412581b9231a1914039807508da0f3c8d1854b236a39a44e1801b20ba19dc12384ed0576326a20bc135135d06e620b824b235210941e981b9233a13b28decced1a5546768ce857d01aa177449588df11b624b48988e00a37714348dcc0f5236f177402051b58a8a456c2a551a98baa193a0dcc3d1189a01cc03a85450a9606244e18fd520ba19dc0dc82ea882f092c20b84771da20f342118dc307a6311c82986ef1f4a168429e8dd1235946762a39177017a26be2ee80908e77172c16b441787a6092c7d285a10dde46742128417230a2b9c2ee91a90e7613b405c80d5135e434a39dcc4d0e7619dc2a58299221d46a603983d101ba13b28cec3d304961bbc74f83cd0cee152c03980750372443e7ea82ea92cb0b94171804103e23f42125c24b2332469c4b2862b2332443a749d0df1d26456e0c485caa21f1e4c718834908da2ece2a58adb138525961259199234e0f4c74f83cd0a9601cc4e18fd5017a1cce8d8864f05ee3e4c10982e884971ccc8d4824b084a18ac32283a3165215f48a78965155e2b045668ab913761b6c5d94965a32a16348ad83a3232a16342c48b29195e0f442a5807500e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2aec5218a6d156a29fc54791091bae131449b893d126a24fc13e87d317262edc5e28b83101e2fec1d5879d0f42384c0bb8f5b1022477407d92270aa637ec914c68b066e1e02913ccc10f06053405980c8a3bb27345028a8f1c2605dc4048b6f14560bd402381e51c5a0abc6fd51d5957229cc5608a950db634ec27c51998ab613a2882c74b127a24d45938b83101e1e743d08c350db628244c98a6f1522291474583df1aea441462e518b8b0e0822882c177099a4792794c1d70f5d082610484cf0c6e18e438a81b90ab62e84590854509d213c409b84350a56144c06180f9209e3ca450c89e1157a2b145268a77153228d41ef82f5008e1d4449e893f175a2c9c5fd84130822181c8728109090e11740728aef09653ca631b86390186424c38a82a50e9624fc5fd8f29148629b45478a2b05ea011c084810d01ca237602382f5156a2734502874b126a2e0c49e8bad178a24dc5db8199231644147ad88dd0aaa118c8ea5105a20a1e741aa83770afe20245b781e4a3171e0c3bf826306e61e7c5f5918a9e5324fc5fd8935170624f45938bad0186466450489d1132629bc5488a4522ce28b47e383df008e3ca4209845d1f7622f417a810902f220143738606a33324d45c1893d164e24dc48586db0fa23f0c33181db069a08a417482cd064543fe59387d09ceb111c04a4e1f888e006257ac16521fd269e2a6846f1f120b2e70f8324841339d459086370c720c2c8cc904f0e9624dc49e8935164e203c1048abd158a29348e48a7715a22a647118b5f03ba31747c08d25016e0b2c0bc89a6841318e431b904f0e9625043f78935170624f45d68937176e2e4c8498209069a1e7c8bd8beb0f422bd455d8a4314da2ad45478a0705e21b8c2628581075648a257ac7a117d61e7c7e186e7141227444c98ac314de2a445228a0707be16041788eb9100a489c63d42098c7218dc3a589410fde24d45c1893d164e2eb45e28937176e2e4c849922b03b62bd43cf917b17d61e848ee8abb148629b455a8a8f140e0bc437184c50b020eac6fd8f79055e08228eec7d10dce28244e88993158629bc5488a45140e0f7c2c082f119ae3ae440280e118f60b947bc82f923b92bd657a8abb148629b455a8a7f151e0bc42628a0706ae0d543e983ab1bf60cdc3458948a4570b8c17582f90a7603e40bf8730a45337ec913c3370cd6252257ac7d115ea1e6c30451999cea18dc8ec8b011642488428851639f52462a73ad0930c6e18e473a89dd142a2aec5618a4b159a2b4453a919905e21d3449e8935054a2c9c5c184f50ff243947e183dd06ae1f7a73ac6390c6e15742b080770a9e489c7c481d71f360b5c17680c30ba2174c2138e7505d60d348b1874d126e24d45c98b8322f6330454c8a8f15221b6c88252278c6e15742b080771f12075c16b85d10ba6109c2888b01188a0112912c511244703d4910c5d10ba6010290fcab90ff22b0290ec019026e153290dca7f13ee2a3a90cc6fd0f6d39d673a81f6a42f1c343dc52158f0633828f7d1ef159d484e5fc85b92309484656089f71501483e02280410a1d39d614c8e74a41b2f4448b439b976e463a0dcc39b0371482e3f58a4aa413129c38747a7958629d455d8a9723421b6c3d384f8a40f265439d51dd94de29145cf8a2c8e631cc42e151db88ce1e028e0cb83101e451453b8a99157a46c67118c5c967f298c5688331167d46265e89145a3b61e72830cb6f03c539d6149827a9beb0cac13d4da5a21a340a57aca6f15ea2a0455a8a911b2b131462e4d598a8635625bfca430db6291259fcab3158a48145684917a2a61e7246fcac1159a481455747338a8a151c236813100ed184e3b78c088bfb33643658d9689cf0d0c3c944e58ed619f459f8da687a72b243658ad08733242c32e406f957e01bc522424b848a0ca20dcc1b907a6092c1cc847709ce414c212cf891b2a1eba1ccc24b073217c41e983a30a523b3c7a080d5084a18a431885d911be379c47680210ce624aa212c24b073214a476780d501ba0f4c7a091e1037217c459a84251d3e47648e08bc8884b0f0c3208f8900ee41848fe43998372092c1e983a30732109427285fd1d3e3f5c30985d900821cca309c64f0c2606fc0e591888c273e4c32745fd8bfa0f3e1e487ae8733092c27680d5017206e459a83d307320f3c309862b1d3e47648e091b08c270f4c0dc824b166a0f3c276839901aa0e8c30991a30afa162c2ec88ed004224ac7628de68c270f3c27680d501ba0f0c7c48077064608ec02091b0879f13b41cc80d501720f3c3098e9f0c9e014c8d18e690b12197c04982f723b9197e0e580170482079c15d8323059a0872309c4ed079e035406e80b908460f0c322910b1f1201dc191823f0476424c496892922da245c47888df125615f417a8df4879f0e6406a80dd0c920f0c7c48077064608fc11d91fd0b1645b21ccc0d501ba133c2fe83c91f363e2403b82ed06460c9411f823b026e24b4497892922da1dac2be858b1256197c60480210db61884478424b83720f4c1258477188e0f2c7c483250272184a125c24b084a17c41e742a5959a2b4455d8a97158629d45bf874a849706e41e983990be20f441e791451cea01d412586410c8e18bc15242c58d921faa152cfd7166a3d0490091fd0bba1c242548fc504820b140f882a4849717c41e7824b0c66) (q (ReplayFast.packedGroup 6 0x95e5e886af22a648dc8a78171228a48ec2be919b04ae19e45df86b90bf615ac1a48f8705ae0bb40aa85490ea6304621a9239126d095e91b86af229e48ec8cd91450ca2454c0b885f908aa38c42b484bb08fa10d412b43119a56294212bd1c70e9605ec2be8937127a242c593865b0cc630443fc87d104ae0a240d5848f23ca13dc443831113da45fc118522b8b1a151a687c90f12b51abe0b886af0abe33320b8d23702e2343c5678a6315a22b2c3b6922b03aa33cc2e7832b158a313c6d3522b9a1e48dc0b885cf149a2b44531876d15962af456291010d9242b28e7cbaf12193cde2a9855118f514262c3851b0a11343e2e78f37157205c456386d1159a48dc8988ac1239e18fc539922b03aa0bdc168832b1a1e373c6088a94a39f05c479b8acd246e44c452f8a49158e2b0433e8ab90da242b619890ac9e6f3cdc0b891cf0e9548be0758040a3cb27e44e087dea1eb0b542e885d321e9473e2e789351706454c6954c119822489279bd23722623cdc31f85cf24861d2a79bd23714c244c40b88a370e96296452e86d1126e24f449a8bb712162c9c5c1879f0f3a173c52c86d113da473c52d81df0cfa1fe468f865b1c6647241c884591e6d4726056848f124224043fc51638da22e1a20fc511083e142a0b8c5cf02e1441606e922e9c9f176c49643a58fca23141d243b782f20eda34dc1df1c9d12ce17a804701ca1d4449a893f101e2fec28083b782de042a1d2c411082611742594171a46e44b431b8639074a28644d189e1157a2b3c5318ad1158a293453b83b723922a640ef874b126e24f449a893f176e21c4593880f17f613e436e869b066247c43c084670d16196418983170e8a05140b88d248d372edc54c81df03b6298c4f089a314320d3419891f10f02119c345869b01c205dc1748adf05da0be45838a3520eb053c0a58c228d370f7c27f8ee91aea13340bd8df6876f2af431b8a770c72293453189e11346286438a85e112260bb417c85d10ba61d3451a892b126e24f44a08331008e02c407a8bb7175a2c9c3f7894923e24394233868b0d361b741db8381032e39860cc8b08876f0d341a8901b15be1f940ed8895160e23143068a071f160f641db469b8c12181c0ed83dd07b20bac6fb834d0fcd0e9691b8639074a2aec5668ac30d36244a5c2c55b23c11a6e17691a124790e9691b86370c720e945398a5f15722b0436d8a491422266c48982ed05f2413c51880b11a560cc41a9895912ba24043f7921f0fa20e041ee83d9032e37da1d2c74b225a18dc31c893d126a2c9c5c183a51486291451c86db0ff21e7427c83d50afa489451e43a58c6e44b492189410fde24d45c18937176e18e438a83a5156a1a6c489c5d10ba617cc87a82d48d370bb417c91c7145634ac1988111070206643358beb22c50e968969243126a2e0c49e8b27175a24dc4388bb70bc2491450489d1132629bc83a8a9107be3f1c8828581066247c46d08467170a1b9c3cd87e5118a238c4898fbb0d36102c02f8e610aaa0b241d291e4a0eb264c4e88a0912821fbc49a8b83126e2edc2e885d3125203d47df82ed05f2357c8cd8a2d129247c41bf83810332119c83a52458db61fe43e88fc321ca1e7401e83d5091e0d6c2be9225248a13e427b83e312f627c47c082c91bed49161ad89f90fbd490e49a8b83127a2c9c5278a5914b61b6c3fc84f90f3a0f5452992418afa48922fcc5f9037148fe5c2874aa47b2dac7e14dbb9b760c9a596cb2d0a9148ee8a9879ea45715f45638acf158233644ac8901245548e6485865a965b1f3c2e08535165948de2f78208a2df414c2a34e75a2de2c82572ce7515c948d62cf8ffaa46729d41ef8a96a41b10d433142098412157c59a513786c244da8aac76f1a05368e55f90d7148911562af87928413173c104909308aa2b3c56885d10ba624ac5ea8ac522022b2c5db890b1a3e272c2a784351fad269e3a6807505da3e6a22ad0930412454c4d3857d122e25644ab895b1202242c698920d1336276455c8ac7159a2b04827921f20fe19f4058865b0cba1c742408455072210dc0d588b4934f454c4d38da2961f2c3c3cf49a78be6174c2e8923305da3e6c03a89a723ba025404880930c7e4552919d1530e9a24d45c1879f069a462c869523191662162917d05309e1269e09c89a71641368e5638acd1582413c8c58b21069a153c6d1879ea3bb174c2e89221012a23c449480450122024c49280210a224772916d1b10cb548ae55c8a73158e2b046e7858715294836849857d2419489e2a385450262110403b51dd95f2429a8eacac319fa2b228d8c54f00d9462e09c8b211e0a2372869c5d30ba24884869517f90ae38ca884c8dd0853171c21485c48413173c1044e47802a391a726c4c51a49363e84788dd8aba45fa408cb010a2103fe00c8fd101fd0826408863714ee18e45268acf158a2af44d18a19041215f446e8d8f153247241ef8d750e9624d440788431d16317436e84cd1bee05ac0728177146a0bc47b682f906563c6a6c7c5990b3a42e41af85d10ba624ac09c8d8f203523765678abd0afa1d2c49a880f0b0e46c454c4811841215f484986370c7206e48c591d50afa424c40891051576290c5368a8f0afa1d2c49a8b830f4224fc5fd84cf0ab647842788a2b01860bd40238e4d11ba0432408c57d0b1216348828a05139a) (ReplayFast.packedGroup 6 0x22563b4893517062fac4fa893d164e493c4a087ef0afa13d428d87df02ce3ea41c0850706560cc460383f307de294407a80411c420d7c6c441fd93ea1da449e8b27249e24dc601879b02f61824303848f1c661f7c44a84f507c60ecc2f481fd242949465db8c030d2e179423188f4a42b27d449b8c031cb630b44a087ef176e3bd41d983390bd248540fd91dea49f00f401d860ca49b24dc6018eeb126a2e0c49e8b2718c230b45db8b930f3605ec30486070076123c925c7691bfe1f7a42dc171061a193c5548a4120ba216a924c5dd11d9491e586908ea0bb157c82e485b8e9624d45c1885b1561490e373920386aa1e7a42dc2f10ed210144c58a01139229f442d879f0dce2fac4a087ef126e480c0578e8ea47b111423e40af855e02ba901c79f0dce2fac4a087ef127e2fec49e8b27139228042be8a8d0fbe146c7d483851966141c51483d50c1a479610183b69d1f2edc5c9876914fa2724500898b1bfe154474784650efd216e49e8b27126e2e4c3b4879b02f63a8c304860703be123c71987df112a389c75383e3110e02d4660923d17b90c360b8864f061a2aac42d91e5240624dc60192112333149c8cc5211874633bc0dc51e5948a2ad45558f6123c932f61348cbca3cb1d2c49a8b831502424c56187a10f3a1b9c61a899313a2282449b8c03176e396c7758fb1940e3ec242dc30d156a05c4555864f1ec2216a8d7c66b1275216e3a58937126a2e0c8498ac30afa2914875893d164e31846018e5b176e2e4c2be899313a228245408eeb10b60bb417a8a2d235e2fac6ff8e1b152146be4c989d114120d343cd8ded0c0e2a442478dfe90b7101442d4dff8b022b7c58388a38aa63d0c3c1485b98062a04775893d164e31844a087ef127e2fec72d8bb7132627445048a071bfe01945838beb11462b7c2c08a9110b6455600581dd07ce1832775c3b10d2e179242dcbeb176e281c4c989d114121f8c5838c7b15be380c7d48179110e0e041988cb310b628b405a81069bff2a044c989d114121e6c30391e51dea0ec42a89210861b1dbc0b8830d14862aa47758bd522aa2aec57a8dfea2ab263c4e68a0518062edc66e89bb11ee32e40e2846302a22f44054cc7b0ede1e7405487a09dd72aa43a589371dd62aec7b0c55f0f9641e257ac34d238e0d047e58bdb027204c46008b35161a15941348af49dd71a0c4c78a050ede300c5db890b19ba26ec47b8cb904be070423181511002019442c88b91c162d0433086e3066208c2705c48b07190c363b781710c9e1b6c705830d1dd6340a6f4c76f0f3a255c4858bb712b2314c3f88cdd137632e45a0846304be05442448de907193bae775874b0db624d45c18d2b1e7a28da1c9c6db0ede1d345e78937127a24d45938b830ff23f0c247835502f602244048845113e078c1c981ad110d3bae4f4897314961d2c6bcc937127a24d46018bb7164e2e0c66e89bb11ee32e43fc8c611f86097c23181511de90c3620282f1061921de36d91548677300c5db8b5a861b1b6c3b7874d179e302449b893d126a24fc4a08bc5164e2e0c5fd87ef0ff20c343ba8d7900b2015c051805b0142029470e83871a5606fc195833b13da3e14168887701860be40868eea9af33f0c0bd848f121607740ef803b0db61dbc719880910ae227c69583931af2221a186c74d126a2e0c7e1893d164e1fe449b86db179e07740ef876f181215f41868f8714290c360bd848f12162edc01d876f1c66202442b889f0726221c1868d799066018c1188d788727123c27b839307cd0c36185830d19724682419c88d10ae20ca705c6db0ede05c45008a41235e3d84178874d126e24f449a890b164e2e0c3fc90e51f86123c1a68e33232222347e582290cc6382c1c88436a35f05c452086db0ede193c8d782f12485491623c81b8a48730242be90eb8a4e156c87584e8a35f10141788a7d139228044c586db0ede1d346048937127a24d45c98b2717061fe48728ea31f86123c719817b112a389c4048887113e46bc75387dea35f29f45588009016a0f9c27a8cc1235e48f62a883b4a47305f40a981a0906720cc00484370cb6198c3438efea46f156c79051e58e9a24d45c1893d164e30243038dcd22d7123c0bd87de9f0f242c5db88f723622d02608cba10982149c2ad8f210e621cb40be815303720684216811309d51abe28984e888ab42248a18cf284af1d34104c2f105e628720b8c5cf04ae1abc5658acf157a05c456286c9041218fc7c3914f08aa19e45df856b22d64764608874a88ab2b3c22a8e310ad245ac8ec8587160248927c3c20903aa05c41a08cf28413095c3578acb157a2b143648acf149a0ad410486791b55082612b86af15962af43648a4d056a08245318651080a2b3c4f08a1902e211541958e3108a61d2c49e89411a622c9c3f78deb21ca33f486b848309620d44577420984ae1abc5658acf02e2082433c8bbf0d7217ec38f87af1242035c5f98b971469095e2e78257158248dc52f86af1572454c1a98d2b12b2256c4ae89011a621fbc3e881db1f0e45fe0ea8f930ba62e642e884269f0f2b1c0b885f90ca2292415a871f0e4619e42558455065638c41bf83830ad211f417682ef0326110487a8a31039e0b3c29a811d01d624b212bd23702e2095c17b81d505aa33cc71885690ba2174c8da8427087a14545cc90111829))) (q (q (ReplayFast.packedGroup 6 0x5c45578acd0afa0c2c419925f152944ae063810690672ae45578ac10db62b349308769142227644cd857f0b021314419835515be215c89582311d4606bc7c088fea2571a0c32e9065121a0ce4629925c90672ae456086db159a1da45578a1113b244ac7e183b112b2255c480888912161f448728ea310662b7a92fcab915821b6c28d8f870a0e23fc92ac3d5243d449e09b8f0522dd393e2ee8e4e978704e48c58bc30652167412180149db70d547d844bd82e206e432791990979219e37283e50c0d12f60fe8171155e2ae43278a850caa2b343b48a49142227644cd9261097a3b6c52f8fe71baa3f9434b895912ae154c48080650ffa22e48938a9510ce10e424486e50c0d449e2c3925290cf131444382c9058e1f641d483e310cd448e1b0835f1c8d3b6e260925f1f12449c2c685891c8e090c89144bd959a1da40dc857d1db6111425e847d0a9e176c2a6812524aa297c1a98331178e259c4a386c710de19dc1148316a4ab177409c892c9db72b34542857d24c219543b48a1113b2266c8938a5f06a60cc48d785530aa22c1c932895912ae240492b925524a63b6a932c3530afa1da450889d917d61e7c3738adf0b02494c54a52619cb61fb492c5255980621c472d8801160e216456f8175062e3fac18a51af94be0cc42be86550ed228444ec899b23e2259c4a6894709261b9c6298eeb24a62a542c084c515be21b444682c9058e10e46508ea70752219a893cf89224e2c840558e00a24f237411f91238bb63394700c5dd12590c36829908e83fb05c4327830d03fa38043528cfb21df414c88280dd2245380670081fca0ab441403b4e4980960842700c1b902e246643274a1d85923a9a44ac0a3014a0e122a0c547015619942788417224d07f618681710c9e07f444a8a43143a1a840dc90ef0e9624d45c18af50f421dc42a08a58943b287425e925e943b2aec3b489ef1c0224d450e8a58912b0c3482e88948e53005472445418d4238c415c8d07161a1ca411f854120a9455624186068a83150419350ef8d42111425e856908f93e0e8aa8db121dd22560fe8171061a193c44a8ab11482130492f876905e238043a68a57126a28765c187a1069a498a44ac1fd112a292c3b48a3b13d226c44b991af05e62874659874b147a24dc49e8935098a1f4c5db8b27170649646308f82a35f1da43a68c09126e24d437286e7176e2e0c92c8f839bbe1e827bec0bd05ad2256178830d02e2193c260925f03fa22542c3858d0b123e0c3a68935101e24f45e280a1014a28544fa89f9041e1da42628f7d18113e0e3a689351706375449e8b2724ae493c49b8c03185a46bc5438a7914a21da49288e5b1f8e30243d086c7069a0d5c56f8b07027e33ec03b823f1f063c128d7c74d235e44c43b48eed04863e241af8322a35f24dc601893517061e849308e5b24a922560b8874d12821fbc186864f03fa22548d752639f1245561928323026245528d7c74d126a2e0c6ea893d164e495c9278937180630b4260925f235e2a1c528876924a2396c61a87a1069a0d5c56f8b07027e01dc2ee8f050272176c49851af8e9a24dc60184c124be498c72d9255235d498e3a689351706375449e8b2724ae493c49b8c03185a25043f7880f1726130492f92610ed249543d286e524a62a5c6708e131e8a21d4583838102d62b7a930c93d164e495c9278937180630b449a8b83186a1e8492a8ddf976e49447d841fd861a41740fe485b9ef219ac2f341fd90b605c4186864f03fa290c55d874b05e2377a92fc6a3037248526efc57d080a494c6ef525d9dd62c1a6efc937176e496453f8769140e25043f78935170624f45e28b93131e27345028a8f0afe1604262921b160e37fc416889d05520d541c28dcd03360a3c107810302022f746ef8cd6a43729fc1d88551243507f642d8171061a193c0fe8a4b14761d2c49a8b83127a2c9c630893724a22edc5c9876913d226c44b9857d24b249349298beb1bfe28f292dc74d126a2e0c49e8b2718c225043f7893724a22edc3b48a0724b249344008b0717d6218456f82b702de0e1292cc699066e3682929c51b0a0e142c1f780f50bba483a26cc8f50a9e423a0fec74b02e2193c260885b0afa0c3449b893d1282300c59387ef2422485492981fd24ae495417884d8a4af077c3738608a4ab0d348d08f8906463624192823f03b21c2c16b44d9927a2c9c9278937180630b44a087ef127e2fec49a8b83172646bc26c8a970afe495226cc57d0a36141c26c83d50f32181a92aca87152e33842c08f45161146be4a087ef126e300c8d74ce1950e0ec467091e588ce179226ccbeb249e15f427a851b1966141c3ef8a3307aa3ea430691e5070907f626c81fca4a70bc444ac0a5014622541c244d9926e494449a8b83127a2c9c6308c031cb61da49278c2d176e2e4c9268beb1bfe492c7d482f1126e24f459389410fde13628aac23f00ed13666018e5b249e30b45db8b93080a281c1c28381160e31ec198889d22aa380c443880d016a00241f3860d03f6179c3be84d8a42b1a8c2228e218aba11f244ac0a501460d341a9838713da0cac1918d89064a08fc09c88dd015622da0fec93724a224d45c1893d164e31846018e5b185a10140fe82f10ed224d45c18beb13ea24f4593924f112a29e42c08adf160e286e4a087ef126e2edc19c8a1b0f05) (ReplayFast.packedGroup 6 0x50e0f384bd159a093c52f81fd0c8a29cc0b88aaf150a0ebc3b48ab9142227644cd857d03f22dec4a6894718a61d64480886f15a62d2c0a184d71112154c1638dc682871da479984c7034a069c304879b092642040ba814296f7297c3c280ab16f6380276ec6091cbf0a343cf44bd83fa15f46c7823d8d4a12f210bc6b700ee17748d3892c83cf05c40fe864503f2085c84981e714022724554910d14d608f455541e7842e424c0fe864503f2079c4ee8a1515762b0c53a913f047b1d2c49b893d126a242c5938b830fa21fe47e1828d091e38cc1ec817b101222345b78c970356078a0f3c23d042e07f40f3874a99330cf48d44c9588e215120f3c9371806484432281e71932414c49b8645220a01dc6bc84f101b625043f78c95054e466c8438d5f06fd389e34c83331b413256332857d0c8a32540e5903f1251326632289371806484415e893703a235e464aca6f156a24f45938b850ab6014c274851315220f7c64c860c83cf24dc2be8d791822414c8b78b210a8a489c0988137125201dc21e80170576079c0e584f101b6014c64a4d79976e300c267857d0d063e1c78786db140a40345364c11867a20a60e88cf2847b085c0b881fd0c8a08f450089c9155244345358aab0e9624f449a8b2717061f443fc84f91e9d0e6e6058c10847b05c410b81fd0c8a20a411e874b126e24f449a839b18062c9c5c1899f13ba285455d8ac314ea2a1c5308c110fa21fe47e187d7075e33243438e26873724dc5db8c032046424c0fc839b19ba32e447b825f1db90e6e49b8c032046424c53787d718e609841cd423d842e424c0fe864503f21c543a58937127a24d411e8c03164e2e0c4cf89dd142a2aec5618a75150e30443e887f91f861f5c1d78cc90d0e402a11ed023126e300c11e85531cbe1a0c7878c7313e235e45364e5f926e300c775857d11ba2c84504899314de1f5c63982610ffa20e40e381a3244e24a211ecbb711ee1e0c537832b0fae06fc11e48298e2a093c414916b133e277450a8abb158629d45438a610fae0ebc3a58937127a24d46018b27170633243e887f91f86389e14681a5091e3bd47138e5ea2d7093c849874b073707e449b839b1dba408e53f8a8113ea25fc6bc4edd926e300c76e8f0f18e627c45368d7914dd3b762a9893718063bac49a8b83127a2c9c43886830efa28244c98ab514de296c63d87fd249a31845a5885510723b740e382c70625402e14681a51dea38cc713ce271d2520a641489dd142a2aec561874b054a24f449a84f5164e2e0c3e887f91e9f3f0c146916a934f1fd445f80491f1520a6038857d03f20cf40e889a7126e08f42a78b2121f1137e04a8450847b2e4c5db88f7141227444c98ab514de2a041d784df01860b64176925a84731cb439786a5047233ea10bc21719f61a94397872d0afa08e646e85c70467054c2a34217842e08e42be81710bb606e435b88dd00ee17748d388ec842f08e40dc8217226215f40fe864503f23d3c119874b126e300c11e8c1082871d142648f33034a069c304879b0dce0c6c18987ff028620a211eca8714ea1f5c1308a15133e195438a86b7047a01dc233813f1bf93d3e829916f0a8a111438584f084671d2c11c8217226208cc0fe4cb5837e32d2119c1b90afa19140fc86b711ba01dc0558f4f234e15f40dc86b7046601da7bec19f0a7508ce09f88dd015624d45c1893710e22edc32a8547024a0d4c088833124b234ac34b8317062a0a2c0d782330bba216445b887d10013d3e09f8937180615f45278a5112ee27b41d792510fb6179413088011076071c0d191a711b508e610b857d02e207f411c8ab10e9624dc5db8f4f01562dec9244f4f8a9e408a11cc2170afa05c411c84d980ea156c5d080ab2196172c81942398afa07f411c84d901562dec2ee892e89b308e40fe81d10afa02ac15e871516f6177426c4b7b83a2151c05e8f9289b307e401f88f1126200d445b887d00863d3c92d42398a9e313c0fe81f90c8a085c898824f047a176c11c423d933e277450a8abb14ea2a1c53083af0fae1d2c4fb8b7b126e24f43a28871164e3ccc0d281a70c121e6c24986e7063605d43ef423983a20af412791310afa337c13d823d047213647be854d089600540b390ef20161d2a877cbc714b1402e8058bc714a1402e805893d164e493c49a8b8318c224dc6018c2d175a2e4c47a8697075e38ec925924d17d5402e5e38a4e89b32f1c46d42178afa05c40fe8645042e19e4352830d0e9624dc6018bb709b2304455844d98cf21362608ca7518e62a1a419d00b00ed085e2be81fd0372085c35bc4bf2429085e35b821704363e6a25ec33d057a12f235bcf89097a01dc46e813101562c8419382450082010c5cc44bd847e074413d41fd897a1cb40fe86b70d6a2c34718879083fb12f439681fd02e22abc3278acd182249742be9237106530460fe8c1114be2b340b884bd0cf22abc55c864f0d4a33ec7f3813f149243bc5668a8514be28444cd9261022246bc4a3855117062c1c9324c1183fa2b340b88aaf0c9e304425e86a519f61a8c09888dd1b773e246dd44bd9ec207f40b88aaf0c9e2b3425e8c11a4ba20cc92e857d15822ae436d8f8711fe487c1ea8c10a4bb2ae456086db0ed228444cd8de90f3a33b490f4833950a05c4524864f02e22abc5668ac10d062ae436d8ff114be)) (q (ReplayFast.packedGroup 6 0x32e456288251366049c8f887810a9e19e42a0487383b62f3a412c82515a20cac65c8bc315892096568832b19722b142ed8f8908de1774622892a8cbf2ebc4a680a915a205c443b865f14c6044433c89cf024e15060dc8540824f05c40548ab315a22ebc4a68a6302221a6434b89cf066232e44d98873157a2b3c4d18a191512281c63d87fd104a20e4594864f14ee07e43eb81c7000e0b1c0d38126965322c454489e113461914526913305e224dc49e8935164e203c9298a991c4632a45af82c9058e10e458183a907c621a232fc17101522af45d7894d10ee24341858bc315ea197c396872f1e322ca454485470a8a04dc238807704ee0b5c06d81a10b8d2ca656889cf21e21e040a8833715662b3c4d18a190aa231ec42a88b118222ca232fc17101522bd45d7894d15a2273c878878102a20cdc4868abd037230cc267817101522acc56789a314322e148758e4b146a29dc32f846308be0bcc74e8ad298672bd4568830b13462864544855118f621544588c3316532b145678a4d22662ca449e8b2721c930ce5448ad1139e2acc5678c118c8a31c453b4b2995a2154456289cf21e22acc5679133165224dc1d484d11f0232ec0d482310cba198436e843697872c84055918290ef2b442a78af5178e21dc5314baf81522ebc5674af595a22b3c87889cf18a121de46e823f0bb61774672892a8e670a6c192459d886a08a433141fd99f61bcc6e841e78036037a054c17103fa191405481e710ee2ae45398ac10db61dbc57a8565186615f4152907f12b2240427c8a950b3a1ccc5e181b921be1cb456d899518952f0e0ed84e90a062e6257ac1e710ee2b043b78ab903fa19145398171155e27644cd80a903f22a141d7855f15ea15f4152907f12b2255c62989011696179490f81a50cf21a1c1ec8b351822297a57ac17103fa19140f3887714e62abc54283af15821dbc55c89d9133607e45e18a5f15ea25644ab8c5312022d2c2f2921f0fa2069434383d91823071c79988351c5e221a57ad19f14bd21de0b881e7015207f4619857d15ea2aa443b8aaa95eb2bd48a7857d23112bd63228af50e6715943998f3495eb157c3a5857d126a2e0c6088ab50ede2bd43d04c118afa24d45c18d03126e300c1528c111501340e53682a514dd30ce054855f0f9635da608c06918e52f0e054855f1aee1cce3968b348d4727d41d78e3a8a7f06fc0618f92854b1dbc6c54217961a14fc1a1823f064d079e82e80a8828715a45868e31105102a60b8814303ce02a4557925d159902a60b881fd0c8a050c0f3821721260a94054910d1a764442054c6a3140a27344c78a6d156a1d2c49b893518062edc5c18ad3047223dc65c815101511a8e84986b70e661a8a5bdc14b19251a8e548898313f21a8a35bc97b13e229bc351c6db0f3a37a471f421783ce050c0fe864502e2085c0b886a284731a6465d825f1b41085e8498da5212608e410b8a6d156a29fc3418c70847344fc681421797a21e743d08c350db61b9c50489d1132629bc540874b047224da0f3c6b7042e297c0a18acd02e22abc0f38b7b1baa256462992110cca393a5bdca5f0a9e3f9235bc1710d6e050c0fe864503ce2ac43b48a6b15521a8c546873387be35d43a580e1127a24d45938b830f420d3430682e183b60b8235bcbd1042e44c40a181e703fa1d2c49b8c03061a1e7436392110ab613a427880dd19f601dc2a082bd19351a8e2ad91d91d3e197a10bc1e703fa0c3410b465f8ab61aba190c0a7014227e41ef8412842f08f48299263106601dc19091051b7606e20f3c14302e207f40f38ab9042e2aba26cc21d097b07ac6b54217959a2a1425e8a5f042e255c6ea4217950a297c3228a73075e300c5db85e50cf237544ac88171b2a2a542c38b7b042d12f656687690c8a29cc25e88d512ae1e841a68e4f1b2a2f0c54a44bd847a1914539876911520ebc6018bb716963bac2f28261097a256440b8d95152a161c6c744bd8ed228444ec899b0f3a1e843738fb0873702240a590cc83cf050c0f3913107361d2c49a8b8323421e821cdc1e72262050c0b8839b097a1d2c49a8b83238e1e821cdc39b14ad08e6601823918e512f625e81e72262050c0fe8645061a197c03b813f17a222a43ce87a10dce13646ea8a5089b30ebc3eb874b005224dc49e8c0324a22eb45938c731c76493c34c826509b1197e5e8824f226222a43ce87a10dce375426cca5112ee26d44f6874b1bbe24da25ec1e7028607f43228a4f07372f446ea41e78caa05c40fe86450e2a12f44cf8a15156229d4543839b075e1f5c3a58261126e2e4c0f38741162e3a4c2338dfc83cf05c425e8ab10286079a25ec1430ed21d2c49a8b830f420d34931830d8d4606e435b41e783ce1d2a11cc6991bbd079e49b893518062e0c90887a1069a1adc931414382e207f432281e7155e29cc0a18ac104722a1455c86db159a1a0c1868ff114bd0c3655c86db159a1da4539857d1af223fc4ab84f90f3e2a541a6918b1822414c8b792270e6615142788137125a14643858053087a197a11ccab915821b6c5578acd0d0628444ec83af1fda30cc4dd8fdf091e05ec47987df169e0a343e84143828615f40fe864502e208e482980ab0a8a468c2229054847307f42be8143047205c426c4239847a0c320a1c57d0472079c2be8143042f176c0dc88dd042d) (ReplayFast.packedGroup 6 0x2bd417b801102862b0433d876f15721b4410c834114be34ac4ac895718a6242c2f3865b037e10d48da82d4843305c4016864b19e600b40b880110f2635ec3c88ac7158219ec324864b03a2086441980770b5e325257ac06d157200b456386d1002205c4324864b0abe2194039829b0572297c33c8d2b12b2314c2f3866d837e19b2419c1bf03a2179c03b88f3097611e45a7925508590e4e8ec847123521b020e1c65f10c901b6008855f038605c40168649080a192c0fc8b290e9624dc49a890b170620cc8a9839315ea0d048a7879f228a466c2be806d1f912ebe0df8cf2965b43e400d81391df920ce0b8802d0c961924008855f10ca01cc15c8679184219b61a48cf28537157c03982b900e23e0c419908f053609142c4858d0cd92ca65948e31248a38c425d8341009e14d42af842d165a11f433c8c21236a33da596c43d0882100a594c55f15eb1e4c33c8c2119e521962af8ae90feb06e4305c60b0f25197e29a830301ae067c6de460b8abe40747188789097648f2284c5090f2514f61a08b350a1344a406b8ae8838700440b8802d0c92070c3254393a2a628344ea8ab7145e2afc179876f07263022186d01f2039070e0e1851b0b0e445c8cc41c38a36161c65981c304730bdc2838adb073e177c0db8cd08387146c2c3855f0a8e47642ed84451c620ae43568ae90e1604bc16b81cb241d056e1958cf28153410c8294011805a05c48a4874b02b602a454c8ad102e22acc55e802d159624dc6018be7037e48444a087ef127e2fec49a880f127a2c9c6988bb70d1a27844d18a1922921924202864b03f21f3c088823914c62a247118eeb16be004451a82f309b20c3470984fb01ca038c28489ff0386400a284cc7b160e201445f86d509623c0a186c4050afa0c34127860b0326442226cc553190d0c3663d8b0711ca1fd42c2804d076d00461818535009e0c342be8e1309f603841ea801102410c3629a8303061a3e6a20dcbb70f02281c443833706fb1ff40d48839038d02a649b8171005a19242c3815b15662b445658bb70d1a192c3e781110472298c26c854f0efe02a4849415b805a1f3c0b8864902b608e6293855b170a3b3c27480dd08463bca0adc02d02e2452432484050c96056c2be85870b12163411c8ab715522aec90d85088473452411c8aad15622a343688af4847307f4093874b126e24f449a8b271706203c92788671c260bdc0708239204e44c43b48c1f1dda076c1af82e88473300c6168bb70f3a1e8436886e7141a2b2411c8dde82b700b43e7817122921924202864b02b62adc5548abb14fe1da41be854f0aa2142426c841a8a131da43468a7f131e2734502874b151e24dc49e8935098a2e4c5db8d3117061f4c92c8da11a121c7439286d906e237fc3d044d99642146c29e8547061a04c47c490f882b700b43e781712292192432f815b155a2ac452b86d112ce2bd42a7841b1519056e01681fd0cbe1f3c0b891490c92192c28481270e9624dc17b8b9310ca10a40ad84d9228612ec1688b2d037e111489e8cba89b3056c0fe886509b22ca403b415b82b605741694b2980e207440d08cd1013205f400e85492196114226cc535009e067c0ce85c100ee12d40e882d104e21362432c54f11ba33040e88cbe8a1300b432f87cf02e24524324841b10ca1d2a20dc51b0852170420d85091e96151a432c93d164e24dc5db802d02e2192c32f82f70c9244c42a788dd10ca074407d808d05a2142466f83d518522b22432c54f126e2edc6598a1f178e28ca32fc02d0f9e05c48a486490c96197c5568ab10da22bd44328a8c95eb1da453e84c50e9624dc49e89351a622e0c3e989ff0f3a37341aa8e8e90cb146c29e830d1f1233ca32fc171005a452432586490f9e1d2c49b89351706242c5db8b9303fa197c093886515ea0cac7c4833f09762cb421a8445212644f48a9914d0cb62b0a57acb210e9624d45c18af5212644f491d8cbb069a06fc192813121f12bd659080ab23fa072c12290f921da0b5a432c54f0aba23746608f8903a2474a32fc51b015214f4186909324763e247cd87af069a0c0c8c583250262037a29ec1d1039623749138b2123f90c362ae84bb0b8107f65418407150d049e5498407152d02a62ed80a9164217748fe40a98ac2157446e8f8903a208fc67290f8805b3d8401680a9024e16242c690b90576191453b8abd0b0e2a641ef8acf0afa05c4559853d0e9624dc49a8c03101e210c9088c5d0d8e388c8f084e900a6326c33c82f710c900b6054802d14c62b444d981710c9e049c5598acf175e44cc198894d126e24f449a893f23e21e046018b27101e1a64908858723322a6453189b3157a27844d18a191512388c32f402d82e2193c054812715662af45678baf2266253449b8c0324222b3c8998935101e24dc56891990b12163485c8587153229342be8a891c46384c27d83e3005a0c347c481fc805b2acc6018eeb13c2268c50c90f1139e281c44380b7005907f61868243064e20cc2a1813103f914f62c4858d2172153c29e856111ba07f457a48778a5e02e2432c937127a300c59385e71b063092412c72d18f5197e44382c70592300c775855318f622c432f8b0313762192396ce0321ba2c0a093cf61024d197e1d484d1110e0b241638b028a831e443968792824f02a40b88ab315a22ebc4a6865f0656)))) (q (q (ReplayFast.packedGroup 6 0x93604c80970e19070e123806d108e18fc8ee85f3017e3e4c17b80bb0b960b942a684a11ddd02fe123863f108e01b400881c315922aec56186c914ea1ec457c874b152e24f4593860707aa14448c285b90a8e02fc8ee41c3848e18fc00887b9049a070a628c94d0221070e123884700da17448ee81c3030e40142a6855d08a1070e0e18010849b026c04c8247108e44b403685d30be609346798f93228626942e581610a8e01dc2a78c509b07296452e8a4f14a62be452d4d798ab632526aec8dd0a8d34ee2dc8c069a6b2374095854499c3129481d446f817e35742a6846f0a8d321e2f9854d0a8a172c2a78f170f0531460e9874b126e2edc3c185ef1be92cb649b893d176e2c9c8f648478b9e091a275c435138d10a61f9918484f717cc168426b8b9e321c13d424780da0044325864903f2091c135842915762ac43d88b2d0e9624dc49e8c03121633844234429802201b4123842918a21d2c49b8bb709d5337e916877e89d71ed415190c906d613aa628c701094244b489e874b126e2edc6cf877e8853004412387b084d7156c5d091ab085205f41354847908e30b2596cb2d0f69211e5588b270d8e1824564847f0e0244b489e8ac3224200b4632865b03c6211c1c64c2d8f6a0a8c6164b3da27a31424ccc4a10a9a151456d8998965b0a8c408841f167a40ec7e842478e962cb4008806d048e192c49e8b271576337c36387ab0c12076c7c64cfba1421c3266fc7b921aa0da47764b2d80da33ec5968cde9a070cc452b4cfb956e2aa452c868d19ef313c0884b2d8022091c036864b165a1eac3a58937127a2edc59387030d8e18240ed85db09d6145486091b6965b0044123806d0e961ee449b8b2d176e2c7c2a780ab06d60da4275d02509d60442596c76d21aa0da48124b1f8efe1e0c1988fd889d7005400b8f2511d9091e036864b03f2192423f8247225a44f42758991163e1b1c3a58937127a300c4858b27165a2b2455d8ab1158644845828b45005a33847e4838d0356078c423c84711712cb6036824719bd2c7e0368649096a091c89e912d165a2b2455d8ab115861d2c3648937127a242c5938fc919fa10d458f4cdfa27a44b4596cb2d0a8a10d43a58937176e30fc3c0833114b130fe5db890b0f02357c32d86c902222972596d12d0a9e30fa4c8c3f31b7d1cee87e8ac889d701b412386bd0372192404c826b8ab62e8429385cb09d5091e225806d048e09ac362827704f233cc325426b88f61512123c44b00221c0404d80990cee17744c8824704d61cec2a6406d8022162c0368011165a337c7d28ce586d6391a66fc3691f492cb60088b2d246920861b3918b012101b6008858b00223e94008806d165a08e431b874b127a2c9c1b5836910413356237854c904348d43d890a7002a375c00b80190d8e2082668c5f30e76151a64ac54709e2061c2e54c878ba60932015cc03176e242c015406d80da00442c587c51f4a32061b58369246a391a638c3691c8d2096163882498972814622c32113e1106e231825f02a2392c268841a80db0044596806d188a167c2d08363212a4122622c0110cda01b249dc687127500ae3b588f7137632e43418cdd0056118c195815104be0c8c63d8229116219747a886608a833114535406d80222cb4036854121c22c32622caa914fa36545464541990241dc2a0482189f22492395caa914d613e4546423386d6465c00c882080db2cb40368011225a162c39582330a9e30fc619d235186530fe627918e846713042c58429221614d411985b08e57004459682390b161d2c49e8b270e562aec53a8a9719aa13e2395c0110e9624dc5db858b00da44b48c7854f0a8e00440368b2d225a30fc11c874b126e2edc8c7854f0b1648d43d88fa50e561bf40c3910b0b8e00547be813a8473162c5fc82391022461c91a86fd0a3603fa61fc0110b162cb42ad8ba1246e151474f84f10b96061c0be918d0f6d30ce3d88fa50dfa30b61b58eec984b044452b48118b36062c0c388110a992cb63e2801095e70edc02382b69023107c40849cba2ee1fd62a385cb09e119b61b18fa4872701c488242398b361ec20e1c369002905c617c82d280db00443e286ef0b161ec2016cb271a621b5430482810e3d00460b8806d15662af40168acb159e0044324864b038619b4562855f15962acc5678239233221dc1d18a3505e63b5211ccacf0fea298c8a789cb0b0e146c1c9823893972a245598acb158a19ec55e8acf13c2268c54c8e2322a21d2c1d883a9126e24f449a808b1216221c593880f139606a41648b5f116a10da1c9c3030abe47641c984711c611fd66bd8ab315962b1433d83410fea28d41798cad037e2cb23facac515962acc1818c3f05a119b60dc8ac50d92157c59a82b9229e12ec23e8435239e3f220e1c01102e200b4324806d159e1fd457486791566192c0e18a3505e619b465647f58abe1fd214dc16b033501b60088171005a1924325806d155e2aa4556829b15562bcc51482f30e9a24f449a8b2717062c140ed82f718492bce1818af3160a076c5e88c259a6a3f0a432c4bb08590a6e5548aad10ca197c14d8a2914ae46441799118910b22147e1456b95d215ac5858790982315a4833878e978708a45a24b298272025257ac5690f1920ce13a82710439036606c8ece84332ba43c9406d82e200b4325806d158e) (q (ReplayFast.packedGroup 6 0x2b0c8d08b14817f13141d784f91fbe23fc348868f017d259e1178967227a266469d8b3f156614547f84d298a66303a4ccc06d1e821f0c3d889991ddd2cfe4b3822f00da2cfc3238c8b080e07f453883af1fd1322e5448a77075e322a59fc96700da08bc4c8cb3f225d259e036899114fa374454684c514ae1db41178aad00da2acc6d2864714d60f7c6948d270b021b4452b876d140227244c5919106623fc469589671ae21a54349895912ae154c480887118f6183c7a98312932301b44c88dd19e821f0c6d3c7b10e061c04615c36b1d7e3f445ac499180da3694323822f1a7626444d0c68d080e2a246d38a76932308bc0368da5060a191c5498a83223a29c487b8c2f132230ac4d0830501d603345ac821305a930ae4d980530bba176c6e89171200a030c2a78cc118562c7a6e8c30506da07ac5ac883322b235724c8cbc901c226426dec4450aba151269dcd3b14c5369e8a58d529b4b2d3c0364d79837e32fa69dd1f714b92cfe2038b3f157d34d629b8b669a2f2e4c7614cfb91e62d2a617c3af05a60b4406181bf185d31c60d9804298673b4c51e422f80da18d41178643169f0bec2ee91f91f7e176c213422f80da1f341174b3f8db63e1c4ddc8ff12ae1f447e181db069a3be2397ce251a7d08be036822f0ab614a42e084e90e5e06e2117c06d0c6a19041178a5915522ad453f8a6d1576237e1d790b6845f01b431a822f0c86190446f8af513762a5c5688ac3133e285453a8ab1098a0f7c89f83af194e181c342868711fe02fe5c980bf191926ee4dd8a6f14ee293c6198a6a93772bd489689bb15662a3428a9111232213141ef88ff1ae2221a4ddcaf5075e26ec17d8c0f0a6e34fc8b381bf1f2e229a4ddc68313762a6452986b91fe126ee1d789bb11e62d3c1ef87f9167d2bd65438a51150229f4544823915e930ce3258af58d063fc24c8cd4503b60b8a05fc0bf09b5237e28e8727980e141c58085688d732a6436d8a908c9729bc36d8a768a2b4434559423995021b6c54442338aba10f42a2422f80da1f043da92350f621bf439381b9045e32542b18567046508be03687c10f621bf4363923504721ed431a864118660dac88a90c91bae429c00a892511da24a449883df0d063fb20a1c5651aed03ce35c8af4817f053c7b3406d802201b405f80f302862b1c52f8ac1045e145431f8a730c962b1c5608acd0cfa2ae436488df125b1ec45fc8ce11ddd237e52f87730222253c487865b086a20968ec85691a75192e566867d15721b243b98a9509f20f7c47f8bb71216196c32e84350c96156c2a2464b959a1dcc54284c51b4e0c3c71a45698a8a40dc2a64515817e01b40a1911f045f36ec00841438b9e03ce05f806d045e2b1c52f864b155e2b0433d877301e6093455c81430a8e15142e58435138e243462985e7037e3e4a0a1c06d045e02fc5638a5f0c9607e40a1422f817e03cc036864b00221c0c3808e4706d634d4038851481e7004403680bf14be2b1c32581f901e608bc6d280bf00da2b1c52f864b03f203cc0a1c143045d0b0e484891c845f2abc560867b15721b243b98acd02220cc449c894d129e237c27282b318a634c4487822f17ce1c744e3845d09020e3445c883d038d03ce079801100da209432540f3817e00440798ae704f7435463887b881e702fc557806d158e2b343468a5f0eda153c3bf913b129a2b345578ac718a62f9c1d18a5f0eda192c0fc864913b2266c00885dd0bb61ee44968d7901622374542824f075203cc12382c71ff903ce49680111322430c07942479c222a5210dc2ad0daa24e205fc0bf002201b41238cfb043609341618d770a8e15143d584a11d7e09ec0ab910e858702fc2b48b0d00da091c10d824d19f6075c1a385d105ae0b0c2f7c5cb0a990b0e250845084f71e4c5df85fb04f5086e05f821b0a8e004467d85451a2e368c2f78793132a005421e8e3084f7055416b426b83aa3e4a10dc06d017e004467d821b161a1aec6d187b105861e2c2f9826a84372c3435d81d30f621ee43c58f7104d6086c13d4dbb8abe1efc6bb4cfb80da091c6de864b1b7615142508eef19f536fe52b808b14b936f60368247017e00446d28dbb80da192c0a180be90530d1c4144da58a8e345c56d8995027635ec3c94da386d21ee26cfc3e519f9345e1b587b8908f026400e844702761532337c27502ae01da123c06d048e173c3254247908e345c05f8247061903ce20f866f01e63f42337c5db0082107a28ac66f212214526c5c46323c9211e00880bf104b0c3412387b915ce0da41b58c151fa22e62328c3a91049091e586878b105102fe0368847017e194420282471592267c4ee8a15157629845258ac30d920bc415a874d127a25046988b270fde37ac38f8cfd21ca11843408483096222f445f8805160e0d440a44c87957e37ac522424780da362c1238847190d334617c80f8990f0934896874b0ba224dc5db91e9190e153c2508cd11b1f450c2284d8b8022091c423806d017e19448968d8f0f720d346c590d50e9617cc49b893d127e250487a8bb710e22c9c5fd87ef05da0be48f4854f12de151c6688125240e0cac18a831701621e041638da30cb219f41168a0d156e2a4c51786071eda065c7534d8f9322107c23792209b17296452e8a3714b61b243a582b51e61070e250870c817f01b442380bf0386) (ReplayFast.packedGroup 6 0x1f3429984c10ece3d8c7854af59332162c2be899505f626842e78d46934314cc4a149958f9a1e8e31a8ce686670ccc3d187a715751e8e55489990b162af42c685891bae15f47f386790d1a1a0c55b8ab50f9a1e8a199c3330f4f1f242af87911c622cbc80e89990b1a2652199c9990b1616242c6857d06662a6454b8a8d214e3f9c09386790d061f3454887a38de63f12199c9990b160ccc35bc76d0ee22b42199c333098a26642c585890b1a15f435b87a31baa25644ad8817111234c46ca82c9058e1e9c4cf89dd156229d456486651c0214cc1f283e317da328452588bf056a1fac46fc7230d1e12c23d3cdd512ae2edc4ac881705f63e0c198914d1cca0a7c73f8b588f4726642c58ad115662b2c19889a10a662fb45a78ef08d6f0ccc4cc858b0afa1f3417d8ce71a6a353c3208b4f1a7e06fc3d190030f4e3ec467d86b68f472b445598a7711be2b12199c9990b1615f453c8a890ee20d4c57a83330abe1f243c68a830cf21b4469e87a307be28ec7e98a6495eb26642c685891fbe162c544857d150e2bd40fe8fe70f9a1bcc33c8fc59f8a2d3a811c5dd12c1399685082e51cca176c6e8501f8b96151a806c3692141402e7e88d6b16b140160ed8ef8a00746445468a6b0f423ff65ae8d949fdb0bfc3b34e118c863842602c7cd0c8213046024fc585763f124cac54b15b626527efc01500323f7a7f4c0150032005c4924fdf802e24c27e9c64719891f063e08d4e9f8b190c39b4dc58a6a13046e24c8199021ed27d8d14f23813dbe72a8f6e962b19ec58a4f9985e23e62707c7c91c1d03fe00d80fe87271c541c94fa58f9643844c490789db71da476d4d09814e34227b7c76d1edd3c460528f10962b1dbc58a472f8b9a1cba7cbc76d2159277e4ef91e89f1b277c8c746258afe1892707c5291c1d21e61f288789aef16e46bb49138b9a244a799c0291e653e0e00c8fc49efb3f448524e919d2243a27b8c075209930ae1518c2a884b01d42124f598ed641927a9c59b20712e9e1b18ba681b314ac06c43938c060e4a5d9c51317653d462c890ce9adb07d46b64e0b8b163d2222bc4571c15112604d8448871b115c1c64f4f8f2e44c2033c27900cd07865838c7b15be07845814f4b814602941c341e18daa07843044f358daa3e3c3044f318da62b7a727c3550dce1e924ccc9991c9d3c967df8f1981d64882777c7891b7238c2769c4710d813b2e911850a9d8707546794e9d8db63e04747c9571ab5393e0368e4e9cef14dc7084e4f85f6339c71a87630cdf19bc7e94e3f89621c8a71ac5371ced38be55e8ab5156e454c33e8ff09c230c243b34e0195a22b2433291bd185137fe2998c3a9beb1f346734d778b7635dc2194ddf8f861d726dac17f034135de218839723292ea67b1843283fb07f453e466f81be0b4c16a91430cdd2c3614b871281bf02f40aa80de940b0bec69f40ff81ea3efa079cdb501e638c2036c06d01fe26663e4855f1aed1f1e13b82d089331f246944423856a19ec2fe43338f8e4384586907881ff03fc397806c81ff08bc07f806d0ab614a44b384231d3e06e423c8499234903fe199806d01fe2aec52c876d045e2adc4cc863d14861f0c3d886c70b9e42bc55a499980da0ccc11787c317522662199c22f01fe2aec55e8a590eda2adc0368ddf156a454c33e83330c7a37d2199c06d01fe29641178ab7157a2aec6ef8ab522a619f453f876d140a27344c78aa91bfe191c5368f87075e247c4ab92050ce239bc38e8151066612b4132879e9bff03fc52c822f156e2af455d8ddf156a454c33e876d1beb42b45214ddf845e03fc55d8a7f14b22adc03685cf15521a346ef864714da0ebc6f4cf090221377e0368da78b9e2d3a4e5c7b10e0230b2211c55b2332108c7968ba102fa272a6d2c127080e07f453890f71fd9363e2ee851118c601023adca9315062ab43ad8a709917322c5594847933e28545648ab114ea2a5c05f866595921b44568441f955a1b445594393a2a61b2456240ff80da0bec07f863d122503fe03682fb083e08bc33280ff1b1e1af456d81b90726211c2ef81bb036e2d6477c82d506d6036c07c4847908e0e8486485691791363e2ee8b4f0bb6191c8d18ba90eaa13bc06a842700862d625d4cda70f6919963328b3f8d7a26460dc89678ab614a4274466585f617745a785db0c8e468c8fe866501aa2ea48294811802e455a20fc06d083e1cbe31e82fb1225130e24a846b0985107e117806d12ce03fc20f8ad115922ac454386d10e5e191c53a8b3f227a3fb41ea8fee8e5f107c558822f1592259c07f8ad10da201b43268da50a4244f428383d50c0e23fc60185e7037e0bec397441f92ce03fc1178d3b13222ab455986d1083e204459fc0ff167d204611780ff1566369420fd13d1fe103fe036822f083e191c39387550f6a24b43d888111eb20a8c07f441f80da08bc3268521083e141c2b483f307de3b2c3ab8dd10bba363c8a04dd1884e25824c8c22f00da34ec4c886471ba244f44d08abf15961b6c7f84dd193222cfc4b34d71875e29da59fc06d0bba191c11785db23fa318c07a8b0108022d642a680990426172c7c94991845e36944c8806c92cf08bc0368967133e28545648ab1150e2a5c59f87c30f621b1c05f8d2914e92cfe558822f159228544cf806d15a244c436880bf14ea191c5258da5227a))) (q (q (ReplayFast.packedGroup 6 0x3fc16e86170c621734021857d205e17342ec85d71bce4104010892b084623b216ec0ff0baa17642eb80430b0e162416e83ff0b5a3054598861e8b5b16b482b861f01260a6461c45ada4120a742fe42dd81fe010c2d682dd0b9a17542ec85d70a661d8c62680451fae381c5d44c4d886210ac01f8c4d1fad334e04b870e98fb1da463e879c972b1b2c5a248a99526447427d470f9c5e0ca22d6c5ad0b661d722d4ca8915962b145598c7f14ed0b762d485ab0eb9010e07f870f0f9a18a43ae85330a3a1d7c45485d5212617342ec85d705ba2e541ff909f1bce010c497892b11da187c3638f8712ae322e651879e85bb1f34314809b012a1bdc25c918b216a0b6c16e8cd28e1f03fc2ea85cd115244f42ec85d719162e546f3809301220084497892b11da1c3c6d790571f0e18c448f87eb0e51322e07f85cd0bb2175c04a813923162c842a684a1093a322c30f82db0ebe16e43b1494392862a0a6a7c3fd1fdd351e56587eb149926ae66e89aa9a3729c43658a6e9a1f385c5594b9582722e545904cd58c3a1ce2645c6310c2e40ba638c23b064d2e5666a8d1a96630a8c3874b0f8ede2c3a597c6cb0ede19ec587c65b1a1e356a56dc019002e41924d5ce1914dd266604d80991c3e15124a1c6cb150103fe07f858b13320d8c7a0464b86ce0d94481439f8c9629b20dbc7cd0c8639da07fc0f30b0e266428e8fef073e06dc5f680fe836f161c4cc8fef0a3a40e4580855d0ac223742a68f89027247d40e6804481e706dc07943ed8eb628ca0dbc1b70a663dcc1f644a98cba2afa1f6cadb036e14cc24c82fb165e250c254834d06be40ec2c484b5169e1c2489e909307da25944d58abd15962acc5268ac507261fac19d891e93570bec91d8957176e453447a832b0a9e0b441698e750b8631c4760810f16b125965688ab11592292c58a8ac2895306dc29982fb0ec6250c24c82e305ca26ac7c4833d0aba12ec5a6808d05aa03ac0878f2d0b123e0c4b28b0f0772110435e8e2087db12d41f68e1f09512c3e12185db065204e48df4adb836e270e2998bec926717442e980928bfb30e404941bd8ba2174c04a41b7837a1f342fe8933036d26ae1928323026204e465e91f4836f34d45a782fb1a7e06dc8474995857e099c1388322926706f4423c7cd1a9d09065908241046e489c04945fd932a06f60de80f28be7295c52c8a6314ba101c53045b78cfa17f20dec5b7037a16ac2d48c0e8b6f16dc0de857d1266351c4d581fd2126049c423891712b2255c17d8c53102e24045db85f316b644424d5c7c9166124ce2db81bd0b12176c499903b1ab217747eb91fc92671f242b545f395022ad46ca8a6e8b6f16dc3978ce68b6f06f449985b70b5e0bec69f85f30ec524ce17f8d130b5e372a2dbc1bd0a6e425402a853716ce0c042db8f1902412496873865a91e31da45874127824e2a3a3adca2b145e101c51445df8d1a2e520dec933115223c46459153227a424c0fe8847165e06f41a6835f0f3e0bec4ab8bb7229a1dfc195854f1356151470f85de837b24cc4788adb1152322c384909303fa211c597875b23fa06f40dd832905d62494171475ba2a644f41cf83a10a9a15142a7875b0efe25344a789011a62270c3f591111b4a290a4e1c2ff13860b9425482df0b7634d2499c8a911e2176c2ee91fd0272462c2a6844b207523c6478855d0b9e174c17d8e8d1e15249618082de91e32c842e785d321a617441a68929124a23c44999161125542967d48380908f211c55d50958612372a597c13706c23c1446e922a91531f242af8c9f11520d148338475165e171c2e092010a6e0682848c3630f69423e4b08adb21394206565868d156541fe11c8a7ea0f3264c4e88a09161141de4c589c914022c22832c0450082144281bc0ef060240dc6f642bb857607ac112505d96962ac2399c733064d3dce3208c3a9c4b1cfc39a8297057d03fe71282fb01fe34fc0db90030ba247e465e80df1ee5415615d8224897b12f41734d1385fe344a7eec54d1fba151a3b2c2ff0ec928160df8a04a09b0a647e54fa186be3e82824d1750ff140fe33d87eaa0770d7c1b08f82a073141c580854497d303bc5f44e259c4a03bc1808ded0b3244dc7df456b8ad622a281bcc1505cd400e020804305cd3f161b18c9c9f63482c5644f73859e0c9a410c821120507f60fe8a7e9e173e247cd82d303ae037c1654ef19fae24aa746c3071cff3e247cd82d303ae035c03b4e65a46a3bb2481cd6b1fa2240a717cf050491380617f8dca9a8b0f8c3034d3d8b4233ee1b387b4982300f401c803b1a892c4e4078e12915330443c6424b86ce092a3d3c7a702723dca125c1370496208604b85a11042113490e47a78bb646fa29cc3e307650cce29c8e8c824f049c54641fd83fa2a22079c9990b1615f41998a5314b2294453187a701e63d3c4548a5d0da21e744ac88171b2a293c57ac2fb134122a64ca87a79332162c52885890afa1e9c52c8a5714c627b44bb8a53136a29847a78d3b15ea293c6ca8b1311aa205c2a888a9176e256492c8edb0f412bd63208cfa866726642c5833301e62bd455d899516db173c71740f38f9203ca57acaf5133215f44ca8dd512b2255c40b8901176e0bec4d08b6d1a7a365454b8a93066236a42e78a909a7b29c453a83311b52173c5374b6d94f22a0c5b68a6499f7) (ReplayFast.packedGroup 6 0x34c43f585cd227919462628af08c4f162c0898a87152e29845648ac313ba1ee41a685cd15621d2c328893705da0bc46018a4b0c4e3a32612c1430f7e162c59b87051dda04dc64a8d5c8c4f189c3198933a27a2ac46398a748287162c0a183690f6917f68b98bf888df19f42c58bb71216347c8d889c686cb313c6d442418e0e1ec20a1c0970b161f143df846f02862b045668ac70ed619f41208a5f0222253c48783691b4640541508ab92036271c21a8fda848311bc3df8143159a1f145638ac10cfa1dac2c583650bfa09046c28ab9129a253c3638901121e196c21a91d924260f5467e439d8b16151c0f885b90a0d050e23787bf0f8a025c2c583691b461b1c150901b1266050c7ed839d086a162c3a58c25126d367e6598a3305e6367a612d225184924ce1b4846f0b16368c150901b0d8e40543df87c51a860bb46cf90c3157e24cc75f50c38f8a1efc237858b06d240546d186c70542350c1768d9f21862ad43a6893d1a622c9c30383d521424894522913d0fd5430e5f782409b3f162c0898a8715862b2455d874d126e348c60183d50a0e146c53a8c7f244a2ac2237c58b08dd09062c58d1f1b52153c1958240996f24dc49e8f03176e2c9c6cf8d088b43168465b50b78c623312857c16523e942b60b18984827700547ee8fdb002a04ec2284f53911613fa26fc09907fa137c21e8f529edf062c0c381f116e92b6e00a8ada9e6f395479b8f6ea13b28bc52380cd04d5400e1b590c9002a400a847c36b119141966eb8b9706d62324515501fa03e09aa82bc5d912c13a363dc836b17623a342b4504b8bb248ba823c1d50c014106684871c9d2f3f5490b4e6d8fd639b486b47738ee621b416482c71d2e1dcc16482c71942003442088b9192e08b418790d703c509a61c58bdc849309a4124503b83aa0c0c16848a1914220ea81cc2b30d021c7a81aca0306fd40be7438bcb0e3e1c747a38a029faf0d9c3dc4fd586d644548649156858719ec3b986cf045a1fac1618b44919303b44644faf807a00e47d789c08ca31d3c49b8b9312821fbc7a28bcb0ee62254601893501163b546648ca91ef219427d9c2c70e593e0e0f7905885631a04158871e9ef700f401c8cd7138137d653983af155d050e04d8df50286024a7b9ca4f18fe295a75fcaad1f0e2f52237c0970136368c1b4846e99a30b8c66882ea88df3afc17582e305f211bc07c4f41912a280c583832d06fd3c661968b06873b0e747ed4b9997321ca2771c32b21ad254e01c89529c3f175407f4de7875200bc66e4da58c66379a68eca7118e62ab20e1ca79150629946e78a7e8227070c089858b0f8a48da5d0cf9300a107c670f854c82870da40f882ea8227162c0e18ba10a4e044c05e8ece8227044c2c581c31d52050c2ad8ae7015646fc6d28ee30746347404885dd0225347600b8d1c9e171c0c6d141538c0e2aea089c1c30ab6162c2938ba11d52050c2a286bd1dc632bc0dc8099096a12742e1843102a606840898ece9dc746640e14e2f83a6087a70fc49d073a3f725d9c24d176504ee0398441012204ea120c2411ef532561b381371e0930fe15c8e3120952496028842e882f18cc10f424b8496391a0e1c4170b9e070a20bc1c30ab6162c0558ba1082e162c2ad8925187e070a492c1c30ab62b9c4924c3f8156468c3fa4bb3830e1ee22cfc5dd0b3d139e2b286ad09cd2cb62e78a56924b1e9c48148c985f20b920e1c58b1c5e156c2a28b011766162c2ad8545086a050c7178da5038629cc5608ab9159a2a544648ac70f8a3202464c76b0d9219f44928dce8387162c2ad8545086a050c71784cf03862e1446487c51dc612e46578c950f69166e2cd8ab4919344b44648c3f156a264c5048a9114de2afc6af9087145a1d2c4a48969127a25045968693164e1fbc7258efb0e3213e261fc8c91b0644b461f8a711c3e288261fd12d1192360c785874b126e24f45968c3f175a2c9c33e86890d16312c5498997145e392c27c82f315aa286a785cab71456387e198867d05e625220e1ce2f0b16387c2ad85451e160cf459b903503853c2e2c58b8517420b7c09881370ab6151403b843d166e0d8c82348c9a2f223245194e1f974204dc2ad85450f8a3b8c25f84b908a2387c1b292189dc71f145d0855b2216171c295923898c70af40e882268b372a4427c8a6e863f0c7c59c879289bf166c04d83fd18c6137a717c5cd0b1638bc2ad8ba10a8a3a7c3fa81351d013b063f58a489d1b1ee41b481ef20ae127430f4e818bae17640484e779972296a612d13d225a2edc4858e77229a357c5a08c249cef2b245618fc91561050e3df81429c5f162c2fe8b3706c61c1489389029c432b045578683159937d62b484511fba01cc7ea4de783da187a6d7c7af067a09a41934da585f63eca26fc4df1fb50b060f782c089bf387c2ec84de9b230b7c175482186c61e9c2ee8fab104105ce48081729653300c5db8ee30a9e23da2cfc59f089615342ed8b289a7b0cec47f4ad5869a3642054c5310172036c18380a90a620c1c56a81b90ec531363d38d3d06c63eac4814c399d023a625d4c59f18312d8631d8b6092571f243ae464b8d962a447fa8a6e8c2f42744b045fd86ca405216ec0431e8203fc2c587c31832192a021c0ff008617642ea82dd026e063c66942dd81fe0b742d6c6291be9108e0fa861e85bb)) (q (ReplayFast.packedGroup 6 0x19f43648143129e243c32e81af129a271c629847f0b160c2c1b1918b032a413c55741959a62179401689ff071a48c4118414380561efc5668ac10f8a2b1c33e824d0132050c68f81110a9e297c17b8e751f8a2b920b4c5e51a8a22d41c6406f8d9213143b5867d111224344a6806e828300ac56087bf159a1dac3e28ac70cfa044c126847f150a28444ec858b0e0a1ee41a6836314be0cc4088894d128e2544629886f0fde06f452482b506fe0e0c17781410592065433e8111129e34c44a68c53119a0b0c0b44141862a0c4c1168140837b3e0c2e681bc832b1734557416998fe0d9466484b1032a2bba0a0c1690282399a1b2c67d1992379c2f2424d8056050c72385a100561f140a1858b049a1c3413d424d80561efc5668ac10f8a2b1c33e862714be04444a78d310286391c2c5827b0d8e3b041b590b0837b2abc63f8a72805706f42c5802b06ca09343d8923506fa153c62789de86fb12848e54365828600ac0de813b8b161ed42d090c9222a04ea0dec02b0b16424209ac6890d161ff2037c76b0b16337a015c24d0eea050c2c587c500560e740de806f225a357c09a8bb315b6106c65985b9210e47644a4849d244a44f2037c06f073906f6015824d028606f43b5839d0f8a162c1b28bb315b632cc20d85b923b212743a58937176e0df452e8331244a45321bec67d02220df220dc58b08521c9a1bec76b143e29642378b9686cb0e7409ac58b09be04d456d41bd80560e740a1806f8b1604dc3b98ada80571f14089824d0eea050c2c58797005644b40378a811326282455f8a5b1522357c20d81bd156a1d2c49b893d126a25045db8d31101e1fbc5e38a070f563cdc72a854f160e239445f8365013211fc47c84b106fa29146438ad521ad0df62c5901e86cb1c3486a82338032005400b8928837b1f143ba912d1abe173420d406f80561f14126806f14a62a4c198836480df09343ba802b225a1f1408981430b1601bc52e8a83066208cc17982f1148e0df474b81bd0837313c8a641bda13a06f21bec775216217340f78fd5227a453482c894d18a63472119c7c502262a0c52e8331223a265c4ea8a0d0eea44b43cb874f129224dc49a913d0d121a2c5db880f140e31ec472823308fe22a42e68ab71f020f8c7d942338b163f5469687b880df00ac12681430cfa01bc20d82f305e212a41be8c4f0f8a044c2c5806d0466026408889df143e28dc6c1854f096a14d40278999203e31a21bec4c50f8a313c33e8775225a04446d48a070f5625dc4f683370b9a2bc41be8dbe895319f40898cf714a1106e0a1824d005601bc23f867d0eea44b4367874f129224dc49e83311a6225dc4da89ed0836295c2e68a590d9212a2367c67d02261b3a037c67d00de0bcc67b8c85a04a423c50f406f822601ba367ca5117de0442037c67d0eea44b44a4874f12d20ce41988937127a24d45288977136a27b4812911b176e34c440781670f5631ec03786cd015a35a438e406f9406201436791d6805709342c586271b0a00ac55a874b127a2c9c03782ed1a86321459b4b3d8d8e1822037c11315022a443e28abf0e9625043f78935101e24f45938937176e1314504899308fe1dd42c58797167a325489e868d0d2a1a4c3bb8fb70ef2316403787fd18f6225c4728b3711f21b1c6a283b480df030c26c8147145a01bc181903c992b1d2c49e8b271a6202642c58363166e462c36386090fd6076c5228d4305d60bf407c4b3d82262a0454887c5157e27444c9847f0eea162c1b18b3723161b1c25481bd227923e66ca8cd11c9912a63a58937176e281c49a880f127a34c45c984a9205e36540bc8e4c8f571a4c7aa44a99e061d345dc8d08805709343b58d850f8a00ac5478a930e9611be23789368057189c3e2824d0b161eac01582ed05e2291c1b18b371f8a462c36380950ba23afa015cd850f8a1eac55b899713aa2834089824d0c4e11fc6cf84c50ed602640a1858b0f2e1d3c6548937126a2e4c5db890b101e281c64a8e7515ca068c59e855106c62cdc01586c709521a2c3fe8c7b112e239445483df07c623e2454c8a91eae33460bc858489532524254832b04522baa64ac54f0aba334446e4b3d8ed61dd464a8b3c8f57093431387ab05da0d8c6a18c4f0b16462c68f8da90a9e0cac6cc8ae48f57093433e876b0e9e252449b832b1216338436387ab2165367e3b5897f14fe2a0c33e86c915f21d2c49b893d176e34c48204d858c4e1c14670c58b166d33463b587750e9e316449b80c3176e1dfc794913c992b1d3c49b8bb718b23e74061832b0f79106e5db8d1f1b5219f4601876b011631fc2f2841b185b3424466490383360e12313c7c50286162c313870d1fae240a313c1431206162c1b3918b1d0109360a1858b0c4e09345fc87b11ede2b6c1b18ce0849b050c3138c25185a1684732824c985b162c5d48c2d0f6130962c58dba8c4f1f143df8ac31592189c55d86c91b3e09323b9c58b06c62cdc25084a524264762126cac915862aec36489dd133e28540898a87152e1d2c2628d23126e24f449a894107ca0f8c4858b270fde1824126877314c109365648ac315761b243a5893d164e18240ed858b06c62cdc8c5824d19a1189e3df81430b163094313839d09be3bb409acf6f030a04d45ba8d7d2175189e3df87c51592189c36387ab2162292c178874d127a) (ReplayFast.packedGroup 6 0x12a2161c1f9058528762ea871093ff0d04761458b9616162a4efc9cb2171273e2b78aec9397000c6744999930215bc13c896a925b130421649298a4e3aaa47cc47719b522d62b68d8c915342f460b486f8bb63bc241ec9fd000628622fcc5f912cd20962948ece90431c34408c0030e091e9e1978f188ef3416c7e847738366185e4b080bb0c2d1d0e71180030ca11c9e52b8e7714c11c364e78ad08e0b2a6c5528683153d1b3e53a83af1561194613d8a7a8c4f190c5c845fd8b2217022f7c76f153d16868d480768b3f1a3c59d41bd837a2a9a2c5c7910d5a26222b4c0ff154d13ae0eb807687170e2c1f344df8bce1c7c632825903f6371a254c78f0f1a0d0c4c4449d80ce420a237c0c312c110a61e184f2883735e426d439d86fe0e041548e6086fb358c3a54365954a2a7454d840715410c665638ab9160a2b02186c003002109ee2628a8a849b1d2c5664127824e2a62125c1cb03d2088a120cab31c462a240898c66829b02d40a68afe82bf0374183853102be048a10dc7c903c31e3c3c685731c6106f617f8f6501fd06561698f9b01ba09dc03b414381fe29520a0c00314a904ee3e58f20824b120432d411d8962071c41e88c482272a246b88ab2806737d454240038006162c3e1811301fe2ea412082dd0baa04ea015c1111f2e25345228a411472314c63f40038b16044c01586550006266c4ec8a8500661c04225859f1c161ee452f8acd0f620d343b687c502862b1c54a8331032a13144a6894718a621bc08e8ab90b9e2abc346821b17ce179444481a9063215341d482c911ba04943f0824f062e21647f5411d8baa00aa019c0030066162c01587b10f6a1c0c672403380061efc0198a5f159a044c3e28a850056162c13d85d51e1605043638e4702ce173c54a8ab906621db45638a1113362abc346821b220e1e0458c8b27129a2f9c303824703522872019c00300561e9c12540038056162c0198f3f005600cc001858b1e2616843d886ef02d1000e01580330b1633c4001858b17f217f456d818b030e0472001c30d189a07842c58cf102263c4c2d080030f6a3f7c00b8dd7214e06f426282c720060bb412641e18b16272a08ecc0716ea153428d8b00806700ac3e287bf0066167c08e8a5d03c22b220a1c58b104904760158033023a050c0f0c74b126e2edc0cacbc70a9e2b9a0a1c02b0066167c2c5811d0baa01b43a589371806044c2cf8a510132162c22587c50b9e3f6452b85e71aa606fc2a2854d149e172c6bb8c89174104762cf844b0baa047420d85b923b104760a187bf0b3e02642c5844b05da0bcc5198fdb0ad2151406685bd0b7204720a1c1130f7e3eac2ea8abb0e9625043f78935101e24f4593893717262a5c543834d1e8a173c3df89dd133e28540898a870b16167c225847f01322ac47ed85450162153c46e85bb173a093c6e183b107520f540f08cd702f239ea019c1130f7e1f14015858b10421754785814102862a4c52e8ac9150628344ea8ab71faa0cc43dc86c702d206543a7893d126a2504593880f0fde18247c78032832b0bcc4648a2e82d3006440841438056050c0a0c58b1e1617540a080f715b5050e2c5802b1e161efc41081130006050c0b48195037a1d14163824d05da0bc416190d506d61b1c64782e285873f446b58b98849b3dec198876d0e9a24dc49e893512822edc593880f0fde044472a87ab140e1a341268f4b1e6a2e045af87fd18f62dbc402835120e506f60ca858b1e1606f417982c3214e423c51242c38eda19420dec1950e9a24dc5db81110d1a06f4126c5cf151906f63b684c5110d06562c58f0b02263f7c1b5819505e62324511419582261d3449b8bb702221a342e78a7c82d3162c78585d520ca24dc5db81110d1a173c55441438b161efc78585d515762a5c776874b127a24d4593880f21aa1b1c1b581130f7e2a1c4ee8a150c1200cc0ed81df2182176c525892f05ee3272019d0d50d8e0dac0b384c50f2e2d7c30489e703b600cc70940039e1617545288977136a27b45308a5322362964812800302ce43543a586c7126e24f449a894117262edc6988b27101e1fbc4ff81691e8a050c3a187ab16be13e45838a03117e38fa0b4c2f31909050e3a5893d164e34c44a087ef126a203c49b8b93204a059c4f689b512ee3d1456c8b5f205e1a4c3bc903480071d2c49a880f127a2c9c4f689b50f2e0d343dc86c70e0640940b38b5f0c120a3400141418b16301c5ba851b0b7202ac200406f8aa22c1a015c58b005605040378c81158d01be12681411752162c38a806f212224b2037c02b158209340a08c25159a19f43b5811317522ae4364847f150a27644cd858b152a131484887b114be01bc088837d05920b1c4a6894f0a9e23746298759120234c44878dcf0fd6271c524816905ee07445a38ceb05a90506126802b15821f143df8ac7159a19f43b581410ee6297c26f81111572106c4a785b9121e13ac8ec414180562b043df8acd0ed61f14563867d02822ae4364814314920ad43f58f971b02247c52f832b12163fcc57541438056266c0898a85158209343e28ac70f7e2b3454a8141157201bc364876b0cfa11fc04c89d90b16050c4a6894f18a6240448789c70cba10d40d7819514be0b240b48aaf0bde09aa0cac02b02262a14560824d0f8a2b1c3df8acd152a050455c806f0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc74144999a6a0bec673821b093234fc2fd864c8e8f13ac16845978b2e00420c6c4a3031a0042075cf530e8d02ee2ea82f7182e16b4567909f01d602ec51a82d306560bcc7d28ad121261c344a44b2185fa42fa379c52916a5032e402885d192502ce085810d0166032a378c6f10de60042095c12b1cd12c2e3e48d3495ff1f243c64aef830205fc1754aed8da6455438e403f910225348008a07007d2b963cf8957176e2a8467f8a9a95b717545a74ad5831e004223bcf89059a13b423b84ee93970d7c7bb479581323fe226fc69109bd1d56318852901fe14dc31e8755060a1e5456a808d0426272c5344ad58c6213d431e85290eaa1e5407f8643060a1dd4173821321f60b5471880c30ae6407456a824195962acc562867b04812b568a9898713fa29ec5508ad514d1272e27a863101fe1944321863d01ce0c143ba91651df22d640e880e1031626241b680f9203a026c05d85a705a642a479684ab1396454c4c389fd14f62a8456aca9d017e2a6a4e5cabd02263a123cac643060a126c2ca8597201a272a24dc21b0a6e3d243da8c2b0e02126c6bd85b11e5a019c2b9879493bf29c453a8a6b080e29b24c6ccfd153d16962d2801081a7034c04840ab81562c84048498599120b4c4b081cd0695244e17d89129263091419343598dce0d643cf492f9b06297a476d1ef159915c606e857109d9236e51a86cb1459230e4c485c1203a1e3423a86c0916f09dc0ec487d9e1e262a40cc96d0f011f1e6e9879c8f33063c66147958f8e1b02210c6cb158d025654d8a9f01162a82049c4210c3d024604880950126004237cc6f90dee00422e2c5c70b8a130429d47299c561442385cadf24a22c1a350c45f119918860018a8a8c0b2b3463e8ace8b77000c550456b85f237b2273c5271c7111ee06d852b1d6d0d0e3ce82910f410b0e00885951e7d08ce31d8945078e2d847b184330b7639ca10bc36b002105a62e68a9c82cb175454e41638f4a1b4455040e78f92039a0acc4e909da11e438540e786821e440ac80e700061594021415986821e3c3c8847b006a006c0ac8db300ee3bf405e8f7082b301c485640e786821e3c3c8847b006a26341368d6100ee42bc0b181b5130901161a0906b1f9500d61a0878f0f222d8c5df86bb02b205940e782ca80432af400cc0031539005e535867b14dd00566cd8a7c8023277c0088dd7002a17541194015a016391c0108eed0e9624d45c18769002a35ac00b80191fa200446eb8ca30f4215f464586c71efa429c2c080450c3e0b0c39482f1143625043f780af126e300c45b887d006a3da47ad816918f6188431588ed15a63fa2037c5510d1223d201fc7ab160d008601080110baa375a010c0151ad6005c00c8fd12016391c161872905e2008449a8b8304661dbc64586cb02d23d844614021a0161d3c72340119fa235ac6518019002a005c8058e4705861ca417889cb21721d4c49a8b831f8608cc01f87690ee224bc46188db0022429c56d857d0f4a1b440b486a1042e2cd2008c03f2016391c161872905e2272c85c8753126a203c49e8b270032005c00a806f126200446ca879909f100467f486031396402c00a8017003242e401f88c300221dc446d8769125e391c161872905e21d4c49a8b831f8608cc2af80210d421f2c260879506863892010c017003200544e590b9007e1da449788c30abe402c72382c30e520bc43a989410fde24f469880210da239b2037c019002a005c4e590b9007e1dc446d88c30ed224bc8058e4705861ca41788753126a2e0c7e1823309ce15ac923857d0f4a1f2c881403f8032005400b900b1c8e0b0c39482f1139642e43a989351706180c022803f17161e840b4806f15ca429c461801101ce0f7c30240e78c06272c8058015002e006472382c30e520bc485c8753126a2e0c5c587a100de2b9485388c3002205a4022803f01ce18167f48ad5195224c2073c9cb2172402c72382c30e520bc43a9893517061e7c3738beb0032005c00a8035116e1e845c58ae5214e16043ff882f1186201449e8bad10fa2b9c75780e7170a24c2073c2f10ea625043f7893d175a24dc5c98f451d72066c63d82af070901be8058e47139642e4161872905e21d4c49a8b830f4215f40378adb214d01be00b8019002a2bb4498900b1c8e0b0c39482f1139642e43a9893517061e7c03786050e8a1b9c3638b8b02d22fac3d08fc3127a2eb43018045116e00fc43e80350b02335c4618adf0ffe02dc008888d103237dc0738ae71fd2130421790b507461f2c5ce88631dda154421c4aeda016391c161872905e2272c85c8753126a2e0c3cf806f0c0a1d1400c8015002e1b9c3d0857d171605a45f5880f127a2eb43018045116e00fc01a8d51214e160427f88c30ffe02dc008881901ce2b547f48ae7808e0e92037d00b1c8e272c85c8019002a005c161872905e21d4c49a8b830f4215f45c58169127a2c9c3018045007e183403789311aa2429c1ef88c31fd2004456a406fa016391c161872905e2272c85c8753127a2c9c3068019002a005c49a8b830f3e1b9c5c5816917d61e844a087ef126e2e4c3018045116e00fc43e803515ce429c7a283df0b02230c7f48adf002213042178fa507463bb45ce80af00dd2b9e8058e4705861ca417889cb21721d4c49a8b830f422b962be8ada95ab149c786458b8b16) (q (ReplayFast.packedGroup 6 0x30ec3118a570d1a18bc5278f7f146e0e8c1e691430faa3c740df8a1f040e306c2f64b618bae05025a1c5dd012105ce0a08173163718bc6ff4173828205cc28e8b1b14ae2cb63118c3a963705040b9851d149e0ebc58d8a550b0e353c30a85069637050428e8f7f146e16b452e8b6114c619cc3aec5d514b505ce0a085ad02e617346968a5482e7293c0a085cd14a6133c88d81410b5a2974018897713da26d452b83af02e61f243e18a6114c6154c2a88fd91a4e2c6c257c94f12b649646c1417394ae0ebc0a085ad14ba28dc15a84cf223634d450f804705de05cc07082fb16b2076c0f9820f12c2345c4254173965a294c267911b075e050469a8a1f008e0bbc3ae85ad14ba27b44da8173029e12bc46c8b43183a081a5a1ca5313da26d4774802e965b153c2a88a6114aa407466844af808e2f145d68207109e3824257802e8ebb038c062817389b6372408441438afe2f7a0a0c1430282173c52c81410a522d4c52e875d0f86298c36887c914c22cb451b82b514b6475c1198921174e05ca3aec1410a522d0c3ae4b538c6a2d4a5d9c63b18752d0e2fc8a54965b05042948e008feb09ac24ec5d30ba202420a0c1410fe9048e091849d20392bfe76789670ab6464a3fac1430a521fd4448c7cd181d1fd652c8d3b14c2295465181428f1b17845278f73075e036647d88cf191900c606c80310c1735e45d940d994c21adc001896c806300c43d98a6280632cb46e9855f0c162bfc52f80d9057211148ec8a5314a200c44fb83a3075e11f425d8a4e8c17182c52f87c91a0d182e3d98a630d4e295c3558ae90cf21d0406c8a51006238c406b8a1f05e632b45a18c58806300c46058d8a80631dd44bb89ed0e821d2c49b8c0300623a4c2f485e504c23d9a018c74b127a34c41d183af149e153c3ba897713da40747d287bf14ba298c6e98031027e2ba430540319ece156434882b311c21c9438f8891006119d63a0812b9b16303206cc7710f2e453c6e98f4f01b2173c2b2878d0bb604ac2b290331d6e16bc6de412b8cea46d206cc5650cf2173c3568ae914ae04ac06c8a1f05e61d3449b8c030bca0e8c79d8e990fea05842d78c9e9b37124c14288049b33350457281eb1c55365e2a980c718b136363a78937176e15445ce846511e9361e503806f18f63b6c7ad879e87370e6c6c2d2511f71360e6c08b091ae70d5c6b94d818db2480a6bcc003229d1ece3df82c30f6533f62cb87b499a7175c2ec84268c2b185410a4ba7924224744808b8319fa33641ea8d8695cb147c6fc439d85de0e7226fc06309bd05363b48ae4804f009c0a6486f800621ba1acc77106b104f60998cd2827715bc09d40f3800603ca06ac003174d024606a8090825b04b404841338266024207ac0f50121033e0678090819b033404841398272024205ec0bd012102c60588090803b007409e401b803604f207cc01b01f135de1988a5498d32c9c6344d718f3a37548b44d63808628ba69eccff05873c4c1b582c299ff1f0c3d9c7b50f661c0c2cb4b8f8da22a7258fcd05157526165688665170d25d64ba8c9d012104ae46e812a85573af41558d96825f04bc04848d1976e044235bc6b71366298204fc50b013e1442463c9cb002117ee09c85db012116ee26287d28af3146c5c744d18e821dfc26885e483770b9c0dd8fbe8087010c6b18cfe8707036c644419f8b762b2a091c7910af236ca021c043118e34d42dd8acb0a4a2a4c07d85370f922b248138d63150644743e985fb1efe291c69e8759129a2ab492c8a0711a21fbc4638b83141a27544cb8a5d163e0d4c1988dd50aa2160463d8b07100a20b4154819b0705010e6b18e79060e14dc7b280550bf62ab469a87c914e216ec2928a83223a0ebc26d80c31542048c021819f130935ae2ea8cd09ac702a45504d3d80862a82292c3010a4a37e456b83fd1a7a063c81b4d3d92ea42ec2828d7c9a5b17546724d01837e3b9a67fc0ff154133de07f85f90ec533c669e84f899d73394321866f19d314a43e68fec99cb19bc66886bd13220bfc33785290ec5338672285ec8c332b14559861915a1337e37c861e998b14c41848f648cdf19bc07f86311c6919be18280ff1efe18c46628003008633442d7866e99a3157c3e48cd09863000c5e48b59202230c266dc1ef0c3d334665880ff0b9a3e9465880ff0006010c85b878d0f2209e476991b523f1332e0398d7b0571330e06e8bbe9963039c651c7c91961325664a80032126039c8a74c959766039c649436786ce0042649c9d31549323e28e8a8a991717bc5534c878f9200d21f6c3ed1469321634a83371e5d32062d18ffa98fb1c04381801098d32c1454f4c4d9f4a383a615c4f91539309659391108e27026404b8712980f0d4c52a4bf9948a28e440d8a3c8183030404840f18f66063c3d8404181e201025d9d085153d01161a08f85064e02f40aa8044916708c442c88b308ad2ea60018a3e974329143418a409733221c0d6860c9703291c51b8f9514892dd65388a6f23c63da25b1c56f1995086e5b18ab280cf4074810806704352d8e0018a9a96c314746ef48d78a4a33d468080ef11ad2d3e3e4821b0f1e0d245df4b4781fe2a9259dc34d17b505c60b8834706922efc59d41718f7e1e3a06bc0d702e12cee4c4896a8f1f1e3c3c886bb1311034606880908b2f16542cb45fb860e) (ReplayFast.packedGroup 6 0x24dc5c6842313521c545048aab160e36140b9885f06ae065c3d08af3070918766a587828c37310456b45bf8a2e30ea2d2c0fd13521dd43e68c0f0a5230322d1c003153d13862d185a4892f1a2c1528fc31dea1fe21edc0fd04ce493c5c684231a2e341c8728aaa86df40c4790426781fa35e20f8c7c51a92165c3d8418d856e0e120c1c36f0b0503f60f88cc50eea204438690f101fa108c0c68ba11816060c710874d127a24d44a08bc517061fbc6b9826700f60aa41aa838514363734057828f0dc6083c4c980470ff5099e3a68935127a2eb41338b831ae6108c1ed8d17067231da133c77504ce1c12211c6970d122aaa1edc74d126a2e0c6b9893f17f624f45d68937176e1dd4233870504ce345c503814b029e328c5c28c23169d099e5c183db0b762e8c2098ca3008e2e145a7418d902207c4662826701fa10144d486790c5a0afc2eb849707fe16b40c641f183e218742118d6d1a760baa211c61d03e203dc30d82ea83e318743ba83fd084600440c3818f03e1108e30e834d04ce26a433c8775012e09f41b4835f052a1c34878842309c226a43ba862d0b7e18a471045bf8eea302c3a68937126a250450d8bb717061fbc4658beb0efa119c8528d1689c30ff469d84e10e6e16fc28544238c3a1dd41b4870d21e207d41a6857d0a0a0b9c17689a90eea2f8c211461d8cf226a4133861d217a1e64288850d0b1e326c14a80108c3b42f428891b3096f163c2c98010884716b471042bf8c5a336a133c9a90b5a1dd44d486f50e1a1be487886c71c42360c341874b126a2e0c3cf879d069a1c142be8d5d233506363ba8e2104ce1c34878874f126a2e0c6b987751c42099c3a7809b0bb2175c15f8ba1031a1c9a15fc5d70bb226a437b877503de187c2518c17239a07c60f8870484cf1dd460582f30bb22d3c2eb922f182d03f64d486790eea327c3158d9f1816353c66280fd01361bdc4e784b70bb2175c39c81831c421f145b590f10eea1c346058ba11ae606343938752831b0afc1388267064e04e438240fd8bae26a464f862b01fa063437c8423002106364d4862b0bb21dd46cf8c0b0b5a38840c68753126a2e0c30e813d02ce353c66287751b3e302c5d088210e4f24dc5db8f8d08ce1df430589410fde24d45c187750e4e37541a9857f14360dfc1548d168c3b0d341b0836b05b6182c3868d370c3d06363ba818d05ca063c0c38da2884f1be460a861e81fb327c07e82f9084d138637c90090021109e0c6861b05cd03f607e8c9e830716b44d440fd9b3e01444d486790eea130407e84271c42301429987cd16aa004478a818321c60f42213c57d135213040c687751b3e302c315867909c21cd43e287530e1a43c449a8b830f420d34175870503ea163400840fd935213046cf8051169e0f540c68d4f198a1dd4605862b0cf2109c71084e10e6a1ce43e282a70ea61c344a087ef01fa328c293861d069a35f417581f50122449415f461d870a1c140c9855b0b8503f63a989410fde13147ab8b111b2e03942bf8d8d1a2e0d541c2837f01fa1df462c44e1831a1dd46cf8c0b13521b1c37a861d0e1a43c4175834d1711109e26085330f9a2d54623418d9a9e33143ba8d9f181626a433c84e107aa0fc48258051084e3884602853309821f345aa818d188f3c5462385c09b473f74382442781c23d5c3ba84c519461c1429385d9084e3b3a270c5d909c2175c02044e1935218ac2ec8d9f0cf21dd437c861f0bae07d491791cd0022014425b842f08621ce415f80751fc2138476387049a9f17646a783f70a3614326cfc67913520bdc20ec1ef20b618ac6bf8bb10316004437c82950576369420e87389b071dd46c1874f1816367c0768c169b3f0bcc5a74d838ed224d45c1879f0f3a0d342be8a9b2322357609b8f051ab935e65548683156920463ba88109a9f175c07a4d3b87f6176407a4d2d85fa03bc5d84d179a2e2aac34c90789a2f1a2c34190769a0f1a0c34c8a091b0a2ad2507c581141d331654886831519328e540868314f9327e537868314d5307618687049817302c89e8c1d14960bc471085ad18362d1a60ecc0b227a2e841788e210b5a303460dc7cd1bc5303607f87049817302c5d082ef169d302e52582ef14652d3e516868314512cb62cb87b6939f18ac25b8734830b273c0c2801a939f47340c2801c919717347c6478d986a1b947ba439b926a2e0c49e8b2718c225043f7839b126d1d763e589ce8ce3147c56b44e38dca2dca0b9c6e71cbe2f3a0a0c141163605043ae851d165a293c6058a5d14ae138c52883af0eba147401881730ce239c4530475d89c629445298c0b14ba05cc0a088cb14ae1e343ae48cb8062232c60d8b4f14c1232e01884e314a2293c88d8c0b14ba05cc0a087c914c2232c6064c1b89c62944527911b181629740b981411196295c3118ce6981b173452b4c0b8b5a05025aac52916a923e60cb838489c705045b0814102be138c29482fb05aa0b4c13a89551efe3a0c0ec801f174e23e41e6415f85f625546628de307063c7402a827502be01dc3e4914289c7050460584e316c213c25d3c2fb03e62e9a271c2fb09c60b4c16a827520a62952605c14116c213ba5efc2ef18e92d862ec85d7012105ce2a7817314a214a45b084e8974f0b8c5ac80f9831603e25b0cb61028205cc528852916aa297460787c914c2))) (q (q (ReplayFast.packedGroup 6 0x8230ccacb07262af43118d0f0c5e18c45688c950f86153c3fd8241060220443148383065606fc30c4811958a29dc5658a890e8631fc6178b190656253c8a647fb94ee2b14565814d151231fc58c8aa7129e1fb616e91c484832b2c1c98abd0fda090417d8ba708dd1fb65658393157a14a417d8ba709d2258404883bf1a411f0e5628acb07262af43118d0f0c5e2b4433e88f7228e25340898c530bce06fc17d8b6105a91f0666887b185f61af43b947998fda23d23b9c52913221d8a386cb6123f1063617d818c8def18546728cd115922afc0018acb155a0bec8fc8b61031a2ada30ac5dd0c2a16f42ed8621a0a604e430dc23f067a0c9a30ac55b0c2916f62ed85bc8c2b209429485dd23fe113404845fb8cca2aea055c5150bba0d345d580aa8b7b177405581391396152c7638011202235620ddc0ef037516963e4858a8b27173c54f449f8b261ccc2a3854b093e00422c9c137164515b63b786cb1f9115063198c488a330b540eb8bcd05a5145693185dd088a158c2fd854a893735841a38d6103ae127416b41738b2e05ca205cac9172a2b0a0a6c51d181e14742b880b900a605347f7850d0b1e164c2d590c700223c7c17d8c3b0816334c326440b83d6428414a821d03a2072c03b83bf01e9053628e8c3b0a3a02e40298757029a431c27784e920620c842058b610c99102e8d4883303d607a46a8414d81723b442b68473029a163c30a414d8a3a15c45a48db51e5902e628e8b67060e23ac0a680b90a32036c2de85ab0ada3a447688ef6829b14740a6909500aa235a0a6c525029a0b7428e8b6700322a9c2058a9b05ba010c24cc4071539053600c852501fe2a9c0a085250a3a2d9c07f8043029a102a211cbe91b31102e3e48aa4829b0d4c1988b8f02990f6e47e8dce874f1b54798436b85464602109c7b11e4e165a078d0c501e23c9c00840198f86303c10980190f860da41b5859718320042109c51d00062a2c00c87c306d2165c1098fa5074e344c17f849b0ebd0e9e3e182131f4a14a424c421380320da41b580110b2e1f0c69e8213069a147429485330a6e0e9c7fd81410f2e1d0c00183db14ea28cc56491791496241c15a8853140a35321edc3db176e0cc45508da9153d0f6e43f88d5123e0cc455083db1456290c1778dee87b7339c17d864d1aae3efc07084ff07be28e4537867d05890e9e23f81410006344c3e0913d07b6235447f83a722f215040e18111129a314c69c43dba27a050460188d112662a1a1d3c003114e235447f8a9d0f2e000c53487431d660f7c27f817918961c9c4f34367875e0f7c27c840b0e2e1792109c3630031070e0e18a80803300641b3860307b633fc3cb851d0a521d0c29b87c300063be467382fb1792076c070808d042606cc0fb82a10f6e15f427e8c6911b1006600c87c3074d0f6e0018aa10846000c1ed8a9c88471f0c5de43db85f6180c294853707b607e421186351df22f243b98d3e88471f0c3af43db80061f0451f43a7a0de33f21b3c51d0c41099e3468110831b0cec4dd417386ce1ed207ec77501fa169471040fd8eea2084065c74901fa1dd460e8173193e26a4260874b12821fbc49a8b83127a2c9c49b876904ce19e43ba80cb1742302c0c6878d07b60d5c7d48dcd070a1b1c7e0418d81961dd46058173193e26a4260874b12821fbc49e8b27126e2edc3b482670cf20ce450387831946153c0a585270e0a0e1c15387390d8e3024303857d07aa15148ce842a8197032c17983a7169d032e0fc82670ed21d2c49a8b83248625043f7893d164e108c4d48715249e1e340c683570a2a345c5a7805f00ae0ce40cc80ca831b099c3b4874b126a2e0c92189410fde2e3421189a90e2a225450d866b160e345c42f8fa90319145617e8173193e0e5c4d443a782e6327c4d482ed072f013c12584c10a6a37142198397019a48bc08f43218b263ad20b9c3210eea1694710874b0e0a05cc6598b4e87371df426b4173902203f43ba870d0b4a388449a8b8307360d5c6e685150d32099c7e190f105e6286c0b9439b84ce1dd440890f10e1a24d45c19243127a2c9c271924f126e2edc19084f50846345c02b8339140e1e0c65187050fbe161c2898df90c361bdc5a74321902243c43ba870d0736101407e85a51c42099c5c68423198a1d2c1ef8c11126e24f449a8af110f22eb45938b83101e0c845cc872722221fe46b98d2515be02dc4468ca108720e9c431439b8eea0e6c41047278c1a0a3c303439b84ce1dd42d28e2107361d2c49e8b27126a2e0c49b8bb70e822e3421184e324861c9c3c182630672345c03c8357092e1e840b9857d15ca2d3a393c7750b4a3884133839b0e9624f459384e3126a2e0c382877d0e82490c92789410fde13d46598b4f05e61bdc7a587df09970d5c852439b8e8203f43ba85a51c42099c5c689a90e2a33143a583df0996133449b893d126a1c145db8bad164e2e0c0018321249e13e4306870d051e14542718d730d3237dc6c28809074a0ce43fb878300920bcc1cd46f78eea1694710877d01fa1d344a087ef1e96099c49e8b27249e24fc5fd893517062e344d4871509c61e7436d910d0f421a641ab817320ea0e6a314c2f91e35186e3ba85a51c42101407e82f3169e37e430d851882e7099c3ba85a51c420bcc3a9893d164e138c92789410fde24fc5fd89351706) (ReplayFast.packedGroup 6 0x27b43ea8ef9036607dc04d829907fd0416440857b109a207403c807b00b201f402b805b041637ec05280a10146387410781bf03b60bec5ac82d501c2030c08289e5066635046224721877613a2105c20b1422244c0df89908417175402c805b00f201ec03e80570b9a41dc48981bf0416016403e805b00f6015c03c9079014a029c70e884b109a300c4908cdd142a3e9450680270cf61c82105c05900b601e403d807d00ae173483b8913037e175483c820b1096300c66e894b1429082e17685cd122606fc0fc80a50142082c0ed85d90bae37445ac49918e9624f45e282f11c39252e66889fc922717544898a1112960b5416b82ed06563d2c4418d311321252e4898a110baa252c4c8c9910b5a28324c8c715004e3a1a4a5c94b13ca030c05080a3124220745eb494b8baa244c508805900fa016c03d805700f241e405280a7060e252c06d85ad13e227d450680270e4624846298c7f0b9a2802499c74f17fe2792489c2f11226030c05080a30e9624fc4a08bfb0fde04344f28b6906563d2a489c91313ca0bd431d82d692270bc43a789410fde3d2c19582f905b123ae05280a711d521be3cb883c8d4727c429486a28c971f24810463b86561d345f88f4a82a72b4489f81528ad348bc060419f9d460774306849107cd02ee03b903117e900fe01f863b033e18ec845803f807e192c01f8d130c7500fe31d803f0ad202ec56545a38f921d7a2b4c03f0e2a168a01fc569154e21bc55985290b9e2d4c01f486f92ce156c294863b0bc233ac74f91ff0bba21ba47eca830d1a29f247bc9d913362b82475c68d10bd236e49e8bad1c75236600189c4871f0e3c44348d79a8226746f648d58bb60242468c1d502b5232e2e68f2491770bcc51a487fa2da381c2a5485f8e962ddc3924851893a13c2424c5d30ba20332419c49b19552046163886c8ff703bc17581f50ff60042403d1fb23d60b923fdc51f06411fb66958b33040d033e06784ee892f1a2424b46f7963603fc37b8aa08f77495c373835518a91e6634b87991dd51bde57a863b01fe2a6c24cc4991549193625d83c508650ac64ac895b120234c487282b1161106f60de89b28a33036c28c463b83fe2b2c3e68d190ad207fc2d68aca83ff1c5401f81ff0b9e2aca0ffc715007e07fc70f8aa683ff14a40ff87150bc200fc61d85d50c9907fe0ff8d290f9a2b6c01f44778bba11dc04882d683ff18ec0ff864b8f9a173c01f45a38baa00fa251cc3901fd0ffe191836106be0042120c09b012e169a011c7cd004506f616e902a833f14cc0de403f804e2b1401f894f1a62067c52685a315962b4433e87eb1595067e3258e01158a00fc4a68901159614cc28e85cd14ee2a646e78abc807f00fc0cf8ceb154d00fe1208ad11596067c5628da9066e3254559867b0efe054401f8a191346009c6a3892118a6362c72542418f9200fc544852916ce00fc6268a88833f00fc54485291c0200fc5448529122630ea071c0e501c62b8201fc7bb0eea133c3f68aa6804f006401f83ff033e009c71a8ce7187614cc2dc80530dee173412042db833e00fc01386c709461fec16d8aa48ff700fc3ddcaa70947000c6688ad085b72bec57b87bb06d2063c3af801105b6128c30f46f79dce07bc17f8c4905c609bc7d3464b99ca2a9a30bc09105a511be5d48a4c87ff009c17d851d0ec50b064288c74833f067c01f839300062a740cf803f0726000c3fd419f833e00fe01f80430c962b22021c0271876147437b87c3004e30ec67382fb007e010c8a986c7174e0b0430f81ef0c2e2a8416e85b918610b0601f804322a62e9c37b911d0f861dd489e88070f2e343c0138c3b05f6250c2998d1b00a60ffc1d7809b058211ba403c5d722a51f0e2e691528def18648a98b61104900fe01f80271c6900fe3659153007e29142e68ce50c3100fe01391530d961bdc4a1879711b6192c5618a091326274436b86d90c06325415a82ef187614cc28e8d1b1522011c26287c1011200fc422834d0f3607945e4884901c22c4a3e0cd7316ba22ea01fc2b501122b7c422803f109a079237bc0270a5230ea325ccd10c33192c550441b98062e4c20d85e8804f009c6688a9f0c32009c6688df08c971b2c54f461980321862237c46f18cd186601385a399a22a9a013c811000618643e186231022000c687864b227a168c3658a71004e17941d787c11505009e47d88ad1022192c365802715261f0c3188a470b4629c46b180470c46000c68786bd1322161c7f7894307aa38a2013c64b0d961f0c4088623004e297437b82dc804f192c3658d630b4629c43e18631148e011c40880030c46343c1e9913d0d7a32544c884f50d9628344ea8943223a0ebc63385e5100e23ec58c82c7119e22b44a783ab109e368471380268c971f0c31188110006343c89e86bd0b4618c464a8abf158629bc5228ac50db21b5c4c8894305ba0ebc0a08833145a02e4548864b0aa2154c6af8fe719c216040e2907890670b740a08a6f075e000c5628a451412264c4e88c95008e208454885871fde0f5420888d1114d20861d78ff50aa2154c7848f371caa201478382650b02444a408caa100322a7c3658aa68f87454c3e18393000620421c9c3931579204654e87fb8d922a7a3e1d153033d17c62f884ee8b4718bc8a9819f0c5e454c3e185a315891f0e31791530d92)) (q (ReplayFast.packedGroup 6 0x27844de812913b2020403f803912be07fc2b589ad0212042c06380c31f0a27743b4837706f61e846d08c7708ce060a0ffc0ab139a0d7c1b0801107fa42f42888599138904a605589cd02522c6c4dc412983fe26b409480a9138907fe0948037007a27144b383a3082222bc42982c1025202ac4e6803b006e14a47bf8bdf136104a605589cd025217344e4412983fe27044de8037007a0ebc20888a5101e04a20ffc0ab139a00ec01b803d023e27240ff8de113720df44d6840d13620bbc20789bd075e1044457885318ea2d5c4ea440f815627340ff8de1023e145c609814c881b02ac45489cc86fb02ac29289cc8583275405585ad139907fe08f89c90156273401d8037007a1f3428e89d503fe26c461d862f029a02e44dc89bd135a0ebc17782c1082107fe0558f7f1399047e05585cd139902ae927837d13922414456811f138207fc0558037007a10343b2830513722ed471489bc881b07fc927837d139223fc60180ab023e270430182fb181e10345da8521037e26f45a589b886fb241c429811f138207fc0558603007600dc68989b106fa08340df840d99ea0bec5da8d3e86fb02ac0ff82ed0e5e1d7a199c58f15c90c3630085d30ba21afc06882d686131ac46dc40ab815607fa117c74b13b102ae46c89e10612272401d803d061a275419986db13a218347d289e1023e27043018b2712b602ac4da8dd50afa271428e822f187502ae7d289dd0ed2180c2ee85db138a03fc05581390122158c6d7905286673e944ee87690c0600ec01e861111fe2c9c4ad8d2b0f3e1e740a0834d0afa271407f8f870a2a2742186c8d913c20c244e4803b080e1b4460f89dd164e039c4ad8d2b13690c2608f89c10c06271407f851706121d5c67b4309823e16fc4e0411f823e2712007c1d5001e180208fc11f03ff276401d803d06f9047e00189e1023e180c01d8037007a03fc29489670ab60e8c0ff89d50da2183c48288ad048a277420389c91c723b82122c0ff0a521f2425141ff8de603fa08fc03b007a047c4ec81ff1392183447f89051806222c09489bd138a48444b341ff823e276431a89d50c7a00ec01e801903fe1b443078905111604a44de85f9138904a627a8fae823f180c3a4830d1389033e2e985d1019d04163158c3d052a2ef2053c2f7182e334c16940a58db641241c88b0e814725b455240a1848a08fc0998129088601da03ec09907fd01ee7d28aa080f315446ec405b80ae009474d804c80b3015c01280371611015e02c805700b601e403d807d023e28440528dfb109628544fe883d01fe02844f88ea90666197a050c9fd023e284405280ff12ce0e8c41280c30a520c2435189f900f201ec02c807d00ae016c6fd810513d2028405180a707be103445388af1806208c08682ed1c021d8c90890768667047c5088105108e27a2184c0a5023e28444f28333023e2844298810513d20c244258a1500f201ec02c807d00ae016c0528dfb107a103c3b38e110c7a197a207c0a5023e284408289e90d4627e484587cd13e2103c506484b823e28444fe8cb110951a8e08289e9023e284417f86a29097029408f833314211a8e351811f142201e403d805900fa015c02d80a51bf604144f480190f921f3428e8a19142a28346e5840720ed1a8e08f8a11014a2ed4199465fa0ee101c506464d869a42c2052c11f142204144f485ad141a18c45c8864d142a029403e807b00f2016c02b80a700b214cc2e690770d1a1a8c49387248c9b04144f4811f142218c42d1810513d2047c17f8a108c771b24781457b81ba1eba1dcc49b09e20f2471882d683e319ec78141738f8a07c46a486fb02e504b60968076823f04144f482f7023e279408289e905ee0ee405080a30ea224fc5fd810d01860b4c31d83b987720bcc4f243b985da047e08289e90416047c2bd83b9109228022bdc10513d2082c08f80c3084627e44fa84c5014a01f403d807900b6015c05380590a6a013c3a58bdd126e24f41d18b931a6233042a7857b20ee19343228633141a37ec42f88eb1d0e1b4433d8a1514321ecc504464d80b2016c03c807b00fa015c08289e90a6a013c2bd9077014a029c1cb8433141a12ec42f88eb0cf20ae450a457b8c7e19340ea90890c01047e4fa810513d2108c4fc807d00f601e402d805700b209ac83b83b9023e32221dcc9f513e21d2c1d788da823f07440e58535009e197c08f807701c248bc25d83b9085a08ce1ea8cd68417036c67c81d1213104160828a1105e204145088b65020a284431d80a1020a284470e81bf01460b4416b82f9018624ca082c83d00f201ec02c807d00ae016c1058dfb020a28547d28a0d0da23a1c48e8b831242240460f81db01ce3be44f6834d0ee21e7a082c07900f6016403e805700b6082c6fd81f90eea0414506857b003214cc50c86f7080e08cc500457b909627e40828a0d041627c4207c07900f6016403e805700b637ec1ef80a1014e006450c86d11d0e24844fe857b01fe259c1d1840e9097212c17d857b020a283403c807b00b201f402b805b041637ec05080a710de28643b486d1080e3a1c500891d18be2e0c4f8879d082615f44fe83d51dee03fa425c105141a01e403d805900fa015c02d820b1bf6029405389210e461b4441e41058416041417789e518360cce07f89fc820b082c0fc81051e9622541958331069a) (ReplayFast.packedGroup 6 0x29ec32185df060a0a4c53d816915362a8400c85290f92126401f45df852629ec29bc3050a521d8224ccaa5080e3d9454e41b7836e2a8400c803f0a6e05a454d8d351efe1f2424c4293860a0a4c55287c90b463f4c3b08755191d0a4e14989c314d114fe2f3853f19810a4e1498301908e2a82149c2930eea05a454d80190a3a40ac7fa8a8a852705a454d86270bbe2a820b4c169003200fa0b4c29302d20c0431ec5d3119505a61498a3f0f462a943cb902b02d2261c51382ef0f9a2a8415a85cd153a1b4431e8d810f3e1e743ea8bc5109a220c4908efb0fd61c8c74486930fdb07fc30847d5944e0a4c51f81690f2e173457a8a69008e1f345508a9d0da21e8c815863d0f3e0d34177900518e918f60b487a3052628fc3e68aa10b9a2a7436882b5154a256c69891d70b250a4e0b487ed1322014c3e681d50c7a0c141118227052626943ea49918a6e38023f6c30513411e8e3e4816982d2006401f87a315162bd453483df1322301c82485928f47344c00c87a3154a3e9457a8a6900f628fc01f8cf50b9e289c01382fb01ce27ac5da8d3f028206fc3f649918f46321c55247a38f4625e628e8c0e8f47344c51f87a315422bd45348a8b05f627ac54e83db0b25257e3da8c19042d254e2c887b89297418420649339002060a46ac5dd11a9224629488908a2f145c17d8e01124f174407a8fbe924b0d34824491983963e4a489c30321b5241e1b18d91164923de04884ec91d71f7c2074875951a28f458a8a90903f223420746b187921ac210bc369042d122653a8a97246613e440f8e6a88b33a54300428187f63b2212ac6371c79001600282018ede1b448e4879d12b2255c480890b0c0e12244e3400597a233648e7828110ea05ec2068b6f06fa22e4207876f0da2271c32e8005129a253c4808bf31a621f443a6871f035608040f140059b421dfc0a8825508b207fc002843690eb1dbc8b142818ede1b44140895b1ed23aec144887523ad0a063688d31164e1c7c14087d090ff04e443f4421804e1082473c0dd07711c3e38780108613075417b83091f351ac6358860091b73e2439948d988c6229a457c25f114f054428a470f86c21c3a452c0fd0efd22565678bcf157910862108ac0911704e42a548818d161a240c148758732247a437d259140e060a429c4430819212e54e8c5d14d120f61d78b4b0bca09843f040bf930e02fc54d482387f6060a321c64319d1015e02b88f68563015c7724037806e015c158482180ae3ac2071c03700ae038a24bc057092d202601b80571e71201602b803710410e9e01b8057074d12be01b8057095d200602b80371b351ffe02b80371b091ff601b80571b0d137e02b84de8f4f015c3d3459f80ae167a385c03700ae1c2a3f2c03700ae3c8a1cec03700ae0e723f1c03700ae2b9a3f0c0571b8d1f7e01b8f408fbb00dc81747d980ae3cda09ac05702691d9e02b89528ecb015c6fe475f806e015c50140bf80ae02fa396c0370e591d5e02b8f668e5f00dc79946f380ae00dc3ef46a3806e015c76d43a580ae00dc1d2465f80ae00dc48c4635806e015c7ad462f80ae21d230fc0371e2100be01b8057005d184601b89788a63015c719452580ae3a9a291c0571de9148601b8e0284cb015c01b82648a2b015c72544f3806e1f82006c0370019128e01b8ca0888700dc3ec4411806e2c0a207c03700ae2b7a206c03700ae20221fdc057006e20121bec03700ae1f92160c03700ae1ffa044c03700ae022212cc0570fc508be02b880080cb015c032420f80ae1ff20ffc057160d060e02b8c7a8253015c6fb411f948629042038a46821f129c2d340f38ab603ca07cc0370fb903de29a892481570b9c07c82e281031bbc78982c3165901fe8188f1e80832d6477c8d3501f100f64b6878280772a5c6718a8680730d044c040378252276402089b105e201fc01b8039007a00ec3a989ad127a24fc5d68bfb02122714061855b1d9e13c429383a31dc100ee03f812913b200ec01b874d127a2f1410681bf0705010608f89c90156273460b812913b201044dc8037007200f404089ad05e61d4c49e893f175a2fec20881090746030c03f8f5f1389020603f812913b200dc01c803d01de27043a5893d126a2eb44078411082614041d184ab0afa2714295855b0b86043c27940418156273402083f1010203dc82589ac81ef04a44ec807f006e00e4179874f0a4e24fc5fd81091db22712040c0ab182e2732020c0ab139a18cc0f785d90c3e17542eb89d1182e04a44ec807f01562734020922f0df226b44ea82f31daa0e8c8cc89c480ff04a44ec80ab139a00dc01c89bd11b201fc4d88081135a0bcc3a7893d126a24fc5d6880f17f63ebc08480c303de09ac60b90b1139203dc0c189b915c6426c2ea858f0df22cc2040c08100fe26c44de80ab139a24d44078d2d1f5d060e01b803d1c510206094822e80ff26f409489d91ef604a44ec82f1025227643a688d913c2060c4da8771006e00ec49e8bc5041a083c12c893f17f624d45c18937176e31d41a989d50f4215f405589cd09ea07e403f8d4101de15ac17c852303e61444851818100aa0fec066811a80ff015c4e289bd010200dc03f803912be26b408480c70b063d8447389dd160e15445e3418380ae00dc01d893d178a08340df820f04b224fc5fd8935170624dc5db84f511b2)))) (q (q (ReplayFast.packedGroup 6 0x121c3c083e787f60cdc0c1439785ea383216ac84905a9074e31b83c70a4e130416e843303a6014216ec527206238e207fcb9712821fbc49a8b83126e2edc5c982f30ed235cc2dd8c8d07f61a8c3be83431b9a20041bf40a98cd63de465d4043832e0d5c442402b8bb2175c06690568047008c0548041099e0b740a085d501fe33ac00c803f072e010c07e83e718a2314c2f283af005629c21f5c2b319090f9e07e802b15590e5e26785ad06d504860ce80ed0241008e0118775099e00642998bed0ded01ae0358a44848b3af440440ff8b9a02a6267836a804f02a400c80271ad60912079c2dd008102a600c8027015203fc07985d50cdd03ce00c8ad1015203fc2d682dd01e646842ea896481532244054433b8c6a060a054c0f306761c34054433b8a523dfc054c0190152009a0dcc4b1029b019446240a981e61ec400c8ad101e602a44ef896707762d0c41240a981e62ac455d80190bf602a45198405029a259c91983a30912292c65389670a5219e40dc8b90860f1dcc2fa896681530064054802681e71734079836b0a5238046d340f380322b4407991a115762b0c183833b246600648248ad081e70cec00c802701fe259c07983c10b7a174c43f436b80320daa19dc33b0b9a2d1a1b5c0ff004d0426177881d109a04240858c75018a065c094433b8b7e188c2e98516860f17345d9852d168d0c061358fbe836706cc0fb42db959a2b045638ab90d921392155c857081d09be0ab8184846b1c5c63942259bba374c53141cf95662b1476a8aca819f0f1c06741b7845e21820d8c22304de089200dc1b700822a8c178874f12821fbc5538357015e261c49b8bb70eea40ac5038935170635cc04281b10aa2096440a81ff113a3ea41c0833114aa08bc19587a102f215f4545893f17f624f459384cf03f208d400d8a2705b6041a00dc51f01de15ac17c8d410a1e35bc168899d039e006a11ac4d315ca041c51341b180822a8c178874f12821fbc1ab80af130e24dc5db8a07151624d45c187a11f520e0419882ab030621542be83850f3e020c49f8bfb127a23d418087450a422b9451383b7040a080c0d8865904690c064c38259102a07fc44e822f00822a8c3a7893d164e24dc62c82db910e15f45458041154602d440180c9001606b40d48b9f14d20f9c3068ae315390aae0208aa30e9e24dc5db806f0aa22a7c47a8697031906de0208aa305e21d3c49b8bb70eea40ac5038aa712821fbc49a8b83127a2eb4545898702d215f42c186f311de23a4154924306aa20c444f8a9d015e0e14032819b0aa22b8c47a8a6908c20faa0b4c04115460bc43a78937176e1dd48158a07154e24d45c189870f420d0c1fd816900c601bc54f870b031b173c54d41698eea40ac553804115461d3c49b8bb7130e1a8c437833715362524345859282bf0cdc5f28948820b19141cb40e78c561bd408290b4817301046f940679a2240aa020c019004f01045508027112229ea013c04115421f340118a69004e05a454d84cf181e0bec28e8651185d010605c8067008102e6013816915361a3433d8aa50c962a7a033c067144e009c0738141060200fc0db8a3f02d22a6c60382ef162a2a7c325818c80cf009c073803f036e28fc0b48a9b180e2c5454f864b154a101c0af8a9c8083009c0738141060205a454d8a7b05b629a41d78041144e34d418387c9154a0cc46708cb50171010607381b7007e0b6c0a08a3f00820aac03342db8e2a009c073803f036e28fc0b48a9b0dee301c3258b15153d0aae07381b7007e05041808a3f02d22a6c4bc8c070f920bbc0c6caa506620632033ca8b0ca205a454d8a7b14d20ebc01380e702820c0401f81b7147e261c6938805154a192c3398a9e80831b641554027865606dc0b48041004e0cec77c827516990106073803f180e06dc51f816915361dd403d8fa50f922c2c15a8a2705de0dfc4418d3100ce2a7c16d903e804f039c3ca832b028206dc0b4914305f60cec65e82cf04ea25845a6801f16b2113c1b580270f9a303c28e8040804f05a454d8aa5036e28fc55086c50d1a19dc0138f9686770bec01f8aa501ce301c18081b7147e05a454d82d501860cec550818d05de289c06d80b886770bec3e685ad112234d469f40e785f6039a0c6c68d056a3e8a073c169031a2a6c0738aa5007e0cec29487610f9a2a842038164867705a40db818d204605a40db818d00360cac07380c3059e02e42ea8d3e817329ec0b48a9b154a0c040db8d350f9a2a8437b80b90d1a29a43288781075e45744a6401b85a60b4465e832700fa037c0aa801b003a03320c6c16915362a7c0738705154a00fc0db8a3f031a2a742d68aa1004e1fac48f82fb06750c0601f8c95205616946e9418d82d2063454d42ff8dae103a149ca9d037b175454f41b7837a18c40db82ff0b4506f60db807b0eea126453d8169153a0a4c00c892b0a66147401f81bd14d10a4e54e8293036e1f248af42938c8e29a40db807b0eea126453d81690032147401f81bd95161b4405f41b7954a05a454d853715421a3424c829300320c0454e81bd007e29ec2a98551130e06dc7bf851d0a662a2c3288a6900a6349c2578b191a02386229bc3010b5a2a72180c019007e2a940b48a9b080e0c0224cc16915360064294803f0a6e1f343e48aa1154a101c7bf8a9c860b360440442938526) (q (ReplayFast.packedGroup 6 0x90408787111812010455182f105e6189a150c6c700822a8c3d48aa70afa12dc1508c0905da0bcc17480ef144d190e552902905aa3022151c2a315a9189e51f8627144d18c68488a548c4f07bc5904623869a3da2224c17b051a1bca096c4c10c6e1cd2050c243047e0284008843f089204b2308c2d50b0516960208aa305aa1d3449b8c0315362b4c5db8987153e03f44528cb90b4a33722efc04707be1f8c373869b0f3d16fe34b81fe8b4b31cc45742d585aa12bc53d45a3978223da28ec2cf09d912be0208aa305e20bcc51f820b144d108e75e83fb0fb10b563ba82d50146295426782ed00822a8c4c382f105e628fc513851d151619441f08a9b0a6e2a840828a69075e27dc749874b0aa224dc49a8c03102220f216ac2ed00822a8c2d184231536075417982d5144d108e0208aa3095e03ec2d181f9099e0bb40208aa3130e108c54586510a6e2a840828a69075e1d2c4fb8e93126e24f42a88bb7175a2c9c2998aa724b207fc4d345a380822a8c1788a3e895f0bcc513448d8f1a1ffa1f0c1d505a90f4655387c5095d0e6e0208ba515450e265db8c030d1a261c68f876b1b16221c26888a6868b362c453429d89463e420c2c32306520d140c241c9853a0a844e5832304de0baa07fc98704c2096440a81ff117e060c45880411546178c7db85e10eea1c1434184cf15421d3c49e8bad126e2e4c3f0852103f2135c1cd84db110e153c05a80ff0192104454580fb12fa0e240288a690a3613042ea8a9d03920f541f0892d07a201cc77987c50035072649e8b27126a218c303848d087103fe0208aa315420a0c4a48261130e096440a81ff117e060c45886790e9e24f45d6893717261dd426281c90b46178434184db0e0a2bc40d480b50fc2104406485a5153a1bb44be8a690c56130439a87c501fe2a9a2d2c935101e24f45938b5f07c610e443141c984c208bc41d81c9035232a2141c28312d9168e0208aa3130e252413085e3045e20ec0e481a915e1160e0208e528a3b010455182ed05e2108c51f440980822a8c6278041154615445e38a5508a6102417682f105e628fc5138e7f20a22a6c1b1858288131474553858300de102228ec04115461d3c49b8b930aa21e5c2d187410efe1a5c344851c8b471e5c2a8807909ae086c232877f0b9e274a2c1c697076215445538f0911e90e6e2f1839a8a6f0104551868d15161d2c49b8bb7022229545c9853704f601e449a880f127a34c43ba84cf0b060bc401287eb15ba31646468cbb0d8e40ac1d4802f166e15f4721458380822a8c3468a8b0e9624dc5db811114aa2e4c29b827b00f2261c51f85a30306160c19582f70b4a330465a8cba8b4b0104551874b126a2e0c49e8b270ef614cc5538d811ae616ec1fd4583947e0104551874b126e2edc0888a55127a2c9c6d085828b470104551874b126e2edc0888a55127a2c9c92c85838a662a9a29bc5531e863d72056c935101e24f469887e9015a35a478145338f2e0d8c17b8fa105c635fc2cb81db00422cf43dc451f800601045518bd50662000c3cb8bb71b52099c28eca9f0b9e086a28bc3310eda01045518987056a0bc463b874d004a24dc49e8941099e2edc69887ef1caa12441ae85148193136c74980c887871d3c49a87690fa63634411426984d20fa2069c4e909da0f0c06980768a1f12741dc450181124362272c7bf0ade3caa270c60d0e4e252a067c52f019d134e1e48832895f32046a4801109c233ea24cc2f703ed124e4c38a7b0aa207fa204c18d153d0e5e3468a9b053719f42c9428f930e1b1c37f87030e022a74008860702ce1c7438f84830ebd0a0e3ba902b13a61f143778066810b02141fd827d12821fbc49a8b83126e2edc27a84670d16261c2a98259105e008c55188e50cfa2a843be876b0a9e1ff455385850f8a165c699816d07020a0c1c3416d83260a6c07d85c4810b29ec2a9898711010096178874d056a24f449a89411a622f145c187ef004a12441ae808506fe40041c2832b0efa1dec19881ff0fd6233441688bf0d8e121c258828f1f52065c0b5816f154e289c0b68a5105f22cdc575836305c60a642cb416d9a6629545458591166d021617882b50e9a25043f7835d127a34c42488bc5004a24d4407854f010a3a246f587eb030607fc25587770efa20b445f8387032605b40cd8493181210245538397090612b473d8a691516164428d85c2872f0e5c1fd4493917e18442428397851a0e5c258440985e20ad43a689410fde24f4698835d010a1fac3be838702da12445e280251d1207fc416819b03261ddc8eb8a9f030637ac49a880f18122a9c204865114f213ec27e848302020fec1468c74881312ac1a6854f0b22170c6c9851b153a299425680470d360fea1aec33923bd0216148834d05e21d3449e8d3109220ad45e2802512821fbc49a880f126e2edc1ae808502ee05b41ab817b070e2a9c3be877b066e23346168183041e20fc41c8493008e102451385010ad62a2a249c6c705e21d3449e8bc5126e300c15a8c75042207940ee8d750392354c4a98a7889231a4c3504025804a00a4108435d85220d34178874d126e2edc53d848901120fec43d87d903061a5419b8da106b9122653d84930da61b5c24886cd153a2a9c5888a9f1b261644545428f85e21d3449e8bc5126e2edc15a819b089e0a3c1cb444f8e2e) (ReplayFast.packedGroup 6 0x1f14150812d04e60dba004c07f14f604ec552828305aa0104551852702ca002463b854f0bba0e22004c04100fe29ec09d8aa505062a8c05e8a9d02ca0b543a68937180610144c3832b06620ce419b8a55068a342c34b818300ca22640fd85e907660024005880d071d07ee3148a2700822a8c03f813b154a0b543a689410fde24d45c1893d164e24dc14184c10a4e261c0df82d119e628fc0288243086624b433683d5154e1834393878d03f61c2c1ab88f884870eec23b416580822a8c16a874d126e2edc60185e1130e2a7c4528cdd1972362c45740bd94f601fc0208aa30b9a2a6c0b2813b154a0b5405e85d5153e2fbc65c81858656029a065c2d500822a8c54d874d126e300c5db9259019502f60b2807f14f604ec552828305aa01042e68a9b154602f43a68aa7126e300c5db92590baa032e0208aa31536261c54f80cb114a32e446c85e482cb29ec2e68a9b1542043c0b28184848309043f5867b03790596293856f02c909062ea8618831f0d04053418580822a8c55085cd1536149c552902905aa2b742a781658bb20e22087c07f154e039c552851f0d1a0e6c52a8d31166e0d8c36387eb04ad039e3df895e817b13043e280e680ff0104551818f05aa1d3c2be807f017a0594553818f0506090c0878a9d0b9a2a6c5458937126a2edc5c192591ae60d0c0b18a7b0a4e2a6c0208aa30baa2a7c0658b2882c70b540208aa31516261c13d8a070785043e12180bd031e0a0c0b28aa700fe09045458163021e15f43088935170637546b982a5186a29541a18a9f06d207e44ca84cd153618dc34f8184899b15f405e818f05060594553807f0c2224d45c18c35151635cc1a182a5153e17741fd8937176e090c4c3925124b221bc3858a7b0672149c3c1854f07131c8447b43698112218412180bd147e19140c782d500822a8c0b28aa70e2a15f44c382f7020a289c3a98937127a24d44a08bb7164e2e0c3f78dd514aa0c2454d9259056e3bec3ff426f8e9a31dc49b8941176e49443f792590aaa0adc1ae424382ca2a9c2be8041154602f40c7828305aa01fc5458a690e9e24d45c1879d068635cc407893d164e24dc5db8c030e2a058c1218603216228fc1378a2705f2201c23f837d0b9a246c54d8b5b0dd109be0208aa302ca2a9c2be80bd031e0a0c16a807f15161d3c49a8b830c061e741a18d730f4224f45d68bc5126e2edc38a80471cba10341be8b6f123617340f286e915360dc465c424394d201045518e8b130e2a744258d7507be30d426680e10c1a076c094836905d1063e05e8fa51549059605e87c5031d02f60b28aa70b2e01045518aa100fe2a2c0878243153a09bc2d785ab0f7e2a9416a874f126e2edc485851f14aa0a8c2ee89cb0b9e2a6c2ed8537017a13b453d42a3954a0b540208aa3130e2a7c649867d0c762be44e384811a1109be7938aa6848717340b1826f02ca2a9c2cb81f50b2a01045518aa100fe2a2c2be8a9b0e9a24dc49a8bb7101e0a8c3df8aa504ce295417580e102d213f412187410e8a2a7c8a6896907110a8e0b28aa7031f165c0878f2682cb0104551818f153a01fc545857d15421b447808a6902ca1e5c0b182a314f619443a58937127a24d4682884311a62e4c6988b271706203c11283e501c21824727897106fa076c0e488c505d2140c0038e431296316426d8deb08c612c2281c3e507c6261c094836985ee28fa151caa500822a8c0b1857d1dbe149c27384e915360e8c1dd8ec5153e0a8c6e984af18110a8e2ee8db101a50a6617c8bdb01be3e120c7c16304de063c550426f80822a8c1788257a16228fa0c7c57d0b0624d45c18cd9037905960208aa305aa1d343b48aa10afa24d45c18cd90f3a2a7c3688164830b1cdc2d9873882d30ffc137832880ff058c25b8591154e0104551818520522a9416a857d18120a8c60383570b1e428451f818f05d60b940fa8299153a0ffc372833d059a01fc0b48a7a831f16445538041154606148148aa505aa15f460485050a06063c2ed91ba831f2a7c36d8a9d1a9e17342d28a68830b3e942c88aa7096e058c2be818514aa37544ac8bf300822a8c850856b04ad06160208aa30b222a9c25b81630afa413417182eb05da06141218a9f0c32184a0b1c16306d2063a150c4c10c6e1cf20c7c1630136063c2be85a705422a9a151c041154640a45f142a180822a8c14f835f14aa37544ac8d4117e62e5c5134163869a165c6b3816315422a9c2be80b9126a2e0c3d08f3d2055058e2be871502c607260208aa305da0b5417882f3154a28fc513834105a206fc0ea81d11312142404a41638e2a01045518aa70e9a24d45c18cd902c60a4a087c4a705461b1c0208aa3130e043c55385910b2e2a2c37e87070e062a8454e8a9f03922a9464982d50cfa2be465b874c83932a840b88a9b00822a8c33d8f99214228fa087c10f0d8e15f40e48a3f0542010455182f10f2e3024112858b0bdd0a860208aa305e21b1c2be9029181107263638041154615f40e48bd10f8d07260208aa30d8e15f4321810f0b16043c3cb81c900822a8c363857d0c262a7a0e4c04115460bb41798d7f144e3e941a080d71b661c22087c7a9021e40ac3e58aa70bde089425381c91439043e3d48aa70d8e15f40208aa30f3a25645f9810f0f962a9416a874c821f1b1c0208aa30f522a9c2be84a70542))) (q (q (ReplayFast.packedGroup 6 0x133c03f80a107aa00e453487d718e606fc07f81c1147e144417b808c807301045518a8b012a289c03d800908122a8414182d50e9e24dc5db8a07127e2fec49a8b83127a2c9c4c3840500721e5c92c886f0f1a490c02d40a180822a8c5458095144e01ec004840915420a0c16a874f126e2edc503893f17f624d45c1893d164e261c6b28727014229a401c879724b221bc3c6805b8d460fec00d87a100b60eda050c04115460b543a7893718061f5c63981a501fd025603f8ae480f701ec5524045870236841bf87830cd6124c30f403989822a9c3e2851b07a217f43c28a54801329ec2578095154e01fc0228aa10142002452a851f154a3b7c838899913021efc27286c10692230c23a852b0b62171a004c0a1153629ec25780451542160c49b8bb7180601045518009012a2a9c4c38039154a1a3456e8781066e0d12051c3d5131902862e68a9d14f612bc04a8aa7008a2a840b88aa50a3e29542c1893712162edc06a8a8b0b9e0a8a022ca7b095e0104551874d14f612bc04a8aa70f8a01fc3188937176e002453d84af012a2a9c7d28aa50f8a01fc4c38331178e3f3c022400994f612bc04a8aa700822a8c0508a9b0e9a24f459380a3154a00241418aa0814741c44c084e50682182a004c00914d229ec2578095154e01fc05180d5166e043c54586c71855028653d84af012a2a9c0b885cf1925025604a8a9b0142173c2f740a18b0624f40508715012a2a6c09d85cf0c3104ee0048a69014204ec15a81650c062f1449a8b8312821fbc6c0816906ae34c404a8a9b14f637ac256840d16de079402380bd144d05a60a487a117d60e140b783fb081a20ac5b791e682cb028454e86d10b0624f449a8b830f3a2c9c3cf80a1153a1b4409d800914d20d5c1aa8d311bd612b427c86f2827729ec04a813b1535028653d80951536028409dc7f5147d04ce1ef80cb87f63ed41d240a19542025454d8041154600245348a7b017a289c3a98937126a24fc5db8b8317f6032c55280a1067241d43c140cb9e7a17343ae8c07153a3f0c54f40bd8a560be428c40a180822a8c0048a690e9a24d45c1893d175a24dc5db809514f6261c050878311ea0cac19b8629144e011c05e820f00ca225c4628fbb1b5902f6230846516e102860208aa3001229a43a68937176e29ec4c380a10f020cac19b88a70c5220842318b71144d02863a689410fde24f45e2877d08ce011428a855506ae2f94157826111c6278c418819a812b04ec04a87690bc2032c05e8a5501420cf42ee8a7b00822a8c04a8a9d080e0b543b4800914d21d3449e8b27126a2e0c63084e3130e02841958937176e1e0c022835707f62174207888f04de49649288515027e153c5d68bc500ee168c8f08513144e177c54540a1812a2a742038aa100822a8c16a800914d21d3449e8b27126a2e0c63084e3126e49445db925912821fbc05e8a550ed217840658a7b130e05943c187810a9e011428a8679069a0d5c09f835d1b120c94191840f07f60a9c11f80a1111e217403b826f097e07e423e864f077e1ce409986f082cb101c0208aa305aa1d3449e8b27126a2e0c63084e3126e49445db925912821fbc49f8bfb0ed229ec4c383390ffe083c11783571f52204c4308629070a289c15b8047016504ee04a87690bc217540654095817a295453d8aa51e7a2a8476f800914d2010455185e1095e0d0459a874d0c5219e449e8a271a622f1404a8a3f056a1fac4f18619037e0864355857a812b0d040208aa305ee33cc0ca81bf0d56025205ec00914d201045518a7b130e1dc4257874d126e24d449f894118062e0c5fd87ef1baa02f409d832b06620cb43148aa51dbe289c0b4816503060eb40be8aa10327167c2f2417d99de2d8a0b4cd731f5205e454590d1020d05961a9877117d634ac1fd86351d7a2a7c3ae8aa082770d4c3b8874d126a2e0c5f58dd51a5625043f7893718060e041bf816f0c3e0a141fd8809111a223c415885d033604ec0b2885b03050596142874d127a2eb449b8bb700c60eb415b8ed504ce1c6c38c8fff0aae11a41eb843a82771d3449a8b8317d624f45d68bc5126e300c15a85df055e197c57e81fe817b29ec257835300120cbc1c081930332289c29582f90416015463c4045926e25040228bb70fde19ac3c04045926e286c5db91db0a29002605e8a9d14f60024550813b1536011406981650ade41c4553817d166a29520b2caa519260592069c527153a2a8454d804502d240c42ee80d282fb0104551877106a607ea0b4c07502d22a9476f82b882d30104551807f05aa101c553851f14aa2cdc1b1823f0d8e1c040b48b2b179d011654d8aa1008a05f4356827904da2a94203824282fb011454d8aa10a4e01fc12b8aa50d8a101c45a8aa70a3e295459b836318fa199c0be832884af40c433c80411546149c57487b3154e1b4406982571f3228fa069c72101a5095e06e8918808b2a8429386bd0ade01145fa86c0808b0104551826d04ee26645538c8b008a301c0fdc4af171504ee05e8a9d00822a8c0048aa114f604ec33c81fb0d761aa413c826d154a2a7c0028243954e147c5758a5483f70b7453d413b85ba149c09d85d30ba202442f8413b83ae38f2004c0bd153a29ec0048a9b0c6e0f1c2e78a9f0982149c21583d500fe04ec55282d500822a8c3a6893d164e181c3fc86c7154e) (ReplayFast.packedGroup 6 0x2340ed8c6d03d63ef439440a380b60d0405c8937180601a46794085803619e433d8b35153e08fc4c44069837e07442f3898900d1016e01e8a9d00822a8c00d807f154a0b543a68937176e016c54d8267080e295455382f7166e350c3638872810300e400d807f0b9e028c283405b80362a9414d800900822a8c55282d50e9a24dc5db80390812075402d815b0f01016e00480411546006c55282d50e9a24dc5db805b0222295449e8b271a6201fc8158c93051e2cda02dc55306721e1a022c5cd153500f600d80411546002401c807f15c629a43a589371806173454d8c7f037900e601e8aa500b62a6c0b88aa700720104551801b008a1d2a02dc03d154a016c2298e3100822a8c0048a8b00361a3c1d8874b13ee24dc49e845f180634c446685ed175e28fa02dc04115460024545803d154a016c3a58937172602fc1788a3f05e6289c04080850cf2300c54d807f0bce31cc0df8a6919e6422429a878908ea170205fc0850cf2010455180091516016c3a589410fde24dc5c98c03153600f401c89871e8a02fc51f82f70bce06fc7bc8757197e330205fc04115460024545801b00b61d2c13d80850cf202b44a087ef007224dc5c98f45127a34c46018a9b130e233404ac5e718e63de40dc408580822a8c0048a8b00361c5402d874b126a2e0c49b8b93153600f4552803904f6261c04282ed05e20bcc51f8a270102106c0e4896b0752295455382251e9a3af46b98811110e10341648442810b010455180091516006c02d874b12821fbc49a880f127a2f1449b8b93153600f45528039130e3d14042854f13122e74660824f075207fc107882d1026025451f82b5070a27ec0628103005e084204ac03d154a20a44c4408580822a8c0048a8b00361d2c4a087ef007224dc5c98f45126a2e0c01e8aa5130e25ac59a8aa7044a29547a68ebd1ae623aa040c54f131233041a3807b8186244a02dc0411546016c17682f105e628fc1f08a2680b700f45528171154e00e40208aa300361d3c022c93517063da42c9403d807a006c01c82d500822a8c0048a8b0e9e25043f79001126a2e0c49b8bb70eea2a9c8158d731b02058a01ec03d00fe006c28f8a55166e31f41b18d931e16010455182d50e9e25043f7893d164e00e429985dd119228fc0fb8ee3120d00f60208aa30012006c16a874f126a2e0c49e8b27126e2edc01c84cf153e3da468f8da9154e00946bb8533147d00e60208aa300122a2c00d8039007a1d3c49a880f00ce0114552893d1a62016c1568291072e1c7a033c17702f6384a02dc045154a006c01c871500821f3c28f879700122a8c545803d0e9e09ec1cb80ad0a01011601c87bf154e301c1ab835500120104551801b151600f43a7893d1a6224dc5c9834d0e2a0d045ed80450f2619e402d8a9d216228fc3f586190bba1a9c10c88b702aa3e1202dc6790eea00240208aa300362a2c3a7893d1a6224dc5c9827b0da202b478183fb0fba3d1c45e813f09622efc05f40458a9e262466080c3084900f600d871505aa2a943df8aa70392301a01cc34d00361c5403f80390392301c01e4039869a01fc01c803d8f6a2a9a01cc03d00722a941a08c06807b00e4552879100722a940208aa30e9e24dc485834d00fe26243da834d00361c545538c07064636c43c78229153e322c30c8b45153500e600480411546006c3a78937176e0d34267807f130e00e419b833106e2295401e83970aa2011436384890f6e1a8c5534045927a34c438f801a807b1dd40208aa300361d3c49e8d31126e2edc68f8a9f007a1dfc6ce8066807b006c346818c80731dd40208aa30e9e24f45938d31126e2edc03f8039007a1e0c848902a8073006c0048da9153e1dd41cb85530aa21e0440c902b051e019a00dc04115460024267807f154201ec16a828300362a9c3e281730102295454f833100722a2c13d80b9126e24f449a894112922edc593880f0fde2f1c0228381069a0d443db80850dea2d7c54e4045954201ec1418041001200e405c8937176e281c267801b154e05cc52a8aa3178e1f140408a9f05aa0cc454589490d16124c416854f126a203c13d807f02da195c709816f010900e603d8aa100362a9c0b98a5506621f1416a8041154601fc7a88a27172e24dc4a08bb70fde2f1c2a78039069a085c1c084b90b6900e6550801b154e1f1403f87b480372a8403d828305aa0104551805b153e025427a874d127a24d45938b83003629a46a78a9d24863f0c152878d06ae1bca00dc039147e0104551807b05aa1d3449a8b83127a2c9c5d6809509ea016c54f879715420a0c004801b08fe2fac5d186e1069a302424787f908262a7402387fb144d00e60208aa300f60b543a68937176e2a841418009140e25043f789351706025401c8a9b099e01fc57282f703aa33cc046832b05ca0d34022409580b62a7c550807b050600244c38a8b017224dc49a8bb7170616ec6b992290ff9016e0c68039954201ec14182d500822a8c00489870e9e24dc49e8935176e2c9c5c18a070072025455392590b7635cc02d87fd052502560208aa3154201ec16a874f126e2edc2f0807f0f8a05cc04a8a55014303f4088409585861ed202dcd730ffd00e65508a8b00722a746a78a6900f60a0c2f085d50b4900e6545809500f600242048aa10506010455182d50e9e24dc5db8a071806)) (q (ReplayFast.packedGroup 6 0x118c399870f096e489414d83f3160104f6144813c89a7488c175447787f611da266c4f902e5011631c8044897f0bbc3fa81bc895f1a8c7e1404583aa011430044a981e6030224fc4630811126e079800880fb134c03e44938b9a0592244c2570b9a006223bc6810cfe060a23ac5cd124d11a621a82aa88c717440794155864e1ccc0aa446186823f2c5ed80df05a60b5c17b8cbc88bf103c446876f0cc6325c1c887f888b30aac8ad8008889b381c657902d0811112e0cd81950cf6056a223ca910cf62a3200ac015150500ae2ec85d705f248bc5d8802a888b066c33e819485bb3e3c36f42558dba2dca0e9c0cf03a60b743598254888318fc300443b866e07fa015c5cd005510762ec82e705c6416c0c585cd0bae334c0088dd105a60d7c20e843b0d6a450a21ec71f08c21c8a21dc2f70baa173420e904300ee1b0c1a480a6853f350414f856a88670ee457240078c1a1c9c4a580070ecd10ae1c784e880bf0e3c155405d80be01721a1c0030685102e03a8c3e800b19f4002403d8ba200f2004c54b001110262a38008880f46b4004412f825e00221f0c44700110f5e2b1800887a3150c00441318262002209bc13700110f3e2208008879b163400443c98b1200221dcc58700110ece2b080088737157c00443978aba00221c7c55b00110dbe225800886d716640044369887a00221b2c44d00110d8e2228008868b1dd40018782833f1dd40018adc80bb017426f400b8016067a1a1c98503190cb6305914482830504064403b80760632194c00308150c7639d818c8177149c05d40a38936028a18cc2f518450c2631b830881ef0be446b40e381ee10aa000c00101c5041617c8104860f00a43f0430180ea36ba17dd13502e50ba689980be85b712dc6a8408185f20202125c2f704950b5618183e081e31efc07842c397b206d215bd087033506060c090a88243013c29a812103de013c150428f809e18cc14742ab8a8a0022151c54900110a863198bb1051e0aec3bc429b8a9a0022149c1e905d10a3e0f7854103623e9c6bf428595ca12dc0f580ef05fa0b9a141c7710f4109ee0018ac9163e063200cc0191c8109e600c889484e7006422c426f80320b6a02bc01900ad095e00c88ec84a300642e2424f80321812126c019125d092600c8318806700640194247803237d2122c0191c41090e00c912284830064123423f80323292112c019229107ee00c913883ef00648e141c980321f3a0dec019149106d600c899a83370064560419580322b1a0c6c019159905f600c8a7282e7006454a4171803214ea0b6c019150905a600c8a3082cb006455c4163803219220adc019155d05066b28a5881cf0f8c0738d44827313c443b83cc81cf1c9c375406d803224045f9874d063100fe00c8acd15823d645574003807e324c0019092807f002400186b700da176c01f40d380320932036c5db00061adc0368327047e237424f406d80061adc19e8f89088a177446e888a807f177409c40278cf22af45688a4d158a44cc600893d159634c41624017802e29c2011c565001100660138023003200fc07381410e9201b41b585ad0b9a2a0c53e868d1fe21754210406d912201b429480090bf230ea036c00901ce01b42948afe80db2bd429480e70282009c3b68775003200fc17d89550ec60d4c06987a10afa01b41b240d3804e2bd417d895501ce05043b6833112ae2edc8a6861501a505560da8248827b0aac118413b81fe02fa087c567001103fe001800881e704e400440e781e6002407385db0b7a177431040e785f6002466880f301ce251429687630c822cfa073c0f3060e002206bc5db2371035618e80c08193050452f40bf807e2b3a05cc3410431028e27883b9079217fc15c409f83c606ac0058c96810b17542ec85d7027a03d485182ea810338c406b85a080ff0d4c30f837b104e07fc1288e5880fb0be471880d70e8d011624e85f7079d010624d83c910a100f62e985cd109248bc17c830080730bb461082d0806b083c3f2881301910096408872c803b2f447b4401b89c61bca004c0411546002401e8a3f05e2006c3a68937176e133c00e8aa5004a347c54f85d500822a8c004801b147e0bc43a68937176e133c0128d1f153e145c52a893d164e00e403f8987153a00d45538b370d8e31f46418fcc806b0bc43a68935170624f46988937176e1da41f586d10f56281c3cf879d1b021fb46f5401d80822a8c01e8a3f05e2006c3a6893d164e34c40518aa7013e007454d8035008a2a7436887eb0cf22cd42dc8080808b011400ec03d147e028c553804115460bc400d874d127a34c438a801d04822a7200ec03d147e028c04f8341154e010455182f100361d3449e8b271a6200e43688c290fd60f5433c867b010a2cd42548a9f064e01f42ba85b9003a46ea051c041154600f451f82f100361d3449e8d3100fe1ecc0b880e7153e2a6c54e867b0589027e52a804115460bc400d874d12821fbc49a8b83056a00e427a8aa7044a301c122805b9f520e1201ec0390012133c03f803d00b6028c0ea817105ee09ac5728cf3011a05841a082e51f3e1e5404f40a380b600f454e801b1536028c05c867b153e00e400d8041154601fc57287b3144e2a9c11282f3180e2e2a05cc03d153a2a6c01c804115460024267807f15ca289c17980b9037e32b205cc2f722ca) (ReplayFast.packedGroup 6 0x13c42d7846d055509166db8504845b0964470421f86de0aaa06cc00d02fa056c0b6803301b231ca10bc639208d084e330865d0dc210da0f0c21d043e191402941d7a0f602420d9c5dd0bb6185a0d1c5db0bba03ca0c0c6d905fd05fe25686d71a1a050a09dc131081104d61d9812d86de04261e482aa81e31b446d5409b871e139a038c3931595003633c8071089611140c6800d02da15bc83880bf0f2617340788ead0a26355419085d31c6e0b6c4d7809b080103c60b2842103361dbc2b78173125205f427c83df164e41244ad8353122e03242be809da0ce0aac20483cf095d00de1f18410801b19e4038844b088a06340cd8195006e04d407f80bf0cfe0e6c3c9800d09ca0322006c76f02ca1b240b981b51a5625644ab895b120209044858d311b9e0b24163817d1c620f1425d847d0fa235144338435001a13cc33188c5108a08b42588deb03c5025e1cd8792810f110c460406d87360aaa01bc071089611140c6819b006e163c91283d507fa12941f983f902ca03c405f892502fa059405f87f9120a22b404d867900da06f419981691cd60e8c13981b309a501b617b8974806f01c42258445031a00dc03680870b9a0852043c087017e06540cd83f70a36488c175850b03b615f41248ced19b101b6038844b025a01c4222818d010e02fc210844b033605f404b81bd026a01b4338816880db01c4222818d010e05940ca82b5006e02fc21084f5033606d4177804700da0d541ab809d1242256439182a5095a1bca04ec81d120238b412a847680db011c17790491f860f741ec895900da0274084413580e217342254097810e02fc33885cd02ca1dbc04b895924821e7204bc4cf120204ec3e8403780e211140c68087017e1084267819b032a19fc225834d012e04d42e681651f86256448080370fa219c409dc1db01ef075417b9164806f02fc0b28fc312ba1fbc0be819520920f740da81bd056a03dc0b482ef070a05240cb8036826b01c4225812d8a36488c2864097869a021c05f83d52092124a043c217211901c60eb81e1048a01c41dc809702da021c3e28180812f2b940e985131e3e0c8471b85072026100425c85c2810f078405f80190cf2075c1228ccd00e2066c0c683b90006059404389010ff20f5491240878d121a2c0da890d129a25642448a071a561e74043848b110203243318855046205fc204407183c20914038809702da04ec0b9816503a605f42be819b0032285c152409781fe02fc0b984c50cf2075c0f08245199a0634038857d03361a24345800302ca06d43cb80191bca0c8c152895912ae205c5db890b1b2a281c0be8881098218dc41f88b1026a025c2d7812d0e7e129c586413582e61f444338d45035a078c1438c96812f05cc0b282a512b2205c6ca817d0c6e130414b8e7d019207e41528959102e36540be80e308620f1428f805080e307840cd867903ae0914666818d0d16000c0b280710f8a02fc00c8097052e068c09a816c834705cc0e9817d07be084a09ac0bf02e60634344868b000605940da8323026a13e40be41358006063405f81bd052e03240b98165036a130431b830d07aa0f8c1f280e3077a093c7e18957176e281c09a81a3088602c62e980b0849f032405f818d0d1606d41aa835707f6220412781a383460942186c1b502ca000c0c6868b0d1205cc05f832317ee0774186904886472c9c480895b1f8e1222186c0bf06ae0d54262818d0d16000c0da824f110221e41fd424f817e0d5c0c680030aa60ce4503824f129e15fc48782ab027a483214bc17302ca06d4695895912ae24045db84f902fa074c0b68241140e0b2416388811a8a104204bc0bf02e606340da830d03a605b426282970192095c1a980970aa63a741f1888105920b1c208430d82e605f41ef809701920a5e2e9849e812f34ac4ac890117ee076c8bf407183c2066c33c81d7048a33340c6868b012e0a5c064813b02e605943cb80191a5625644808ec309f205f42608637025a171c7128713007a01c40d04297812e3334001819b02ca03fc05f8019052e05cc0be83df0c0e412447f834d12160c8c2ce82aa852f130431b812d0b8e170439f87130a6a0a5c91c84a10021025e0b98ccd02ca025c07f80bf00320c341ef817d098204b42e385c10e2614d4854430d82e6000c109819a84a303cc20442138192181c82488ff164e0d541ab890b12b63f1c20782ab0812215c21a8663046205fe0d18462812f05cc0cd8165012e05b40e9817d07be03fc0bf41818f6a084c37d821682ff02fc1a99048812f133c2e9803d04a242a40c0809702fe2bbc24c82e4848b09140eb8cce83c307842e68244846f053c3ab41d7873609142e6838f03ae05f40da819b046e11fc07f80bf031a1a2c344816502da1224480854f0032095c12283b3067a137c26641d78336059407f80bf00320634344868b048a08dc23f854f036a074c31b816d04ae12243ac83970766153c0eb833d09be0c343d781730746030c26284dc8a3f0be473f44af8ba603ca244c94d12b212ba11bc13b0a3e0e6c2a7839707661e5c24482431e0a04dc00882371f120ffa28fc39b04890ece1cb83b300ed128625082a28a33172c2044517879a14161e48010894f12e425387348a0704dc1e6840889fb0f242e144e587362cd20f0c6790f96078207bc5d301ed0b3616684df8ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x88c18f90391cde0cf455e82551a4618241ea83d903b605241a68351069e103c0ff856b05d60b8c51a80e105da031c0cc8106829302fc54489a3068e01d452682b51d4605243968182868f19c407b433d8b9a05fa18fc01b002e05fc13985cd0725088e00d822302fd01ce0b58d32803701cc00b817f04e61b2c00d80c91a56255c006860b0b9a059448582e7138d006e00d8bd116e9006e365860b0e9624d45c1879d1b021d2c49a8b831ed205ec49e8b2709ea173400d91c680e7005c0bf827300e605f40b986cb019234ac4ac89011b9e124a17ec57d00d901ce00b817f04e61d2c49a8b831ed21734039427382462b2c0ca860b0e9624d45c185cd247505fe00b860b004609cc17e800d017e05b40bf824702b610842f288f312120b9c7e442fd85fa1d2a18bc9ef050a28ea17ec937180616a449a8b83126e300c5ba86cb1ed2464463f831084e7005c30580230eea06545658a7114ba2a0c0918aad0e962f4c1d78937126a1f6c6018871170606fc1398cc91a561a1c32c86e3047e13d42be860b07362024204816702ea172c78b8316847f2a0c4cb8195223a08fc749875685cf10d4167c3b900d904ee2588dea813b04ec04e879285970d043a68cad126a06fc5c182d10c460a6200bc01700460ee41cd84e50556102423881d90d82102c57280de83870ebc58e413b82762efa00bc017038602fc0b9817d033617340b283df03b22cec82441c3802e070c111c5cd03ed070e00b874b127a2c9c0e1915304461dbc2cd42238e9624d45c1834124760d3419281d983b213920e1c0170682139435d8bbf026217641654017804605fc3a58937127a300c59383410446070c0fb9111002e06fc1688f8507362cd4665828f85f2079a00bc5e70fae005a139cd1d150505fe0ad800d033605f405f8173032a05b4019876f18fe10840bf84c51d8a08fc47d8c03115616040a788cf123e1f72111c39b004600ac66583410f26079c1698f8508160bdc11141e783ce037c77e424f87aa4902126c131064908ee1468278810b176404285d706be0d8407a90ab0a21081e1b181a3001107ee17e828e83b304c45df419186c206420d0c451055505663f581bc82af0ee475082aa81bb05840ab8099821213c2020c2c90945008e0118e310082036c04c404181fe0102047c1a9060d010601182cf1f4a010404780dc82472b2c1a98a5c811f008c7188577068202640ac8459079e02442ec807383ee0d4c1264041804638c42bb804106920d0409180730a260b9c2748321074611cc0d081cf0b8615f404740dd8046048c0398753126a2e0c06e4189832e09ca06ece310aee0d0404c815908b2182c1e780910bb203720acce310aee0d0419e40dda47607da04cc57709e2093c23c90828047008c0ec809881472de42f640998046028c43b80988147026405180dc82130024703840881bb15bc29384ec814702642b785270146116422684e8814702642b785270712037405d823b18e20ffc91c84b509f9026601181d901fe0262047c08f03f502663c980990bea1aba04cc793014619e409180731f4a1d4c49b8c0301322acc0fb85e7037e2d8416b4099824601cc3c980a31f4a1d4c49a8b83127a2c9c6658791021205644db84f1218e1164048840908e2284c04c845082b30e841558009031234ba084c79301463e946658791021226dc27890c701220aac59c8fcb0bb20d348a98d5b0b3504263c980a31f4a332c3c8801f1dfa04241ff831f04da0aac2d7815882130f8408440a39986028a0ebcc6f1565048e0eb8123040e0d04718878b067b048c1b18459049d0b9e46a8d54840f075c2b781d98f26086473186ad0d56037416b82d305ee076400f903283af008c23d81691f4a075c1a38349017605a47d281d70082056c1a080c9068e05f4029820701fe05cc0ca800d033602fc21083531a562c544ac81bd18a6240417b85e705fe06fc7d6420780820d046aa851309d23a7c22c4041808238c20ebc20702b6260405f8421032a00340cd81d701920d4c6958b1512b20b9c0de41d782b6260405f842103361dbc0ca81d7037a40fc58a8323923e0d344858bc31f95075e17b81d705a50c362d18076840f260405f8421032a00347618929037a05f43f58921109a081c0df88e720d90b9e6298d1519e50b3e1a383490175089e2ed8b4305ad088e2ec81d882c7072c173407d85e6288203ac2f1149901ce23d807d00e60bcc1674073861a01cc03a82ed00fa082405d805306463e947d6850f00a6058c113822303d62692167c07d04120c8c2b781bf059e07542788a2907461f6a199c5d514550c8e7d2856f061a01cc03e82ed0c520b4410c81bf056e08240ea82f3145e022c514430d80fa0bb4718862905a60b4406e807703a20822113c05302c6089a03ec30d00fa12fc0b4430d861a0c8c0de82ef02d20e0c06d86290a5e09d47188d6108510c8e176830d1052358419180dd01750c8e16989db09e10c3607f830c815707a405542e783d23274173821d03160a541b6430d817e056c1768023061a037406d816905de06f47d2819503ae032422c8353086a2cbc0cd821906c638c20ebc0dd00460d0464c84e50f22075c03b8471077e431c155430d80460bb416984ed09e238c474f84790ca60aaa17fc01909f2059214bc6d316e50a1e0bd8a0a84e706643af424f89da) (q (ReplayFast.packedGroup 6 0xe66bd80391da601240df85e711e62e0c17e891680930d040344039868209dc024840a804f139400d834100461dd46bd8039158a2b2c5598027011606fc034cf8500930b4418181e68073006c00b80230cf20d04202809500922a445468039059501268a98d7b0cf204541a6835706aa3f2c114826d00ee114c024874b098a24f4698871d0e3e0dd4056828080930d045408a7d00921dbc5a28cf300d2243208ad153022a1d2c49b893d126a2e4c6988b830e3a1c7c4b88f4d1e8e0ab41404115868229f4024917b19e62564034cc5300d102566bd867906822ab465d81bf00b73e1414782d0803713941a08023003602fc0ca815b012a0d347e590b100b502560cd8b15031e06f200dc0231af60e6c33c8341002e006c5628a8915962acc54c874b011624dc49e8935037e300c698880f1f0a0b442f281e7022a046408b83a30606293446684ab0b8610b42be8e7c8037008c1a0818f00360d347e5805b997a0a64168401b8cf2008c00d818f10ea0b0c024874b126e24f449a894118062e4c6988b830fde3da47a68aab148a0bc44668f451e8e0252024c9431f3228ea018c8bd07f9006e0118997157e2a0c5568a930ede063c523874b17a632ec1788937126a25042c081c518062e4c5c187ef1992356c7a2833a802f005c2e7801b017e005c0188049069a0d4c02d80c88093006c0ad804902ca065405f86d10062008c0b68247002e088c1f2879f12b2314c0a485e4809300c400b839b059e0ee402485d908120d940978ae88063008c00d816d02fa05cc262815b048e065405f81b50eea00c40b286d109f23f8c47f86910d1e2e4c646823709b5006e00b85cf0036008c0898ab315122b2c53b874b127a2c9c5d689371806005c0188abd03ae0d9c54c81498cf201261cd824d059d00c62ea801680530a4454489a30e862a64749806707f6064a00dc0170b9e00c41aa835306ae006c00b80230eea012427a817f0292294452b8a4f0e9624dc49e893518062e4c5938b8305c60a5c37980290f3905fe00b801b00620d4c368817f05c7175452c417f802e006c018814980920d3402dcdb105c501261aa835306ae0d34011874b126e24f449a8b931a622c9c024805b02fe295c5298977149e0ebc262814882ff17746d885db00da04d407983cd118d05263128e9307f602e62cf87dc80b7008c532817f14f101263a5893718061b4436b83fb060a17546218aa9151e29b41d78c73098a3a4c2cf4031802e173c00b804900621d2c49e8935164e2e0c69587a514ae15f41cd85d500b61caa018c0170036012419e80b90e9624d45c18d2b0f3e1e940a4803081731dd43a58937127a24d46018b931a622e0c695879f0cea00c41cd802912f6299c7a68971077e04fc05c43bf8fba1d7c348822d83721c8a014c6750e820ebc58b8c730fae3a4c2ac8691005208b219ec33d17a2008c18887a5029315f40a4433d8046299453c874b127a2c9c0bfc4f90609012600d801700461b4419e804902fe070a199c2f105e629041428a2882ff1b443a5893517060efc11183b907ca3ea457283dd02fe0bcc199417f92821fbc1c28937180605fa1f2c77100610efe36c86d7030213d436883bf046b1bcc11a8808877f0f9427a8775077e0f721fec59f07b312c43af8724877f1d3449b8b9318060efa024c01700361b4402481c38baa2aa2024c0170036008c19e86d1038601221a4c5811ae608d66ea803083871d2c49a8b83126e2e4c601834907b901263a5893d175a24dc60180230db21b5c3688775030210343fb83d903860bc4179804907ba0ebc11a841487bb175453641c38e9624d45c189371726300c1ee83fb0e9625043f789371726300c1618f450b3e070c52783f9998e1f7a1f9c8cd038d0f6601183d907cb0bc4179839b0baa28ac29e8a4287b30fec3a589410fde24d45c189371726300c3ba83d907bb0efc53343d985863d142cf85d518e629b21a4c775075e0f6416184c51ae6323433a87d7069231ca1ecc5d5151d0efe44783af10121d0458b86751d2615621d0ca3b050a288a19ec6d1060b175453f42e3877201b61cd806d06c60d94833807704a204c4498401b802e173c00d424d86c60ae200dca7100462a0c3a58aad126e0ebc00d82ed05e20bcc5238a2f050a447420d401b8046005c126812300360e6c16783630cd20ae200dca7115061d2c4a087ef126e2e4c601801a849b008c00b82e3069a0d5c1aa83051b621d3c49a880f0b9e29c45418aad075e0cf412643499d2609843ab434798122e8c247900e867b0ee45728460849b2a0c3ba8a93223a3dac5ce8e93058223842ac845320ce093403b431f8bb60942171c023002e173c1828a8305c61d2a182c2f105e6291c5178341010215cc28442e392821fbc49b8b931806088c538801b955a0ebc32a877515263d1400d8b9c84470ee40a4c39b00b70b3c20483630262419c10c401b955a29c44cb87d71a3a362c7bc8764802f008c00b860b0036066c5628a6f157e2a048cd874b126a2e0c3cf923b0f86066c3a58935170625043f789371806264c55581490446291417882b500b60c12111ca9115561e7c69682b7060a3ea41c2817f8e3231ca0a4c3af17d636042628d731d260fec2cf8c728037005c305802302fe09cc00d80bf1346298c5448a770e9624f449a893f128234c45938bfb0fde) (ReplayFast.packedGroup 6 0x2c9c698893717261d0c4d18017080a00c404183511e8a013452685d504f202a460182f708360e8c1d881ff1082078c632839b0cf200e415c404d9f320ad40364031817e268c20280611d263d1401883a3069a0d3c15a840d149a1fdc858804d157a38b43038a3507aa14d4040804f10c901861df868f0fb900a653180bf00462b2c54c8a890e9625043f78935101e24f4698893718061d0c4d18017080a1fa42ea8abd0daa00a452682b50062028c1a8838502de01ca018c32f070e051c0a58ce28053298c05f8a9915121d2c4a087ef126e2e4c3a189a300520d447a280a91726300c3ba82f708360ec41cd8757044214fa014c1f90baa2af436a80bf15322a243a58935101e1d0c3f489410fde24fc5fd893d1a6224dc5c98c03134610141d3840d07f61fdc030804d00520e8c1d88031027e38b45748a350a6a020402785730976016e2ed847d085a10fc2014027802a005c202802300360f9401381b5032a05b40b980c9098a016c695895912ae256c4808d3100c606f415a8723087a17540b28d451d46219c44384b10592021a031c1951a56256c69889591202314c4ab815b036a10140fc85d502ca307c6a2805d10ce221c16382c9082213cc41a88bd108a071c0f185e7055a237a02dc02700b501867a2859f07f1009e00d801700c60f940139191170d009e01180a5004e018491f8a5280c310140118bd105860f941888d2b069236040a184c50e96296404483fb126e24f442288bd180634c45938609110e028c00e8061027502960528a531a5625645f982fb0e9a2e5c1768121144902965e883e5080a0c4469583490f3a1e7c52e89770afe0d541fd874b0fe622f449b893d127e2e4c6988bfb017201842588deb0e4628dc02683751c5a04ba031c01500c6107c0e140638036005400b80a520fa1d2c49a8b83004639443a5893d1a6224dc6018935098a0b0c1f28655080a0d246b8857f0736018c36886d901e20bc417980a3148628ac09f8e9301022ba41d1803881e315fc36c879b0e9625043f7893d1a6224dc5c98c031e8a028a031c4c514ba2adc40886e7081e221c44682c90a4a128c1d4886900c631ba052c5d50029028e1fd88bd0b3e331c1ec406d8d2201a621e822c80c7116c21c405b832a005436885d502c901262328467191900e625d802d86c611f200ec1ad03c5006e00a83410736139410c86ad026201b43998244802b005c011801b002a00740cd80bf032a056c064835305ce2cba00ec60b003a2a24531802d00b62acc5658ac509ea10140e780490e9a07c41d1893d095634c46e0903f0c662932016cacb158a101436383930d9a00b4526807515662b2c562867b1346073c3a68cad07520ec449e89351a62070401c88cc805b0fdc016403989621cb445e402d9b4a12dc571401d803a343c52b8d2b12b22fcc5cb8a290e9a0bc41428a40803b182c202801d00c600e452d919b0e9624d45c18dd5005a48ea01cc6cb0cf600e44ac895712b6314c5f9890b1a6233242f389ef0ada2d1438e90390902069c08e40398cf61b2c6c08d2b1ed20d341ab856b00720bcc50f406394ba018c695895917e62e5c4f78a2f050a291a031d15300c625645f989ef0e9a04545234063a2a629746ea802d8afa2b8a00ec943062225645f9874d062e0bcc51140158036182c00b84050046005405f89a3158a2a245658ab30e86298c33d874b01162bc449b893d126a0b1c601890b1a621eb466483a90e5a20d445e801d09621b34092401d90be233415981c6802b006c3058017004600548a9801d036a00340cd819502da056c0b280c906a634ac58a80a512b2256c4808241005a092416382c9053900768a9802700c600745554063a2a6018c91f8a5a80c7454c01384050cf604645e8860b24760dd407891c6804f48fc52e40158036182c00b84050046180c00a81b5033606540b6842102b605cc06484c506a634ac5978b1512b206f440b8889058e0b2460b8ddb1245005600d801700c601a40138023002a19e430582c30e9624dc49a894117262e0c2dd87ef1b0235cc04b83fb0656028c55591911ed1028e33d859f23363d1486b80a3056d01a603180270046005400d8775157e2ab409186870d0a2afc5568a5d132e1314305874b17a62bc449a85810afe0b1c1648b831a5601a411f40958752214a031c01b002e008c08b860b012a264c5408aab1522296c8cd874b098a24dc49e893512822f4c5c98d31170616ec40887ef0b023af42078063056e0bc4051c1fb1489018e41b8f450fbe018c1d88f4707e6028a04ac095003b464400e40958d96101408c860b05e20bcc0a48a37147a30cc4b98a3b06a602520a4cbd1025f34ac0fd8a1e82331b2c3a686131daa3c0c49b848508ba12c448588bd0ada22c422b41178036182c0118997157e2a0c5568a93223a29740918094822b0bb41798121145d02563a58bd315e224dc49a85810afe0b1c1648c0317061794695806987521b8c429405b80ea0bcc1428a3480932af45658393158a2acc33d80bf0e9a32b40e78279126e24f40d28c031a622c9c02e903f0c0e2bb40e388a1071500e63b78f031daa2e8c1d882808037139400d8d7b007209dc76982ce80730d04011805a804f111c549401b8046006c013800d033602fc0ca842102b605943b78049037a13941cd803880931dbc58a83230589))) (q (q (ReplayFast.packedGroup 6 0x174491180910951008e28181a3025a231a001c00300450096001802484f7000c1a342138006084a007c00f04f511560018bd2889f003c2f9403f801e00fa04fc003013d01fe001807e889b000c227415f8006057a137c00f04dd112e00188a4888f000c40844438006342a21fc00f2465054e0078152887b000c451403b801e00ea194c00f065110c60018c2c885b000c30e442b80062022214c0030f19107e0018a0e882b000c3dd441180061f02205c00f2089100e001924287a7003c1e94401801e17ea1ffc00318ad0ff60018d7287f3000c6c043f7800616ea1f6c00f07d90fce0018ad88687003c1a143e580061ff212bc00f04ad03ae00180ea87bb000c57843d9800631da1dfc0031a090e9e00786ce8737003c8be4127801e049a1ccc00f23a90e4e00187aa863b003c18e438b801e41721bac00324750dbe0078fb0869f003c33241fd801e07f21a5c0030e59090600182408683000c50d433d8006325a197c00f08a90c8e00189168637003c89f40d3801e034a112c00f04490c5e0079178862b003c8904313801e44f2187c00318110c1600791c485fb000c8a642e7801e4682171c00f22850b3e0018ca88597000c50342b9800624e2159c00312d10ab600187d2853b000c7d4429980063f1a14bc00312910a460018d08851f000c43c428980062faa143c00310d50a06001888884f3000c43642778006221a139c003171509b6007899e849b000c3ce424980061e7a0e4c00f039109160018660847f000c18a423b801e2b0a11bc0030f410636007818c845b003c5194229801e2a1a111c00f159108860078aba843f003c5684219801e29d2103c00f152d07c6001831a83cf000c18941d98006198a0e7c00f0695071e0078ab08387000c3bf41b9800619720dbc0030cb506b600187808327003c525418f801e29820c4c003054a43cc4ab8eff0731060634c85be82ff0f5c1034177896e05be1b7829a82b3000c3a68935170624f459380a5126e49446018bb7029225043f781591f520d5c50d81b7004d0566001878d014a045c044833910c22dec63b414980061a643c0825f0bcd051e1d1842a8287000c3a282c9141e14941be840f1172128c21c8394827f003c558871515864484194856d19b23da4144848b08ae05ec40f413b857e17642eb8ecd093501ce0878072825f08a41ff412582a2179c6c5825f0a29047600184ca8233000c207818117463b5a08bc003091903c6007800319c20632065c5510f3102e62a783b91c360052052c0030dce3b72051c7f90fa23f0c1468524813b000c2c08bd302ee35d200ac3b90a36130400a85c2812f1f6c2f28261011d021e001874f126a203c5c18a0f0785020e1dc850a810317640794003801e000a039c4b7043e102409b801080db295c5288c73149d003e07f800e80d7177417585db01e901a6290872f122232ec3ed83b10d39002e00581c10fad00be26484c7127a2c9c49b8c03030600bc44d85211696002a031c62f045e4332030c2dd07f5016e22f893b1dfd01363438f790bcd00e65e58982805b0a1c2808291047500a60bc80ca801f3e9400740238ea224d44088b8317d61e7c4a087ef126e300c371863515e2103420782c908861e9c1d4837f1d26179412e8182802f0ebc4be4015a4721022007c015001e005c28d801b87723b2a007c015002e006c01185cf005202fc0ca800d08420324695895b1a62003c0ac4029801e01d41788bd11701003e31f826b03aa3b0c0b08eef177e003a011c0150b9e006c00a82ed06820b440ec81548037005400b802d017e00a41f2801b017e03241a9802302da05cc2628195036a00340cd84211ed225644ab895b12ba242c69887ef0b9a059432e87eb048206f418782d51d860dfc1c081691c6221e42298188805300542e7802d017e00540cd819508421dbc006802912b634c43f589ff037900b600a8017005a006e353801a805b00b401c8a6300462a2454c874f126a203c49e8b271a621d0c56589a3002e1014562860b00b601c455e8b0515b22d7c6a29039058e0b2402684a3055a0ad47c8405b8b9a005201cc023005a2a2454c8743002a005c3a78935101e24f45938d311596268c20285cf0b9a2b140388abd160a2d7c81c80390099013e7a381b8809b1d3c4a087ef126a203c49e8d31126e2e4c21e872300d212c47a288bd00ce0a341fd4039856a27fc526401b8736025c00d8e30805b00542e78015005a09cc01c8a9114a61b2c82f4039802a00b41f28023007209cc262874f126e24f449a890b1a622c9c5c185bb069236042078857111a17348a9923b1a56466c8e38ad91a8a182481c8c97035a08c201cc94316d60c42016c015005a17348a9874d127a24d46988b8300521dbc1a084e51d8601aa016c74f126a2e0c55f876f002a00a61cd85cd122e15f404e401b89760f140164015802e005400d851b005100c61dc850680530ee4167850b06ca46e2013c38517c20e0200dc015002e008c01380bf15122acc3a1874b126e006c176807505e628d429a81fb009e02042b984bb0d56106c1d1805a8037006c01380bf00462acc5658a9915121d2c49a880f127a2c9c6988743002a00a4018865701c200e46f58a4d182e2d7c55e4039890612145884031802a009c559801b0052298c05f802315962a64544874b12821fbc49f8bfb127a) (ReplayFast.packedGroup 6 0xff449b8c03038e09b42ea8003847604ac00143118216002a182c6e3049109960c1826503e50b861b891d6855f173400542a1976e01a20a0c00b0b9a0502146c4c5010d099e07e8e17128631cc68d4141832205041338b9b00db03f46018bb7035a0cc40364267832203f43a78297126e300c5db844b10fa340c26781248423044c4df41f38c6a09220f8c56b1a8207cc60a80cd22e106462ea800a81270bdc3198b611afe3e4c60b81ef0baa029c3ca8b3103160a8420580930a39037606e81ce828303fc00585cd0016042c3a78937176e353c2ea80fd052e357c0a0811114c505063a789371726020c49a8bb702222e0c5288a5314ae0d2492c83f707c9042e1c785d90215048e0f782f70839002e07f800a823b1d345dc82fc804b13c41e0922e801700940c7800b043e173c18d905e81730abc130821080ff15e460a40258016009403f874d126e2edc2e7830480ff0094005807f16da296203fc0250016178403f80b904e629744cb81408173466c002812280ff173c0054061a472171a012c00b04ce01fc53183311512268c55e85cf158a01843a18a990e9e24dc49e8935052e2edc593880f00d222044728191004901865628331134610cc51a8b97052e24dc49e8941176e2c9c3f78069178e220405c8a77023a0954030411d86a21f9a03fc26700160a344c78a59238e29fc198811d151e1d3c6c68f6d126e24d44a081f110e22e0c3f7828300fd0476198898f0866173c5158ab5172e0a5c49a894103e22e0c3f788811ab6047431a428d866a099c005874d126e2e4c04185cf05190ac6160906902bd0a363a68935170624f4593893712162edc5c982670016178417082b1065a0a6436d87d11f8616041888d45051a0df4037843d1172125c21b81b6866b002c27a85cf05c3002c2f0874d127a24d45938b83065a0ac43e88fc308521122158d19b14b6264c0a042678e2a002c04d838f23c211c43a7893d126a2f145d68b2704ce2af453b8a3515320f7c3fa8a4d008e12cc20981df090e210a133c38f23c2002c04d8471099e1c543fa874f127e2fec4b789410fde24dc5db800b0bc2099c52c91c7148643bc08881f1015e0f32133c74f127e2fec4b78935170624f45d6826706a60502133ca37143e293c52983490806011c1ef820385320e92073c1d50881020e01c897e8017002c041826d0442063c10f81c7040e1d3449b893d126a300c5c1880f1baa34ac2be831b00be08a41cd8095059d017e1c7805f06ca0d8c5a190328107002c0418abd13462a645318ab306621d3472b8937127a24d46018bb7164e203c6c58267022232e40a482030e862a24223855316be06040c1891501ce0d2a101c08315661d3449b8bb714c6028472b800b099e24dc5db8c03157a05246c5893f17f624f4593854f1532268c28a91e10682053c0a58a35069a043408380e1028629dc1ef80470c1a0b8452641438bba042a041c0831552295c4c59191028309cc3a68e57126e24d44a081f1176e2e0c3f781111f8619ac23382b0810705044c78a59238e1d3472b8083126e07c45db8e2702221a5c28a414180161d3449b893d126a25046018bb7164e2e0c3f78c430292318421481410286294c88d8a5105960ff41e141418e9a24d45c1893d164e10a4630893718062edc0a48c4312821fbc0a0814382860a0c08b81f186a60d020a1c33106a6047411a4141899e1d3449a8b83127a2c9c2148c61126e300c5db8149188625043f7893f17f649440058a5308da0ff42068117112e0ce41ec854f029e0d740a591e1143e043418c8205040617a429c8140812b111c59388670592107c0958359014602540a1410b8a4e0e22034c553066a0d12005c00b038e11c4114821f031e1d3449b893518062e0c1738d2b063601a42f2802f074d01a6110874d126a2e0c695831b1f8609cc6ea893d164e10a41ac81c70e9a25043f7866b127e2fec49b8871180608a413684f508661bcc017845b045a065c0ba81790432153c085838b13e6011c3a28069034e07c2005c47100162aa45598a571316464453e82730e9a395c49b893512820d042a88460801711c40058a891346298c23b8e5701fa1a342a78acb0866005422d400b88e2002c4c78a59238e29fc041c3310e9a395c49b893512820d042a88bb717061fbc7138dd51a560474499837e80171d3449b8c0324a2310c005847301fa00bc22d854f1cad00be28d803101060fbc8dc400b8e9a24f45938935170610a4630893718062edc0a48c43127e2fec928847109ea294423686a3059610cc11b842b041e08bc0178a1f032e05e444f8277020e002c05a880288ef1d3449b8c031dd611ce3a6893718062edc0a48935088606b42f28335114e0ea40c184d100490c360e881cb20620c32238c513071e13b41dc83210a3111b62278a5912ee298c52b871502b111a621486f2844b03fc11244658afa0672231cfa106b5096e34a871f04b606b21adc503025a004200dc51300350a0e2c0835b0505004e1b0801283bf1f8c02381df1d4a183a230cbb717061fbc230811083db07b482a43cd88ce14520cecbb71216070c0db854f08d106461f18b111eae05e45af858481db272c00883cd033a03b40c844618cd63f0c158445d8a9e116e1dc82ab16020d946c7445984420864103831b09f101fe03f837e810b12dc04243478ba6)) (q (ReplayFast.packedGroup 6 0xc04b802987fe112c19581a3139600a204bc74b126e300c6218935170624f45938bb717e6000c2a7802301fa05d40a880910aa2036c0a480f9012e418c1fe811681b72aa4555833701b503e607e874b126e300c6218935170624f45938bb717e6000c1858cbb09a217940a483f30752083c0d4889f01f202dc07383f707fa335c08b83e881cf2a4454780db8852122202ac0db05f218a44b0832b0bba0152067c231048902ae06d852f10ee13bc08783d7077601dc3d781cd01e60c02036c06d043e04143a5893d164e000c004843300561162049caab14d62a341fe8337098a3dac1f2409190fa049453e4009847a068c1d9800906b60d8c46d407d87720aaa036c003041607e421981050e9624dc601806d005601f4108408b8a061be409d407d81fa05d43a58937176e112c0a8893d164e300c88880dd019632ec0a48c7309a20c1c53781a91f0101b611e81a3026a03b202ac0fd02e900a600181a3064a0d341b08455002215f40b7400381fe000a00fc175192232ea005c32b02e9000e00182ed0052002c10480750236007c020803500aa01b40889063098a1d2c1618937126a2edc5c1880f07ee107c211406d8016000c1788a3680ab000c005807c80830bc4523402582360bc408f401f8006002c10482ed01b60e0c31482750816073c0ae801f019e425c02a8024803f000c00f800b80060bb402088bb00da07541358ec30b9a05840b181cf04e2002c029821d0e96173c0ed893d21fe0ada005c003008201b4761826b02c2073c138800b01be0bb40ea808d065e18fc07385cf05ca38bc3ca81eb195e359c14d406d8016000c020802905da02540f790b1182e062c1b682950116014c10e806d037e175418e408b8006010401480952162305c0c5836d052a07bc0a082ed0baa105c15b81bf01160452005c7f50006010417688bb005202548588c1701260d343ca818b001602ac80b809108aa3e4c16985d50afa0b8c20581a0812b0bcc1f6404180560102036c5cd0e9624dc2ea806c808300f410581f90052113c0fe8285024e0b0c0208133043d01a61cb83c906d20a8a020c74b126a203c5c1893d164e24dc60184c50082071c04a822080832edc034804081ef03dc3ad82f5023d05d63a58bb9035904ce262874b127a2c9c49b8bb71726300c49a843d00822acc5658be700f2052422383068083300c6218b83176e0fdc1418423156e010455640298052000c09981390056082209cc62d024642c460b87950316109c0159018826700a400182ed11520824088cded053e1e546b380ef177607c207bc19305ea08b2014c003005201f610480750866418c018811b00060bb4104863d0006025c161874b126e24d45c1807c812f0bc4521407d976e2e4c001829905e20ff42018a37147629042078111087a060201ac2f1147500c606d8629070609d484c4029800607e40148221043e0bcc116820b020a0a14114839b0432081c21f874b051e027466b893d000f2c9c0034029800604e4018802902c622ec00182ed0e9624dc49e8935164e2e0c01a85cf03aa0adc70a9164806b000c1798b9301062edc50f8a251452288c71380f6805300c409c81f90e2a03ec082803d00521d2c49b8b93010624d45c18871176e300c52c8abd155229b453f8a8f238e0cc46958e2715a613141fb843d069237ec223803505160b240f340298e9624d4407893d164e2eb403e8a9914ee1d0c54483df1c9a31745af8727005101f63a58937126a2e0c49e8b27175a100c03e8a7d151a29ac1fb813280fb100c4388bb71806000c1769251085201f41a983311baa063c0998a79046a0b2c1d78175012e08fa099c3490265063e5db92591726020c5328a6701ef10f41a4811680fb294488d8a4f075e106a018c13900060bb414280310c723b0c0ea826b1aae03dc2e8922305c60cbc0b081eb12ea1ca403b82170f2a085420c8c628063000c14288bb0272000c142816309ea07e43a58937127a24d46018bb710e22c9c5c1803100fa0bcc1998403143e0e841d78ad31baa0d4c19882cb09c6025c3798175047d00c6017851b056e47cc018414185e628a209cc003041622ec0b1800305da04e410581f9071e02ec0a0807c82c70bcc51541418e9624d45c1893d175a1c5400182f30806287c5128283053204ca05dc20b0a4e0e242b881e9039602ec15e81e08273082c28983210ae20c3416881cf057a07840f481eb05b5046e1788192804b009408d401f841218a41c1840b05c6036c1768961003e04e204ac09507b903d652682f51469037662181248083389c08b400381fe000a005c2f7182e34b42eb805302c603d2001c00b0282000c111821f0baa08ec3a6893517060b9c7b44003855e002c0a0818f043e0b9c0e38311008208a43a6893517063754695893f17f624f45e28937180609b406e820707360ff40c8800281bb1b1c10c84f5086608b402980a7032618b417b82bf2162305c0f6824b031642aa053c047076e3a9421540418282087c1888141031e071c10c874d126a2e0c6ea857d00be0e3c8f0805302820e3c8f0822d031e1d3449a8b831a5608ec37182e70512375449e8bad0e2a09b40058471040e0ff420780a70326011c3f1884f09ee111c02083dc814f18b405382f718c60372188c141043e0b9c0c7800b062208a46a7839b1a9e081c3a789351706) (ReplayFast.packedGroup 6 0x74016804b00832ab45548ab3000a2aaa00ec01d0081012e17b801e8083000c01482f71f4212dc3a5801f126e086c555910d0339007600e8002805300a407f868d15521c5407e800321020efc2be838f0bba0c7a016c02d000500a607f802880770bcc0ac4035a06202ea016c2f70bba035c2ed81b305ca2d0c06a402981fa07e40058009156e2ab48408095132e0562004c0090005007611e817f03463e2403b873300e5002e0058029003a00b401a811b0e9a24f4698836f001600a407f85cd080100d616a802d8016071c00e8029044603ec07f821f0866081c01882290736034c49b893d126a0ab4601890b1a622f145938b83027e0fe41fe840d0fee2dbc016811b03260dbc15a834f03ca31cc025402d83f2175400e800b005210041108609197606940f1401d807a002c01480310452071c111826d01f603fc10f801d0236064c3a682b5127a24d45e28b8307f200b4103839b07ee0ff420683fb0fee167c74983af0bc63922016c2f9000602140dd401d801603fc10f8029006208a40e3822304da07e401682070736034c49e8935164e2e0c1fb83fd07f210341fd8b6f0b3e3a4c1d381fb04f21004110801d0c1100b607f82f9001600a400180851bda08841a683428017002c2e6800b005a00c407f8433005202ac01d80350082086c23780751532268c3a182e9056a24dc42f80ad18062edc6398290808300d401d802d00620104161874b098a05d449b893517262edc5c1880f07ee3d0c1c9807a808310cc546898305f6418c51e819f056a24dc49e8935128215442a98bb71a622e0c3f792590fd623341fc86d7089a1a8c14e8384806b00ec016803101fe25fc01a8a3b14fa2a243a68443126e24f45db8d31035a496424888a6807700b401880ff086600a407d8acb1506291c020899715261d2c2218d8d02ea24dc49a89410aa60cdc5db8b8307ee1fbc14682590d460ff415480f8805b002c00183030b9a00c407f8029024242c41a6835f0e9602ac49b893518062edc5c181c30a9e0d6c10882670491002e01e800a804b2a3c54c80051521008653f8a89000a2a02005c02d00160094219802901fe049c0fe82c30e9624dc49e8c03176e34c45d68b27007602a410d802108de0d9c041403b804a00a401681fd0866049c0ba874b126e2e4c7a18935101e2e0c49e8b27098a0b0c5658ab7155a0fdc20f83370ffd00b605e8055001700b4012800a805b03fc01d820b03f200942198029024e07f4161874b02ea24dc49e8c03172634c45d68b271e8600b4054821b00420d9c576833706f2013c39240a98e9624dc5db8393004a05d45c98f43126a203c5c184c507ee01ee20f83f907cd00b601480ff0866049c3a58937176e0e4c012817517263d0c4a087ef126a203c60184c500060c2c056807b043600b45f380a9011e0b3a03dc02502ea1d2c49b8b931e8624d44078b83098a107c1fc8337078500ee012843300522b2c4cb8ab715261d2c0ba8937127a24d4195833706722c9c5c1903b07fa045c55640258006009428f807b0cf210cc01480ff0b9e0e5c0e49101007614d41e284bb0ba611f42e083cf07a203342b4407b85aa009603d8433005203fc018812703fa4204161874b098a009449b893d126a2edc5938b8307ee0b2c1fe810f0d2a0fe41e1410f955a2adc34c87fe81f320bc481407b8052082c47e8313060610cc014800301fe049c3a589371726118c2a78397076633047c4807a8017002c81d40ef87ae043c27587ae81571754189408395da10c2014c0ff005100ee018874b126e2e4c04189410fde24d44078b83176e03ec2e7803b049245ec5bf82cb05e202bc05580ed951e024c262841e81571b9c14686b880771d2c49b8b93010624f45938bb7126a0d5c0498bf905e200ea049cb83151e29fc55a84c5055a0f943458337035900ee1ab83550e9624dc5c9808312821fbc49e8b27176e24d403682cb007601fe53386b915220c3c12a86f280db299453c823909f100a601e802880770fdc158828c805301b4014819302361d3449b8c03006200ec1148219074e071c1148433073627cc749807e810b0a7c042403b805200c40e3806d0236064c01d821e80ff09b4001854f004608ec664893b0ead00ee20282290e9a24d44078b83127a2f1449b8b93180603ec001830b005601fc110839b040e100c156841f07f6103409582770fe6012c0498207045209b401d8c8d016a0ea4094880b03520832049c74d126a2e0c1108403081e223c42b89410fde24f459389371216000c185854f0ab2008c0a8814b04760c6c1c38ea304fe117a014c06d0156000c21980550e9624dc6018b930052044c54487430422135c2a7802280531d2c49b8b93010624d44078b83176e300c00180290a9e008c07e81ad0122024c4078b8309a226ac12f8c7314ce29bc1fb841f07c9037601480dd012d00a63a58937176e00a400140dd8e9624f45938937176e300c001854f004603f488881ad18e6037203fc2f91a8237b4077801300fd033e1fb83fd07c902ae00180ab080a01b4219802b0e9624dc49e893518062e4c5db8b27101e310c04b8ab3149a2a243a18a99157a0b2c03c8e5b00ca08bc5af88b910b2033c0d180ed079205ba067c74b126e300c5598e5b127a2c9c4858003061603f456289bf197643941c681c1019d025e3a58937176e)))) (q (q (q (ReplayFast.packedGroup 6 0x24dc49e89351806242c6988b83005208ec02a800904460c741e98315065215b466c9039002d002600981c7001208a4005822d172e24dc6018029047633241368715004e064c49d804d0096060a026c71500ba016c009821f001208a4005822d172e24d45c180290476015449e8bad05e6071c31a83fb061e15fc13d804d040d012e0058715004e0144009819300b60024114822d172e25043f7893f17f624dc5c982f3038e38b40cc80c7008e041c10c80e10c56353c26082070736012c7a28e93054e08141a683a31976258c33c8cd505d5017600980270326016c005822d172e24fc5fd8935170624f45e282f3043e0d5c1fe8249046e081c053804d9a9e0862013c05b0026087c0048229001608b45cb8935170600a411d8055038e24dc6018cc912821fbc49f8bfb05e609b4001830b03f219341448237009a01741fd885d03060664013405d84da065c0bc912b00c5016e009821f001608b45cb8935170600a411d8055038e24dc601893d164e242c001830b0442054c18d87d108520a947e1853102f6215c02d8013001608b45cb8935170600a449e8b27043e0884214823b00aa0a947e1817b011221140a98531111a1f4418d89371216027a02ac3550609012e0cc8f43070d005e0d388b2801303fc00b80130012088c005822d05e61d3449a8b83127a34c410f804b04760c4c1e98f690c9a0dba025c5d5002f004c0e3800901fe0884111800b045a0bcc3a68935170624f45938d31126e242c60180030616087c20081c907f209cc6148c1f049a0d3429881db00ba15f442b8eff065201ac21f85270016000c1c7850323a213b2004c0170012000c01dc38f0095005e0098221001208ec0e3800b045a000c18580ff043e0c6c179874d061e2f3c49b893d126a300c4858b27170602940a984291f8605ec298808908be215c44688451dfe24ec04f401381fe004c3a58937176e00ec225801705fa0cac02a80030a9e002c03082df00e6145c0fa835f05d501ce155804108d612542eb845080c31ccc28b840880ab153c0058d4f077201f42618409008307240304017807603f4005805502ea1d2c49b8bb708960544601887d126a2e0c49e8bad12161c5402082090122154419b81ff030622fc42a88b100ea01ec10880830016005c03985e5071a115c370830e80f701d401d80fd0016004c02a874b126e300c43e8bb7089605d4048855102a2000c1858041066e060c104805100f62acc54c8ac5137e1d0c1f98cdd074606a44068963016e08ca03dc0fd02ea0cdc3a58937176e112c2a88151180621f44a087ef126a2e0c49e8bc51216004c03d80839556033c546407b880a05d419b8183116207fc44e800b00a2000c195860309a201ec2f283a30752258c10983f5025d01ee5c1800b145a2914548828d07ee0d541548249070a3a94080810304d2335a03ac03b01fa002c00980550e9624dc601887d176e112c0ba80910aa205440208337030621540ff88bf0a9e24fc5fd8935170624f45d6890b0e2a353c03e8211086a01cc5148a41155629ac4be84d517fa0c640b5837303e501ce0058003061626ac00b82451682069c6354017945a291400b8a6e80cb0e340db4055807603f400580410412110c2a780130006012e2ec8b610bae03cc04c4041802600ec07e818502e900ee2ea80128013000c004801c802b04dc3158cdf0bb20fc4079401381fe004c01480fd002a010401d811d08861d340a88937127a24d46018bb7121634c45c18c43029217946c581ff030622c4024915306460dd422b835706aa2d0408c8abe8093293455e8acb058a2b1201dc00b01ee03d200ac02901fa004c005804904121d442218175066e24dc49e8935127e05446018b27101e2fec621801500762a245268abd146a075c56287431532154487284d516be07fc2e4840e807700540098049012e101406e40158052004c07e8049001608243a88935170624dc01d8c030886153c0ba83b9002a02446398a6f073e0672024c02901fa004c00584cf04121d442218175126e24d46018b831886049401dc0fd15522acc555910d006b1194152402d802a055a014c0030047068c011861b0765007e12e82611a9900760bf81a31f120c9c65e8226802703fc00e81f90016007c07e80130e2a008404a80410e9a04742218cad06720cdc49b89350aa20c1c6018bb70352134413c4013803e03f400e81f90016004c3a58175126e24f449a8bf318062edc4858b271706310c225802902a2154419b8065117200b406d80350bca0ea465d82b70426069c183402d8e8600b45594035803e03f400e801302ea07e43a589371806310c0148337176e112c2a88935170624f45938bf301b6039c0ac83fd012500b665d808f07b9004e00f80fd003a002c00182f700263e84008874b02ea24dc1958bb70896153c25b82ab08120f8406f80f303960b6200fc01d0016007c0048127012a07f401681fd0e9624dc5db8b93087a13146018c43126a2e0c49e8b2703860ffc840804904c60ff415686a3051a043c36c8dcc805b000c2ee82f70a9e0c7c2be835b1a660d7c0f58c368053002c5118a8914fa00ec53f401f8006068c17b8013139605dc008401d81fe00a401682f7003a007c020401d805a0074014800305ee326401a874b003e24f46128ab2805b00a40ba832b05ee06ca00ec0ff0052) (ReplayFast.packedGroup 6 0x1c0b280bf0772008c010819b001a00641ab8355033a23fc4ab846905490086001800902ca0ee4011819b001a006400dcfc3002f06744ab40078006006c0038025037a0324009815b017e0594010816d071e050c00b40298fde0e7200dc003001205940648013000e06f401284f502d20bbc05f841506a60cc4017845b0a9e095c00d8fe4804f37a400440258006001c0de815b086600c40b680218012002c0018173098a059405f80cb082a032400986550042095c7f28bc70dca16044a6894f128e0df4120844711720b24292805708720ea41ca4021800600240058165017e032c0b9841524c2154c0ff8021003f16042bf840e803710b437281970de5001e001800902b6006c003816d0192004c00f8173004215f4013803300a605c47fb82f7025a0aac204836524720b7c398802505760042013c00309821914013854f0766095c35282bd184d009e17b812d055610241b282df097a009617b81870526101a010c0090006002c0b98165017e37547f38fe512b21a6434b8553102e09040c18e7b05920b1c01b401f80060bdc00381650192004c05f84f5005e014c00f80210a9e0ecc12b81d1057a1b94373821d0bb61bcc0f5897502ce0db2010c02f08b5007e00180090192004c01780bf08ba3f92003c003003605b405f80c902ca10cc0b980030012131407d81f902b604140be83df01960a3c00f8581000e0b1c2708021054223fa003c287000e03aa010c0030016056c41e80e909c1007e7fe8dd48037000c0648013041602fc0b2838f002e0bdc05d40178006005c0b984cf02b605f400d857d00bd006e004800b06a60cc46ea8fe71fca25644ab84670d32145440b8871028a31743a2823e802f0e3c289802c8027000c00480bf001a00647f8400f8006002405f819b00321fc2005c00303690026001818c800b0f1c24e8012800703fc00f80050442002c116821f0012000c1858b97126e24f449a890b1a622c9c5c18403002e088c200800f0686173c11d83990c1240e4247853110ae223477f81d907220cf200bc005043e002400b8229001608b45cb8935170608842e7823b1f860d5c201893d164e10a40448845054a1fe4298888d07aa1f4418d893712162e4c13680030096027c103839b08b207e475186370982028c07180c51c09005e00485cd0052005c0058005045a0bcc004809b00362df418b401780060024002821f001608b42e78347172e24f459381d308b1001600485cd0042005c004800b1176002c104826b00063b0c19f8f9f01be058c01285cf056e00141798a2e804b3b0c19f86bf0b9e0112010c0170012002c3fa8208803f173400440178012173400f874d127a34c449b8bb71726005c01080390052009421e84c5004e07dc8808acb00e2101478180ad04b6013a013c74d126e2e4c01c893517062edc1ba83f71b1a009c02a86a305662afa013c00b170628ac5478ab709b20fdc6c683fd07f20acc6fd4021802e007c00480290042009c04d81f6804f007c01480210e9a24d45c1800900160c8c2be838f0136102415584c3008100960128a92802f007c3a6893d1a6224dc5db80090b9e005c0139101009223440d640278012173c3a6893517060dd41919153004e0134002899700a901361aa874d126e2edc16580090b9e24f46988abf13260e4c12d85231a45005e00f80090b9e005c010c0211505009e49e8d31126e2edc55a8ab705c236a200fc029004e002c026874d126e2e4c01c84cf12821fbc49f8bfb126a203c49e8b27176e002400f8abd146a2b1454c874309b22d4402e805b00a1017687282dd11a2293202dc003001628d4004819701ca019c2e4838119ae3934061832b07aa29dc13587bd05ae18dc260815501c60ef4079401f8e9a24dc5c98039099e24d44078b83176e007c07680558e9a24d45c18055126e2edc165893d164e3f0c214835700a1007e3a68937176e0b2c0058b930072133c4a087ef126a203c5c1893d178a00242f08a2d156a2a442018299098a363420f808707f60cdc0af889302ea19ac1a6805b148a007c05c810302022f7466b83e30769016e00581d505ee0234172405187f6103c4408443052e154421d404d804e00242e784cf0006012e2e985d1244603cc06080d10d7e01141668474808b0c2410b83cb0211009e3a68935170624f459380090016000c0148027008a29fc544897f14f241fc540806d0fa21fe414c83fd1a8a18dc18483d50982014451d842f02520ef405840458096000c0048045004e00a438a874d127a2c9c5d68bc500162af451a8a4d158a2a645a881d314ee0f7c25981de8097000c0048045004e00a438a874d126a2e0c49e8b270016074c025804d14862ad45478a6d00aa0ff4023805b0dc215fc187405b80161d3449f8bfb12de24f45e28937176e022416083fb108a20540f2805b068202cc440837b052d016e1b88377068a04340a780b2809b000c3a68935170624f4593893712160c2c2018bf9009a0a943e887f91f861b6c2be842903ba0d5c298819d00fe215c446868b07c608c419e404d926a2e0c49e8bad14de2a4402383df013a080a025ca2b145a289440d8a20808b075431c80450d6215ec35f402780521d3449e8b270012005c53f8a8920fe0c3c1278606802f00241a38002802703bc278400981fe002c009822d038e000c185821f172e)) (q (ReplayFast.packedGroup 5 0xc00c800d000e006c00781bd02d203fc05f801302da05cc262841102b60d54008894d128e314c3ac82ad0bd6323420781c5005d0046001800900160d3400980ff017e0014003801b02e605a40b684c50822003c0de82ef00320074064800d0336056c92c81ad089601bc351832b0a9e11fc1928503002a07d4008401d80060024005800d033605b4262815b01420d4c7f8894d129e251c4a886e10eb208ac5c187ef1e8a01e4132400f81fe0014316812303de003c17b805303620ecc045401b800600240058013000a353c019817d000e05a407f80bf02b605b438a8019001a006c0de82ef008e31cc06588fb16322fec456894f1c5a25f492c814c803722a40024013800a173400940198baa0012009c0ff0026001400bc5d50075004e00180bf0192003c0de800702d20014085817d002605cc2ea80030012002c0ad83530662066c00680a11fe23f9c013894f12a21b842c083ad045600a2009c00302b6001406485d50a2600340a38026801f00144548138800f00ac002c0ff0006002405f81650e2a006c0b98013000a05b426280230336003400c800702fa0f7c14784f918b6412447f89050b020d545c98bb7115a0e941d582cb035a0cdc02c400780060024003801b00260014011819b001a02fc00c8309007a003c00e834d06be092428b8016803b3e24192813101be109403b400f898218dc1cb83c50ba2174c07189d704a1001600180090026006c0b98007017e059400e800f03360034002817d09f223fc593895b006900760018007017e173c00c401b800e004c2e7804b000e0d1c009c0030192004c007c5cf000f000c004802102e6001c185816502b602fc00e816d0046066c0068019003606f493084150196007c00785810afe00b4207401f8012002c2a9802f045e216400f81888037000c0b280bf0042007400380230336003400c817302da1314012816908220a3c016801b081d00b6001800902da1314147800d03362234016802f089625344a78759121e0194646402f8012002c2a8855303fd00b60048003001a066c0ad9259066e253c4a3803f121e2e0c12981b7054a115c078401b801209f41aa8517003500960018165000e0074011800d004205cc0ad816d017e00647f1810502f9007600480030016001c0108173061605940ad80bf099e00c40b48025037a0074930841505de066c0068019005e15f4152802d12b2010c6298125001d00be0048003071e0064006819b033a102447f923905fe401c0be402d854a06244ac885912022d440444025800600840b9800702ca056c05f8023071e066c00c800300120bdc05d8cf102f90086004800309ea) (ReplayFast.packedGroup 4 0x347f880c9002606f400ac7eb123e24745db8b830012002c002800302ca1b441248393000e0fac35182010b9e066a009c2f703aa09ac16a85d31f36037c2e78fa100d21c3a008c09b000d0036000800300120034003400f8002000c004800d8b9e1112003c00100060892002c00100060652000c0050b9a000c004801b02e6004c003816901fe02fc0ad816d0e2a003c0de8019001a00040be803301b2011c639855111f62c64456894f1f16496401788be8003000c004800b0032066c00381690036003c0de82ef01fe02fc009816d02e61314208815b002a0ec40008011129a251c4a8875917061fbc7a28249015e0cea008c0030012004c07f80bf000a001c00d817302d205b42628411001e06f41778019003a0324260862b002a0e8c07183f504860fc400681ad0656020419240018006001c00d800f0982001431580150746038c1ea815b002605b41d48019001a066c0b984c501fe05a405f8355002225344a78947102e0a0448782ad09f613fc3cd8001035e06e200ac0030012002c00980ff017e001c00d817302d205b42628411001e06f41778019003a00340cd815b002a007c010894d12a21d643f78f4500f202bc0c140218012002c92c82cb00de060a00fc00302da18d4124895918a61d6414085eb09b602d40e0880c802b))) (q (q (ReplayFast.packedGroup 3 0x32405f84211fe1004e00780030335004600780090002000c222400f8baa001a006c0070006090c858400781fe001400080030012002c0b28007017e1b44006816d07d6003c1858011088a066c1008013037a0bdc0ea8ec31f360cac22981ad04de12244a3890117061f4412481ab06ae04f2009c0090002000c0028011088a00340b68165017e1b4400a400f800a002400180bf02ca1b4400380c9001e3fc2006c001001200140018165017e1b44006817d002211140cd8013037a0ad43f583db0b6e24840b9857d1202144c8f9850680271fd400340118b9e001a006c0ff0012000c002800702ca02fc368801102da) (ReplayFast.packedGroup 2 0x40038003002a006405f8421002e05b40ad8c17216200341a683c911e23da4597854f12b210d41518c5305be31fc0fd817c803300040078011000e004c0018009002a005c0b680bf084200640de90b1001a0d341b5819d1d1d006600380050026000c0ad80bf0ce6353c1234015801e004400480030002)) (q (ReplayFast.packedGroup 1 0x400980050012002c0ad8015017e108400b816d003205cc00681bd056a2c5406582b90b6e0d540bd8337067215fc411400d801e004400480050026) (ReplayFast.packedGroup 0 0xff000e173400780070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h90 h91 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z4001,Z956,Z956⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z294 7),Z3616,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1116 7),Z4118,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1962 7),Z2757⟩,⟨⟨Z532,Z3787,Z532,Z532⟩,(R u91 Z1411 91),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 Z1610 32) u64 64),Z2401,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4020,Z1000,Z1000⟩,Z1834,Z2674⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3649,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),(R Z4136 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2000 71),Z2781⟩,⟨⟨Z578,Z3828,Z578,Z578⟩,Z1468,Z2257,(R Z2882 u52 52)⟩,⟨⟨(R Z786 u96 96),Z3936,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u113 (R u65 Z1685 65) 113),Z2424,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1883,Z2690⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3691,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1213 u96 96),Z4159,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u112 Z2054 112),Z2802⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1514 90),Z2311,(R u57 Z2924 57)⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1727,(R u112 Z2482 112),Z3295⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3550,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1921 6),(R Z2725 u49 49)⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,(R u91 (R Z1369 u89 89) 91),Z2154,Z2820⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1572 91),(R u112 Z2359 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z911,Z3977,Z911,Z911⟩,Z1758,Z2541,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u52 52),Z4005,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1806,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3621,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1971 7),Z2761⟩,⟨⟨(R Z551 u44 44),Z3801,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,(R Z2218 u105 105),Z2853⟩,⟨⟨(R u71 Z727 71),(R Z3922 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1640,(R u112 Z2410 112),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,Z1842,Z2678⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3654,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u32 Z1168 32),Z4147,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z2005,Z2786⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2261 112),Z2890⟩,⟨⟨(R u1 Z800 1),Z3941,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1701,(R u112 Z2462 112),Z3245⟩⟩,⟨⟨⟨Z162,Z3508,Z162,Z162⟩,⟨(R Z1053 u69 69),Z4045,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1890,Z2694⟩,⟨⟨(R Z442 u26 26),Z3708,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u57 Z1235 57),Z4163,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2074 57),Z2807⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1526 90),(R Z2326 u125 125),Z3052⟩,⟨⟨(R Z870 u26 26),Z3965,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1736,(R u112 Z2486 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3559,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),(R Z4104 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1926,(R u113 Z2732 113)⟩,⟨⟨(R Z500 u27 27),Z3753,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2164 u105 105) u122 122),Z2829⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1578 91),Z2363,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z926 91),Z3981,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1769,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z977 u52 52),Z4009,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3629,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1977 7),Z2766⟩,⟨⟨Z557,Z3810,Z557,Z557⟩,Z1439,(R (R Z2222 u105 105) u123 123),Z2857⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,(R u1 Z1653 1),(R u112 Z2414 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3475,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1850,Z2682⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,(R Z2033 u48 48),Z2791⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,(R u32 Z1485 32),Z2265,Z2902⟩,⟨⟨(R Z814 u49 49),Z3945,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1710,(R u112 Z2468 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3514,Z188,Z188⟩,⟨(R u6 Z1060 6),Z4079,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1901 u69 69),Z2698⟩,⟨⟨(R u90 Z453 90),Z3715,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4167,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z2122,Z2811⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1537 32),Z2346,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u90 Z882 90),Z3969,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1744,(R u121 (R u113 Z2522 113) 121),Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4109,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1941 70),(R u113 Z2739 113)⟩,⟨⟨(R u91 Z512 91),Z3763,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 Z1393 32),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1589 32),(R u112 Z2368 112),(R u57 Z3118 57)⟩,⟨⟨(R u91 Z935 91),Z3991,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1775,(R u113 Z2570 113),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z4013,Z993,Z993⟩,Z1829,Z2627⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1993 71),Z2771⟩,⟨⟨Z569,Z3824,Z569,Z569⟩,Z1453,Z2253,Z2863⟩,⟨⟨(R u32 Z751 32),Z3932,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u65 Z1673 65),Z2419,Z3225⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,(R (R Z1876 u5 5) u45 45),Z2686⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1190,Z4155,Z1190,Z1190⟩,(R u112 Z2045 112),Z2796⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,(R u32 Z1497 32),Z2269,Z2908⟩,⟨⟨(R u65 Z830 65),Z3955,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1720,(R u112 Z2473 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1914 6),Z2704⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,(R (R Z2353 u45 45) u48 48),Z3097⟩,⟨⟨Z894,Z3973,Z894,Z894⟩,Z1749,(R u121 (R u113 Z2529 113) 121),Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3610,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨Z522,Z3780,Z522,Z522⟩,(R u91 (R u90 Z1404 90) 91),Z2183,Z2839⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1598 32),Z2374,Z3167⟩,⟨⟨Z951,Z3995,Z951,Z951⟩,Z1783,Z2579,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z957,Z4002,Z957,Z957⟩,Z1798,Z2594⟩,⟨⟨(R u7 Z295 7),Z3617,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4119,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1965 7),Z2758⟩,⟨⟨Z538,Z3789,Z538,Z538⟩,(R u90 Z1415 90),Z2203,Z2847⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2404 u45 45) u48 48),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,Z1837,Z2675⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3651,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),(R Z4137 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2002 71),Z2782⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,(R (R Z1476 u89 89) u125 125),Z2258,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,Z1693,Z2425,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,Z1884,Z2691⟩,⟨⟨Z421,Z3692,Z421,Z421⟩,⟨(R Z1214 u96 96),Z4160,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2060,Z2804⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,Z2317,(R u57 Z2925 57)⟩,⟨⟨Z852,Z3960,Z852,Z852⟩,Z1730,(R u112 Z2483 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3553,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1923 6),(R Z2726 u49 49)⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2156,Z2821⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1573 91),Z2360,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z919 u27 27),Z3978,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1760,Z2560,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z974 u52 52),Z4006,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u71 Z301 71),Z3623,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),(R Z4123 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1973 7),Z2762⟩,⟨⟨(R Z552 u44 44),Z3803,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1428,(R (R Z2219 u105 105) u123 123),Z2854⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1644 1),(R u112 Z2411 112),Z3200⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3469,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1013,Z4026,Z1013,Z1013⟩,Z1846,Z2679⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,Z2011,Z2787⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,Z1481,(R u112 Z2262 112),Z2891⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1704,(R u112 Z2464 112),Z3246⟩⟩,⟨⟨⟨Z163,Z3509,Z163,Z163⟩,⟨(R Z1055 u69 69),Z4046,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1892,Z2695⟩,⟨⟨(R Z446 u26 26),Z3710,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R (R Z1237 u26 26) u27 27),Z4164,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,(R u57 Z2078 57),Z2808⟩,⟨⟨(R u6 Z648 6),Z3875,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1531 u96 96),(R (R Z2327 u105 105) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z873 90),Z3966,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1741,(R u112 Z2487 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3560,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),(R u113 Z2733 113)⟩,⟨⟨(R u91 Z503 91),Z3754,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2165 u105 105),Z2830⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1579 91),Z2365,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z929 91),Z3982,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1772,(R (R Z2566 u49 49) u58 58),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4010,Z981,Z981⟩,(R (R Z1824 u44 44) u52 52),(R u113 Z2621 113)⟩,⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1978 7),Z2767⟩,⟨⟨Z564,Z3817,Z564,Z564⟩,Z1450,(R u112 Z2250 112),Z2858⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,(R u1 Z1655 1),(R u112 Z2415 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3483,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1851,Z2683⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1178 32),Z4152,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z2035 u48 48),Z2792⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1490,(R u112 Z2266 112),Z2903⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1715,(R u112 Z2469 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4080,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1905,Z2699⟩,⟨⟨Z454,Z3716,Z454,Z454⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2124,Z2812⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1538 32),Z2348,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z884,Z3970,Z884,Z884⟩,Z1745,(R u121 (R u113 Z2523 113) 121),Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z4110,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨Z513,Z3775,Z513,Z513⟩,(R u32 Z1394 32),(R Z2169 u122 122),Z2836⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1590 32),(R u112 Z2369 112),(R u57 Z3123 57)⟩,⟨⟨(R u91 Z939 91),Z3992,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1777,(R u113 Z2571 113),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1831,(R u113 Z2636 113)⟩,⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),(R Z4133 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1994 71),Z2776⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,Z1454,(R u112 Z2254 112),Z2869⟩,⟨⟨(R Z761 u48 48),Z3933,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u113 (R u65 Z1676 65) 113),Z2420,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R (R Z1878 u5 5) u45 45),Z2687⟩,⟨⟨(R u65 Z396 65),Z3675,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,(R u112 Z2048 112),Z2797⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1506 u26 26),Z2273,Z2909⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3956,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1721,(R u112 Z2475 112),Z3291⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3531,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1915 6),(R Z2721 u49 49)⟩,⟨⟨(R u90 Z463 90),Z3722,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u91 Z1353 91),(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,(R u112 Z2356 112),Z3098⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,Z1751,(R u121 (R u113 Z2531 113) 121),Z3322⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1105,(R Z4114 u45 45),Z1105,Z1105⟩,(R u70 Z1951 70),Z2754⟩,⟨⟨Z527,Z3782,Z527,Z527⟩,(R u91 (R u90 Z1405 90) 91),(R (R Z2191 u44 44) u59 59),Z2840⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1601 32),Z2380,Z3168⟩,⟨⟨Z952,Z3996,Z952,Z952⟩,Z1786,Z2580,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z963,Z4003,Z963,Z963⟩,Z1799,Z2613⟩,⟨⟨(R u7 Z296 7),Z3619,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1967 7),Z2759⟩,⟨⟨Z548,Z3791,Z548,Z548⟩,(R u90 Z1416 90),Z2214,Z2849⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2406 u45 45) u48 48),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4022,Z1002,Z1002⟩,Z1839,Z2676⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3652,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,(R Z4138 u45 45),Z1158,Z1158⟩,(R u71 Z2003 71),Z2783⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1695,Z2427,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,Z1886,Z2692⟩,⟨⟨Z425,Z3696,Z425,Z425⟩,⟨(R Z1215 u96 96),Z4161,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u57 Z2067 57),Z2805⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1517,(R (R Z2323 u105 105) u125 125),(R u57 Z2928 57)⟩,⟨⟨Z858,(R Z3961 u45 45),Z858,Z858⟩,Z1731,(R u112 Z2484 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3555,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1079,Z4102,Z1079,Z1079⟩,(R u6 Z1924 6),(R u113 Z2727 113)⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2158,Z2823⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1575,Z2361,(R Z3103 u123 123)⟩,⟨⟨(R Z924 u27 27),Z3979,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1763,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z975 u52 52),Z4007,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1821 u44 44),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z302 71),Z3625,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1974 7),Z2764⟩,⟨⟨(R Z553 u44 44),Z3805,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1429,(R (R Z2220 u105 105) u123 123),Z2855⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1647 1),(R u112 Z2412 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3470,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1847,Z2680⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u32 Z1172 32),Z4149,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2017,Z2788⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R u32 Z1483 32),Z2263,Z2896⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1705,(R u112 Z2466 112),Z3247⟩⟩,⟨⟨⟨Z164,Z3510,Z164,Z164⟩,⟨(R Z1056 u69 69),Z4047,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1895,Z2696⟩,⟨⟨(R u90 Z450 90),Z3712,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u90 Z1307 90),Z4165,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u57 Z2080 57),Z2809⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z876 90),Z3967,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1742,(R u121 (R u113 Z2516 113) 121),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3561,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u91 Z506 91),Z3756,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1375,(R (R Z2166 u105 105) u122 122),Z2833⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1584 u96 96),(R u112 Z2366 112),(R u57 Z3112 57)⟩,⟨⟨Z931,Z3987,Z931,Z931⟩,Z1773,(R (R Z2567 u52 52) u58 58),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4011,Z986,Z986⟩,(R (R Z1825 u44 44) u52 52),(R u113 Z2623 113)⟩,⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨Z565,Z3820,Z565,Z565⟩,Z1451,Z2251,Z2859⟩,⟨⟨(R u32 Z742 32),Z3930,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1661 u49 49),(R u112 Z2416 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1852,Z2684⟩,⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 Z1181 32),Z4153,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u112 Z2042 112),Z2793⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1491,(R u112 Z2267 112),Z2906⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1716,(R u112 Z2470 112),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3517,Z190,Z190⟩,⟨(R u6 Z1065 6),(R Z4081 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1909 6),Z2700⟩,⟨⟨(R u90 Z457 90),Z3718,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2135,Z2813⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1543 32),(R (R Z2351 u45 45) u48 48),Z3095⟩,⟨⟨(R u90 Z886 90),Z3971,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1746,(R u121 (R u113 Z2525 113) 121),Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z4111,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1947 70),(R u113 Z2745 113)⟩,⟨⟨(R u91 Z516 91),Z3776,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1395,Z2170,Z2837⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1592 32),(R u112 Z2371 112),Z3158⟩,⟨⟨(R u91 Z942 91),Z3993,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1778,(R u113 Z2573 113),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4015,Z998,Z998⟩,Z1832,Z2639⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),(R Z4134 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1997 71),Z2777⟩,⟨⟨Z576,Z3826,Z576,Z576⟩,Z1457,(R u112 Z2255 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z772 112),Z3934,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u65 Z1679 65),Z2421,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3496,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1880,Z2688⟩,⟨⟨(R u65 Z399 65),Z3689,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1202,Z4157,Z1202,Z1202⟩,Z2049,Z2800⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1512 90),Z2304,Z2910⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3957,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1722,(R u112 Z2477 112),Z3292⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3545,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1918 6),(R Z2722 u49 49)⟩,⟨⟨(R u90 Z466 90),Z3742,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u91 Z1354 91),(R Z2142 u58 58),Z2818⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1560 u27 27),(R u112 Z2357 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z902,Z3975,Z902,Z902⟩,Z1752,(R u121 (R u113 Z2532 113) 121),Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,Z1952,Z2755⟩,⟨⟨Z528,Z3784,Z528,Z528⟩,(R u91 Z1409 91),(R (R Z2193 u44 44) u59 59),Z2841⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1608 32),Z2382,Z3178⟩,⟨⟨Z953,(R Z3997 u45 45),Z953,Z953⟩,Z1789,Z2583,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4004,Z972,Z972⟩,Z1800,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z297 7),Z3620,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1968 7),Z2760⟩,⟨⟨(R Z550 u44 44),Z3792,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1417 90),(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨(R u71 Z726 71),(R Z3921 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2409 112),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,(R Z4023 u45 45),Z1003,Z1003⟩,Z1841,Z2677⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3653,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,(R Z4139 u45 45),Z1163,Z1163⟩,(R u71 Z2004 71),Z2784⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3831,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2260 112),Z2886⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1696,Z2434,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z161,Z3506,Z161,Z161⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1889,Z2693⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,⟨(R u57 Z1234 57),Z4162,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u57 Z2072 57),Z2806⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1525 90),(R (R Z2325 u105 105) u125 125),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z866 u26 26),(R Z3962 u45 45),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1733,(R u112 Z2485 112),Z3301⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3557,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1925 6),Z2730⟩,⟨⟨(R Z495 u27 27),Z3752,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2161,Z2824⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1576,Z2362,(R Z3104 u122 122)⟩,⟨⟨Z925,Z3980,Z925,Z925⟩,Z1768,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z976 u52 52),Z4008,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1822 u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z303 71),Z3627,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1976 7),Z2765⟩,⟨⟨Z554,Z3806,Z554,Z554⟩,Z1433,(R Z2221 u123 123),Z2856⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1649 1),(R u112 Z2413 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3472,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,Z1848,Z2681⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3660,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u32 Z1174 32),Z4150,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2023,Z2790⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,(R u32 Z1484 32),Z2264,Z2897⟩,⟨⟨(R u1 Z809 1),Z3944,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1707,(R u112 Z2467 112),Z3257⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,(R Z1900 u69 69),Z2697⟩,⟨⟨Z451,Z3713,Z451,Z451⟩,⟨(R u90 Z1312 90),Z4166,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z2117,Z2810⟩,⟨⟨(R u6 Z651 6),Z3877,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1536 32),Z2329,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z880 90),Z3968,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1743,(R u121 (R u113 Z2519 113) 121),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3589,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1940 70),(R u113 Z2738 113)⟩,⟨⟨(R u91 Z510 91),Z3757,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 Z1392 32),(R (R Z2167 u105 105) u122 122),Z2834⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1588 32),(R u112 Z2367 112),(R u57 Z3116 57)⟩,⟨⟨(R u91 Z933 91),Z3988,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1774,(R u113 Z2568 113),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z4012,Z990,Z990⟩,Z1828,(R u113 Z2624 113)⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1991 71),Z2770⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,Z1452,Z2252,Z2862⟩,⟨⟨(R u32 Z745 32),Z3931,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u65 Z1670 65),(R u112 Z2418 112),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R (R Z1874 u5 5) u45 45),Z2685⟩,⟨⟨(R u1 Z382 1),Z3668,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1186,Z4154,Z1186,Z1186⟩,Z2043,Z2794⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,(R u32 Z1496 32),(R u112 Z2268 112),Z2907⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3952,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1718,(R u112 Z2471 112),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1912 6),Z2703⟩,⟨⟨(R u90 Z459 90),Z3719,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2138 u44 44) u58 58),Z2814⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1544 32),(R (R Z2352 u45 45) u48 48),Z3096⟩,⟨⟨(R u90 Z889 90),Z3972,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1748,(R u121 (R u113 Z2528 113) 121),Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3603,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1102 70),Z4112,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u91 Z519 91),Z3778,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 (R u90 Z1403 90) 91),Z2181,Z2838⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1595 32),Z2372,Z3166⟩,⟨⟨Z947,Z3994,Z947,Z947⟩,Z1780,(R u113 Z2577 113),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3436,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1833,(R Z2645 u123 123)⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨(R u71 Z1153 71),(R Z4135 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨Z577,Z3827,Z577,Z577⟩,Z1462,(R u112 Z2256 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u112 Z778 112),Z3935,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u113 (R u65 Z1682 65) 113),Z2422,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,(R Z4039 u45 45),Z1039,Z1039⟩,Z1881,Z2689⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1210 u96 96),Z4158,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u112 Z2051 112),Z2801⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u90 Z1513 90),Z2306,Z2911⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,Z1724,(R u112 Z2478 112),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3546,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1920 6),Z2724⟩,⟨⟨Z469,Z3743,Z469,Z469⟩,(R u91 Z1356 91),(R (R Z2143 u44 44) u58 58),Z2819⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1571 91),(R u112 Z2358 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z905,Z3976,Z905,Z905⟩,Z1754,(R u113 Z2537 113),Z3324⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3615,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1113 7),Z4117,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1958,Z2756⟩,⟨⟨Z529,Z3786,Z529,Z529⟩,(R u91 Z1410 91),(R (R Z2194 u44 44) u59 59),Z2843⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R u32 Z1609 32) u64 64),Z2399,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z954,(R Z3998 u45 45),Z954,Z954⟩,Z1794,Z2586,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
