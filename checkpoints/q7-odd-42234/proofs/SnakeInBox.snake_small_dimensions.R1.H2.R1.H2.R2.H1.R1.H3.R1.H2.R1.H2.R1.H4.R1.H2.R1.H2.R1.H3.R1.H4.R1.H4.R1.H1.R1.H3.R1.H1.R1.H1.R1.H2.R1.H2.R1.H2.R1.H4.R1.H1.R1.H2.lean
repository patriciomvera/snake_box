import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2451234 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 1441184869865881632) (lf 123710025212113)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 12470404363979179180050) (lf 15906726117)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 51133398294557) (lf 679987))) (node (node (node (lf 1089541) (lf 3490067) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 6778806307)) (node (node (lf 3422724115) (lf 3522881) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 7315497029) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 14765695124) (lf 9298226494919463764140)) (node (node (lf 123705863954585) (lf 12080701492) (lf 123705863954585) (lf 123705863954585)) (lf 8389107771) (lf 121510733455565) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3522847) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 1876069)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 5302214727) (lf 61030211084331)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 189124053827608) (lf 16040911023)) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 1826911) (lf 210015244501054))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 14027382921) (lf 1062977070778040516)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 122610379350219) (lf 16040927409)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 140202833862863) (lf 141304224751841)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 5570601027) (lf 141302345490593)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 84626873552489231146975240) (lf 3457387) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 5704933397) (lf 139104127639781)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 68725987057749) (lf 2039929))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 138549740404776) (lf 26940786647049) (lf 26940786647049)) (lf 11953868503918561476612) (lf 7181459523)) (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 14832738507) (lf 16712016101)) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 12819308711) (lf 14966907031) (lf 61030076833839)) (node (node (lf 1008894837821472912) (lf 14228185172) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570860077) (lf 139103053766813) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3457315) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503777987) (lf 57731139018789)) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 7449731143) (lf 61030076801067)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 51133398278219) (lf 131407411994831)) (node (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 69825498701903) (lf 141304358887615))) (node (node (node (lf 253969) (lf 3522861) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 128657491050586) (lf 129204361715875) (lf 129204361715875)) (lf 114362498449544) (lf 1062977070777794724)) (node (node (lf 7822230220957885309060) (lf 3408225) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11289668610479358230546) (lf 15101206735) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 122060556427466) (lf 17248919761)) (node (node (lf 125905424130211) (lf 15302008932) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 14967070879) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 6644392003) (lf 1153045214564941984)) (node (node (lf 663569) (lf 3506491) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 1053962173398212802) (lf 66527500754985)) (node (node (lf 720660063086346376) (lf 3342701) (lf 720660063086346376) (lf 720660063086346376)) (lf 99517816152213) (lf 6241820741) (lf 139104127639725)) (node (node (lf 2214846493) (lf 1187847) (lf 2214846493) (lf 2214846493)) (lf 855787295844221082) (lf 68725718556749) (lf 17181909224))) (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 119858847760436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 12013707411) (lf 3211591) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 14832738501) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3539321) (lf 120407194820755) (lf 120407194820755)) (lf 12819161239) (lf 1622166) (lf 69826438291503)) (node (node (lf 6644080675) (lf 15033491552) (lf 6644080675) (lf 6644080675)) (lf 8389107765) (lf 139103322218701) (lf 140754468831420))) (node (node (node (lf 630813) (lf 3227943) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (lf 13893165251) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3178841) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 52232909905947) (lf 140203773452495)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 12913153249393756454942) (lf 140754602934462))) (node (node (node (lf 647215) (lf 3260721) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 125359358771296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 1712333) (lf 59930565189677)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 122060489179290) (lf 1153052362330144976)) (node (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 17114587295) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 102265856147496) (lf 15503515811) (lf 15503515811)) (lf 15235326147) (lf 1859683)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (lf 6241755211) (lf 15638257893)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 12544200348022960848916) (lf 16980484301)) (node (node (lf 6509830173) (lf 10201653272) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 123709890978005) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 15369609413) (lf 15504007331)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1695823) (lf 1908905)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954029718) (lf 6510256153) (lf 16040943823)) (node (node (lf 6644129827) (lf 15436144742) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 8265136760400524181660) (lf 2089087))) (node (node (node (lf 1417361) (lf 3457321) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027382981) (lf 130307497681093)) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 16040714443) (lf 130307900334251)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 12765570287955625000986) (lf 17248936173)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 123710025195679) (lf 17249067257))) (node (node (node (lf 1695889) (lf 3227955) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 58829979639883) (lf 128108608643239)) (node (node (lf 1253527) (lf 3359079) (lf 1253527) (lf 1253527)) (lf 12550824099) (lf 5704933443) (lf 68726792429613)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 68725987057755) (lf 1153052362061512880)) (node (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969646010416) (lf 53332690051105) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 102264782405656) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 141302345490653)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 18143619751945) (lf 3359083) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834773) (lf 1744981) (lf 16980484331)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 68725718605901) (lf 203416228479026))) (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 126455112319016) (lf 31338833174565) (lf 31338833174565)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 7315628109) (lf 16712016103)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819308723) (lf 14295793812) (lf 1957999)) (node (node (lf 123705863938201) (lf 12482723847) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 9739988966106397196292) (lf 3178785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 119859250413626) (lf 128105521160329) (lf 128105521160329)) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 6375989323) (lf 59930565173323)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 1794139) (lf 17114718415)) (node (node (lf 15235063971) (lf 16912449543) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 15637995657) (lf 1062977070778040484)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 122610379350171) (lf 17248936145)) (node (node (lf 88255274378863047984037892) (lf 15033171985) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 140202833862815) (lf 17249050849)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 125354526933016) (lf 11342766243) (lf 11342766243)) (lf 6644342851) (lf 141302345474257)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 84122774184073) (lf 3178861) (lf 84122774184073) (lf 84122774184073)) (lf 11363446580124630417428) (lf 51132995625029) (lf 130307900350669)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 53332555767837) (lf 8121032761))) (node (node (node (lf 1122437) (lf 3293461) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 139649252048936) (lf 57727649128485) (lf 57727649128485)) (lf 11953940561512599404548) (lf 7181459491)) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243499) (lf 15906480331) (lf 1908965)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 12819308695) (lf 1818822) (lf 69826438324303)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 123709890928845) (lf 141304224522429))) (node (node (node (lf 368657) (lf 3227941) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1695943) (lf 59930162274341)) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 51133398278171) (lf 131407411994799)) (node (node (lf 12013887651) (lf 10200743953) (lf 12013887651) (lf 12013887651)) (lf 851282596235411612) (lf 69825498701855) (lf 141304358756543))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 136354072559706) (lf 129205167055019) (lf 129205167055019)) (lf 127556637982856) (lf 1892455)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 1482931) (lf 1712335) (lf 1941613)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 34638710399027) (lf 122060556427418) (lf 17248919729)) (node (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 140202699612367) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 138548666662936) (lf 15503532199) (lf 15503532199)) (lf 97322144410151951708749891) (lf 9445746397716005126304)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 66527500738601)) (node (node (lf 828746454143238280) (lf 3285391) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 6241820693) (lf 16980484325)) (node (node (lf 2214846489) (lf 1105937) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 68725718556701) (lf 140754200363192))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 123157382692916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 15906480325) (lf 15638241449)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 104465954128038) (lf 14899789974) (lf 13503516619794991923246)) (node (node (lf 2886000675) (lf 15301640199) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 139103322218653) (lf 140754468700348))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (node (lf 58827026554915) (lf 119860995244116) (lf 58827026554915) (lf 58827026554915)) (lf 127007486173379) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3227993) (lf 117108257235091) (lf 117108257235091)) (lf 11215841098488869093392) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 85837127663781805736280084) (lf 1089543) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 52232909840411) (lf 140203773452463)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 15101321435) (lf 1153061708313116862))) (node (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 10268893331) (lf 3424613) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 15101206733) (lf 68726792478797)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 1810525) (lf 1153052362330144944)) (node (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 17114325151) (lf 9371954918371161129118) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 116559507521576) (lf 15503581351) (lf 15503581351)) (lf 13624729795) (lf 6913040483)) (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 7315497035) (lf 128108608659625)) (node (node (lf 50029859676187) (lf 3359091) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571348) (lf 121510330671253) (lf 16980484269)) (node (node (lf 6509830169) (lf 11274616839) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 123709890977997) (lf 2072701))) (node (node (node (lf 1122439) (lf 3391773) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 136351522422836) (lf 128105521160359) (lf 128105521160359)) (lf 15369674949) (lf 15772442819)) (node (node (lf 15944596496403) (lf 3293515) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 5436465227) (lf 16712016041)) (node (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465551376534) (lf 8120868889) (lf 16040943791)) (node (node (lf 87650737709102135901454371) (lf 15704342535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3522857) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15637995717) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 14966972615) (lf 131407411962059)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 12765570287955624935450) (lf 16040960209)) (node (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 8523341883) (lf 15101321423) (lf 141304358969569))) (node (node (node (lf 1302663) (lf 3277107) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 139653010145376) (lf 3288703013) (lf 3288703013)) (lf 58829979607107) (lf 131407143526599)) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 5704933395) (lf 13429720636300764741676)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 53332555816989) (lf 1153051262549885104)) (node (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969646010400) (lf 6510338081) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 116558433779736) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 141302345490641)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 2214797333) (lf 3391851) (lf 2214797333) (lf 2214797333)) (lf 29140480991253) (lf 6241820755) (lf 15906726093)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 68725718605853) (lf 1859763))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 1812127763) (lf 3490115) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 14027432139) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416606375) (lf 120960574849172) (lf 69826438324327)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 121510733455517) (lf 1711436585126035516))) (node (node (node (lf 11342651529) (lf 3211553) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 123157785346106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1468216364241534982) (lf 59930430971973)) (node (node (lf 46731190542357) (lf 3162451) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 7449731147) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 52233044189259) (lf 17114718383)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 69825498701915) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (lf 15638077637) (lf 1044961022799544484)) (node (node (lf 7822122132367603810436) (lf 3342687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 1513254010252525584) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 121510733373595) (lf 17248919785)) (node (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 14967070927) (lf 17249018081)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 1153045214564942032)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 139653412798566) (lf 12684992683) (lf 12684992683)) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 101715094462601) (lf 3195245) (lf 101715094462601) (lf 101715094462601)) (lf 11363464594523139899412) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 17046683653) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 68725987057741) (lf 206716307046456))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 102266661453876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14295802051) (lf 15504023779)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 14027432133) (lf 15638241449)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 14899789974) (lf 69826438324271)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 4094074925) (lf 139103322218709) (lf 139104127525053))) (node (node (node (lf 630801) (lf 3309861) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503843527) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3424597) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941189365801) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 51133398212635) (lf 140203773485263)) (node (node (lf 15235113123) (lf 10201735192) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913260) (lf 69825364451407) (lf 140754603065566))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 138553095848026) (lf 129205167022243) (lf 129205167022243)) (lf 127557309087880) (lf 61029942616163)) (node (node (lf 10256524826167014998022) (lf 3514795) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 15101206735) (lf 68726792478821)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 999920078253801626) (lf 17248886993)) (node (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 140202699612319) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 139648178307096) (lf 11745419427) (lf 11745419427)) (lf 13356277955) (lf 1153045214564843680)) (node (node (lf 1319057) (lf 3309885) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (lf 5436448843) (lf 15638257893)) (node (node (lf 828750302635278472) (lf 3309935) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 5704818709) (lf 15906676941)) (node (node (lf 6509830175) (lf 1187975) (lf 6509830175) (lf 6509830175)) (lf 846779546229620890) (lf 105180088500219139439820828) (lf 17181909176))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 125356405981236) (lf 97318121824421) (lf 97318121824421)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (lf 11879702699) (lf 15906611405) (lf 2040041)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128022) (lf 14899789974) (lf 16040943847)) (node (node (lf 3422871587) (lf 15301927012) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 139103053717709) (lf 139104060407996))) (node (node (node (lf 9887797121271134814212) (lf 3408169) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 15503777987) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 13893198023) (lf 131407546245323)) (node (node (lf 10805813403) (lf 1106053) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 50033349713947) (lf 9372022478413690945710)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 123710025195727) (lf 140203706269886))) (node (node (node (lf 1302673) (lf 3162419) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 128657893703776) (lf 3288703019) (lf 3288703019)) (lf 50033081278531) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3457381) (lf 10671562903) (lf 10671562903)) (lf 1466531) (lf 1843409) (lf 68726792478765)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 53332555817045) (lf 1071986469257216176)) (node (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 1843297) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235342531) (lf 7181475939)) (node (node (lf 1543675923) (lf 3408193) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 7315529805) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 14765695172) (lf 139104127590605)) (node (node (lf 87046200935750735069642768) (lf 11275395112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124077) (lf 139103322218715) (lf 208915598770268))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 138550545711156) (lf 97318121808009) (lf 97318121808009)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 6376005711) (lf 1925227)) (node (node (lf 981886983818403986) (lf 3441021) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 8120967193) (lf 17114718439)) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 9298154428528259072156) (lf 210015244632158))) (node (node (node (lf 1286277) (lf 3162411) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 13356277897) (lf 128108474179749)) (node (node (lf 117108525703317) (lf 3539291) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 16040714439) (lf 131407411765419)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 12765561280206010400794) (lf 17248936169)) (node (node (lf 55528894308389) (lf 14228267092) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 17114603743) (lf 17249067233))) (node (node (node (lf 1433735) (lf 3309875) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 1237139) (lf 3424615) (lf 1237139) (lf 1237139)) (lf 1482805) (lf 6107586627) (lf 13429788191944845393964)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 51133398294605) (lf 811091)) (node (node (lf 8412526037914533249156) (lf 17046839422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441185969645944864) (lf 6510321697) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 119856968712216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033730115) (lf 123710025113761)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 128658296356966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 3825410069) (lf 3441003) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608782372) (lf 5704933445) (lf 15906726061)) (node (node (lf 12819095703) (lf 16644087928) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 53332555767885) (lf 1851570))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 31339370061861) (lf 136350717116456) (lf 31339370061861) (lf 31339370061861)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 3422773267) (lf 3178821) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 13758980293) (lf 15638257833)) (node (node (lf 10404369013426501148690) (lf 3408249) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416606359) (lf 120960574849172) (lf 61030076833871)) (node (node (lf 1008894837821505680) (lf 14227767303) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570860085) (lf 139103053766861) (lf 1711436585126035516))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630403) (lf 59930430971941)) (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 6375989319) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 52233044189211) (lf 140203773485287)) (node (node (lf 12013854883) (lf 17046683655) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 53332690034719) (lf 141304358887647))) (node (node (node (lf 918828892453732484) (lf 3457325) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 126458467762266) (lf 102816082649251) (lf 102816082649251)) (lf 127557309087940) (lf 1062975421309026468)) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 14027448525) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 122610245001371) (lf 15906709713)) (node (node (lf 99517145063587) (lf 15301640209) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 17114587355) (lf 1157564759124410592)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 128653061865496) (lf 11745435815) (lf 11745435815)) (lf 5570617411) (lf 1013431976714698912)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 136355146301546) (lf 15906218155) (lf 15906218155)) (lf 1053962173263995074) (lf 57731273498665)) (node (node (lf 88520954912905) (lf 3309933) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 68725987057693) (lf 141303956185273))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 116560312827956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15369543875) (lf 15772459235)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 14832771277) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (lf 12819259543) (lf 1818774) (lf 69826438291535)) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (lf 4094074909) (lf 123709890928797) (lf 140754468831452))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 1892551) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 14027448519) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 52232909905995) (lf 140203773485231)) (node (node (lf 8338730055520019054755) (lf 11274616849) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913244) (lf 69825364451359) (lf 140754603065534))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 139652607492186) (lf 837765199746654370) (lf 837765199746654370)) (lf 127557309071496) (lf 13208364209916567371846)) (node (node (lf 1252017190627065862) (lf 3375461) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12148170915) (lf 15101206733) (lf 59930565189709)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 120960977551514) (lf 17248886961)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 17114587343) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 1153045214430625952)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 139654620758136) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 828750302635262088) (lf 3342703) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996881045) (lf 51132995510293) (lf 15906676909)) (node (node (lf 2214830105) (lf 10200743943) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 105181121531399715324264476) (lf 16712007864))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 126455917625396) (lf 92919941079177) (lf 92919941079177)) (lf 14295867589) (lf 15504007363)) (node (node (lf 801725406134829203) (lf 3195211) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702695) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167016493206) (lf 8120967253) (lf 17114718443)) (node (node (lf 3422904355) (lf 15435874311) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 139103053717661) (lf 1153060608667254972))) (node (node (node (lf 1286289) (lf 3424553) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 15503843527) (lf 128108474425541)) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 14966972619) (lf 130307900334283)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 12765570287955625001034) (lf 16040960233)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 140202833862875) (lf 17249067261))) (node (node (node (lf 1433745) (lf 3195187) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (lf 58829174300739) (lf 128108608643271)) (node (node (lf 10671562903) (lf 3539301) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 6107603027) (lf 68726792429645)) (node (node (lf 86441664369572614550798358) (lf 15033475168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051482) (lf 53332555817037) (lf 1153052362329948336)) (node (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 4094042145) (lf 6510338141) (lf 3326211)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 1017924579749298371) (lf 6778806339)) (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 6241755205) (lf 1908967)) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 120960574849172) (lf 139104127590573)) (node (node (lf 123705863954589) (lf 12080021511) (lf 123705863954589) (lf 123705863954589)) (lf 4094124061) (lf 123709890977949) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 139650057355316) (lf 101716168319113) (lf 101716168319113)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 7449747535) (lf 61030211084363)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 189122443116568) (lf 16040911055)) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 9298167940976408625308) (lf 210015244632126))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 15638077639) (lf 130307497435301)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 16040845519) (lf 129207851638955)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 12765570287405265141786) (lf 16040927441)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 15101321375) (lf 17249050873))) (node (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 1302679) (lf 3457383) (lf 1302679) (lf 1302679)) (lf 31339638579221) (lf 6107586579) (lf 13429788191944442740780)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 68725718605909) (lf 811059)) (node (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969377509408) (lf 12986944728738600452128) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2451234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31863ef8b7e98bf1bac3264c5d8132024c22786a308d91eb630187ad18b72dfc4fa4c599296313e49588fc8f5b27f462787ad13a9315e3c1891b100621fc477830b0a2a1942464c6e113e11eb62e989e113ba13dc3018c490b8215cc04c80970686232440188d5128a15643de87c102321c8c1ea83db13b20bcc1c887ad0eed315631a86e0989f313c4ee48c9989a24944648099012a024c3c6868b08da11bc2948421022202e428c4c4f812a024c627853b18a72734628c0f90229313e1aa8c4d8a762732625c05712b603e407e80e49893016c02b85bf0ba616f2623c019003618fa57ac99512b618dc57a4c4585d6310e316878698830254049833d069e04544e64c3f8ef21dec39e871313da1a344f44c3d83ba0c3a61dc099012e1cdc381877698731c8c3ba4c378e4619ba61ac09701260d6c5f84c338b4615a2618c3990f6930be572864e985b08643444c2b84321a12614c59d0f65309e2458570984b18fc3c34c2392a222861fd880190022282610c7250cdd2aa655488f2983f0d5c1758318983b025c049835b0499306e3928670983315cc2924c178fc61eda60ac573182710842924c118dda1e7a607c2ef05e2007a606c61d0dde109c32647ed926a1fb2605c19b08012b06560807298130a0413d8400980f1b4c366849b08f93016061830898070d0c600c2df07360c1a5ffc2df13b12c6e04c80970fae2c6a5fec6a70d012fee40480548fd70f541c747e98fd61fa25fcc3b10f412fde0638308922b01cc399881d11c624525fac25104ae15642ab811d024211ec2398aba916b24cc45a43cf882e129c21f43cd879e01841e64bf38f661ec42db8b8097e3084c1254bef8e82085c3414bed95e212225edc45717b52fae258843e97d3016402d80990e421dea5f3c62d0cc92b3e2d48ace92071e9449b88031206246c365854f0f052f96226868091131a7c3414859840208ba3ffc8590ffe24b43c6481f9112207c3c64be389ea18325f0c77b05761dc25efc20904912f76105833697b71cfc3404bd98876149a5ebc9810dda25e25eac29700cd2f4e19e879497a32f343ce4bcf867a1e5a5e6cb39126d2f2e33087a90a392b4656887bc961b2c344774bc992fa2cc44bc4bc783ea1ab43314bc58e362f0e1e387b0978318bc3c34bbf83ea1ab425fc62f0e02198a25ec4bd097d2ef6227846c903f200449847f980e61fe440f4bbb874e0dda5dcc7850dc52ede09a8570976b1cbc3de4bb386ae1e5a5d8c5c10f812ebe1e087b4975b04d41cb4bab8e2a019a42dc80110b5215e495885697532ce44774ba797421e825d2c7690cd12cc6014802716612e8e21d866097031c645c04ba19552220a5cfc61b0cdd2e7630d86729737084c3414b99970621525cbc44b0a612e562f787510f992e4e227868097231ef459c88e6971f0b0c0434ad195a225125c6c6a90f212e2e34e879097130d5c3ca4b879102227225fc4bf0f79220649d8880970b174c2974b83927623c25c0c71b00cd20c6476883096e72dcc3c64b7f8d6a1e425bec44f0a652dee392867496f316ac5bbc4370a392dd63fe8928906724cc4194b73925224ac44f4b718f82132c3df4b6f80e6049440b8835926a20d25b6c803128a1f025b5c3c107212da6175835706692d9e1d087a096cb1ffc42c4b638f0621fc4a3891a96c317942428570886310c428e4b5f8e3e019a5aec7a116b7249c5acc93b12712d5e59c887e96ab1f643c84b3f8d6e2cfa5a9c5c50f812d4627a8614969f17742974b2f965e21625a6c5e90a692d2e1cd83749693121c2b84b478b3215aa5a2c80111112d0e493893b11020c2a5a0c2eb06a60cda467c8cf11da221a465c93b11952cfe1b08796967b23d44424b3b924a2ce64a38944966f2c344924b358bce14d2599c5790f412cc630d8650965f24644964b2d85ee0bd400f485192462142595c3751117200c4454b2985be2c9e013802506152c9621d846e96471c243d84b218bbe185258fc44f0d0922ce49188b2963b188c3c14b1b8e7a1de2571cae311012c661758357066d2c5e34e8b158fca1e42589c44f0a612c4641c88639226218a587c2df074e0c1a586c94711f12c2e30d864e95e312a45784b0985420962583c8b51266229a582c6650cc612cc38b806695f3137457c4b0384da1ba2580c7350dd12bfe30e86ed0d952bf630e86ed15621b2c57dc937128e240a57cc2c7010d2bde3ec87cc95eb18e400f4af38c3a1b4a578c4ab0f5d0e161c2856a95df09741c94aed8fae1f42575c6330f0d2ba63eb8ae78e861f32572c8f115c724ec4934ae19412031c5194adf923223fa556caad00152b7618381d10ccd2b6e1f785f10fa92b660b2839095af04d42b548f58ffe23d256ac4b50dc12b4e31a878695a3200c4644ab98016077c55c4acf8b4e019a566c3c50e1d2b2e37186e9053612ac0334ac98fae1ec2563c7030f692b1639b86e295871f5c3d74ac1902e1fbe02a87ef10151fa63f4800a957f18ec24386e6957b18ec31e801e9577002c55cc0550fd224cc4044711902a24cc45f470f8e221c3c0334ab7890a2ad62f5856895671e1454f4ab187621e7a557c44f0a552ab603987ed126a205a555c81700e52aa63fe893c954f106420b86e0954b0d6408a4aa381f214c2550c44f153f084c3424a9d81be148a54dc02d015e055c09b807500cd) (ReplayFast.packedGroup 6 0xe3a688c7850c5e18cc138838e9a1f15e43ce4939927624e43cf4d0d85160e3a685c7250f791c4638880729a1309b41c74d078b821ef2682c2ed071d340e35d87969a0310bc3304cff8b8214aa67ec4470a5533ee2f387d499f310e43304acb872e0e3c0ac8aca97571c5c5d548af926622ba67bc213066533d610c833a99e7168c3d98cf18ad615a414d815915e2019a615c639185516c62db85b500cd09062d885b300cd08fe120823f08dd33be0318065079533b60c583f499d71a343c68b370ce533a618e831902c20392673c3a114953396018866499c71f645bf4ce1923a1e0a66fc1e90cc52e3e01f8b8e99bb1d141f687ce99b70b5c3a2877897e72fcc66cc02d0062148a66bc1870a5d3356354866899a70fcc2f887d0999707746658c4899a3061c29a4ccf8c3618745434ccd973208ba40ac9331029332e59e83069993105c2454b0d8cde2c343264cc7805a05845c04cc5805a00c42924cc385be0c1a660c3eb067532fe376879c996b0bcc19d4c0f92b6265460748cd92562332659c2f30f0d23ce49588f2995314e44e6482f925620ba62dccb313ea32a43ef8cb318b532a665989f50f5a32a465989f50f5a015c02d85730b7e14bc29580fd196932f63548796996b27e46318cb518ee27b402b895b06ae0d6c4ea80e313a22fe4291893d084224ac65288f313d231be30d868f18dd32d622a8af5165b2cb43c34cb390121eb429780f9139a14f429d89e50b32277255ec07700b2256c4ca8abc995b14dc4ee4ca18d1a32b44f446df8dbe0e5a55ec1cd157a09c2596c95b132a2cb264dc2eb0f0d20263d68099012a015c02d88090b72326c2de48098f5a2abc4044c658e7a1f32404c9ed101232d259dcb3b0f79202665989f518ca27a434688090b5a27944f087ad0f561f5c4fe85c5194223e465ccca30f8132d665989f513da31944f4861b0d1a20242d689e513c21eb465a89fd0f9a1c8c65989f518ca27a430d868d0f5a32ec47fc92d123223fc65c4cbb91f21e3265ac5c5196a1ef44a588fd925623f465cc66f196f11042954cb58132025c39187250eee1c0c4f84cb396fe1f7c4044cb198b21ef2404c7ad0132025402b805b0b7618544048caf8fca23e44fa48098f5a026404a805700b616ec30a87e513ea2024345809918ca27a4049868d177a27b24c8c099012e1bac37687750e6a27c2404c7ad0132025402b805b0b7618544048c8e9253083434148098f5a015c02d85bb18ca27a44fc85730132025430a89e1132202244ab878d124e24a449d892b0fba24e44a589fd17f21e743d08b6713aa1be437b86ed07320ed44ec805513e20bb44048933194220543df87c10996173c039873115a627b2655cb5b0f193196632805700b632ac2de4cad8d162c92655c6ab164932a604c80950fca1852653c3d5066532963578b24991f1f944fa4c6b87aa0f6c6354c65991e1aac6324ca396761e32650c3d500ea015c1ed89d905e60e4409c80b30a5d327e1788786991f1eb404c809500ae016c3898c8f0c5e326c2dc8c9d8d562e8a64dc7e30c2932663898099012e1f7c354877a991f1c4c04c809700ae016c647862d0d2a19843bd87e3087616e264bc9d106be2752647c7130132025c03b80790eaa1f5c6474c9587b61efa649c34119230e6c16f8308991f1aac3bd4c8d8c3a193a40cc81900e5322e34a866099131c4c5644c3f8132025c3458c3e91d723b44754c87803604d46134afb95f61b32642c6eb0cc5320e1cc87a099030e9c3d04b258132024c5924c7f8d6e1e4263ec9f10e6e1dda4a2c69f0d5627b430d89e891e30bb41c847fd8132024c345869308de10ec4f447ad8ffa27d447c87ac8ff72f343d047ad8ff623c43d689f90ffa27d44fe85c10ae6026404b878d0d1625143bd87790dd61c8c63dc79d18f32f343de49458ffa23c43d68c78900714f44e647fb91e21eb44fc87fd13fa17042b98099012e249449388030ff6251449c87bd0f3a1c8c375877718f3180c3f347fd8ffa31de35a87968ffb23c44fe87ad13f217042b9807900ea016402b835706b60f4c4ea89d107621e8449b893d10061ff44a288f30f7a1f0439183d507b627641798c770fca17cc2b1839098ef026404b87910d161a743bb86a913da1bac62489e898db2d644744c63812a024c07c835d02291eb63d6807900ea168c2d685f298a70bcc1c74c37888230da61dc0b918c523e604a8093067a0d3c62948f180ae016c2ee85e70b76279404c80970fae30ec478877b0eee1c8c39e89ed13e231b4311868b0a7a273435c89d1069a1e34492880311f231d63378c7388822a8a638c0df139923c63d685dd18e227d44f28099012a024c478853d139a045408b85290a3611a2478c33d00ae016c2ee85e70b761c4c4f48c7113ea1f5c61d89f10c3a279404c809311e2319458d872313da1a343c68925100623e4337844108d923c619e89f50dd61a2c3ab878d0f9e2494493892910061fec3fe88f911e2227c32783d50d160cf419583230a621e1c220867713da19cc35c89d103ba08844ea83ff06aa066c4e64c7180ae016c2ee85e70b761f5c5bf4c638842148a624c1dd16151eb602d80570f5a17742f385b88f5b31244ee87ad18c62792637c1dd0ca131b635a89f498d72764634c2f30721319e29b89f498cb026404b87790f521dd2631c53713ea)) (q (ReplayFast.packedGroup 6 0x369c1a18c031b6308ac1fc4daf8c5a36b65578b131726137c0c485f29b571994330829903f136a638987709b4f2a2451183470f19369607c83349b470e8c6d0c1d9060d36763848d9d0b621eba6cfc4ff09fa047c5564d9d8e3e18bc3d88297051a199c37186e7086a13645f64d9b916a2fea6cbc62f0e121b843d787b115e2365a6ccc62f0e121ebc3d886610962365e0b285b89b2b20044a84d938d52198a6c8c6970f21363e4a5894912a2220c43c88011b1b0c241bb8d4707f6050404f81691b1704940668827106d3626311872510fa25243de4d87886a107a6c2c6951b0718b45d14d818c9e2aac37787ee9aff0f8c1f08ac09afb1e1419a481d971629ca1cec1db073a0b44128881c9af70d743ca4d7982422aea6bbc827101935d634e8a729177278400b8013002a22ea005c429001622b26b9c2df10f92076378881c9ae30bd410e4b5787b624ac5ab87c09adf20d45554d6d869a0d0c50b492b873624aa12fc25f0dc935ae53b857914d535a62f785f1002d359e26884db08d935966a6841d0a61358e1368aca9ac3287c60589fe9abf29ec2bc8a6e9abb01e403a85f29ab72a143498a2a9ab30b0416281ce842f085c3444d5784da34cc3714d559a661b826a9c08509ae3546374828f04dd353e34f86809a9b010401e85309a97066c2ff4c1b8c46306a6a4c3db0f8133966728cf595261bb45424ceb830a04da672ca9313922a12670cccf19971bb43264c4995262a141d08c109393187432649c5805e33924e0c02f005a0c724dec63d05de1e1a4dcc63b0f0d26d62168468936318dc34049ad8a4214740708cc9135304dc2b749a594e214f450549a194e215e4532499d933216ec28e49998a46058c28e499581fa0cd24c9c2890dc5262e01e803f0671256e031813692ab010401f8688924306fc490494783ba2c3a49dc35d141524d618e831b052e07ea499c6a30f2d24ae16f833f03ba0c1a147c6e1051e1ba2491c19b06961002490c28b03f1247e0ed8b0a92371a3c665401f92de007a48cc98b1231244e4bb8912921b261c48648ed931e23b2471c98311c5236e4b388da91af257c46b48d592fe2352469c97b11a5231e4b188c6918b25ac46248bb92e622ea043c95b010d22de4ad88b69133256444c403b805600ea011c08b0066008a043c955010d005e00b8086802b005404340138026021a00fc9a9003d24664e2801e922726c400f490d9382007a476c9c9003d238e4de801e91b7268400f48d79332007a46ac9b9003d234e4da801e918f267400f48c5934a007a45dc9ad003d22de4ca801e9133264c00f407d80fa007a03dc07b003d0106020801e807f00fc00f407f80fe007a01ec03d003d015644c805480172264005407391c601ca3fac8e30fe9229647188ba9057238c415480f9226203a3fbc9130fed1fce48987f290e3244c43848419246210241dc92310751fc649187f09147248c469484b9246212a416c9231059209e4918826900f248c403483f926a20fa449c9351219223649a88b690bf24d442f4825926a2092280c9330a0120f6499883c90bb24cc42e48679256219a43ec93b19c1054e49d815290f724ec46b487992762232424c947109121de4a388d4850f228c1434177914605da40dc8a3103521d64518892882723b4209481391da204a055c8ed015521a647688da903b246440e41bb923206ea3c1c9210f05219e48f87829093246c3c14501918a1402420c8c70a01104e452841285d321ec174483f90ee0ba241ec87505d120ee43c82e8904321f4174428790d20a1a40ec867050d06ee42481ba82ef21040bb41539076054a40dc83f02a5204e41e8152815720840554073903a01ca407c81b00e501564098054901b203402a47f7901e0152005c7f700151fd63fa800a8fe71fcc00547f18fe2002a581c63d16052c3630d8b0c987f186c6754be9812e2fa25bdc62316f530d617a8cf496d70bb45b54bef8d1e3122580c7d7187d03b631c8bee806b00d407644458c6a2c02169c08f05a50676046819c819b009406641e1804e07820f1c02703c503be01a80ee840f00dc103442b80721112214c0290855010e01484288047008c02144e581221392065c02501952fae3528c3485b700c45f540e3805a038a072c02d01c9039e01680e68353025c16d41a5812a0692023c095035100ee01d8046961309d45844af980822be2074c02d01d1069e04a81a6843b00fc10e443f806210fa0ffc02f03fd07ee01781fa83fb00bc0fe41f9805e07e2689c02d1a2533262538cc8879f00c41e746b18d621e5a6a3c19b06820fea6a2c1650b7e350e03283d29a8312142b44d3f8bca15a258ec4570d11247649d891d163934f626f84d10ef1134e3b984d30ef534ee022846c921324644844d27808a045a482c307110724ac441481792762412405cd2b0e5601cc40b89351016349c37a86f300a934e621c86689a6f24e44934d35830a0e42699c7050e0e019a698c265071d205640a80729a5f0a3c1384d2d8bba1f42695c58f1a530ee43d04d278f3e1e741dc83b70b1a0152692c5cb0f81348e06183b9061134860a783089023015447188109a3f1bac3334d1d8af2294a68dc61b14ad1fb63f6800a9a3311042994bb997720e3a455c9231155345e135838e9a2b02e418448a9926a22a2689c0af02ae039a0e3c1c7038a) (q (ReplayFast.packedGroup 6 0xe6c19f8d8f0f81362e04f8d8a9b331c3c3d84d9782b205842b785251a0f135c6644ad18b461ecc3d7829b198a33cc280816100ce2bc42b780af19d514062d18520859b14041668a2f11ff28cc5bf85371475207645f84e4859b140416f82cd14aa29ec53c8a1f14c613dc40e8a77068e23fc43f8b451672212449886190f1a1a2c348853b14e628245c98de10e46341a47fca55143e298c6ee8a71068e13dc4f18975135e29ec16f88ff15a217042e685cf1b2e0c2c18481d107322c8c53a853b141237843c68927125a232c0dd851914e6108434c8be69b2f298c2e785cd0b82295450f8ddd14e20d1c27b89e312ea26bc16f80c1018e28246f1894b1bc21e34493887d1bbe29d46cb8d990e461a643df8a7307c218943138aac9bbf173c2e68dc11bbd37866f08a1e9bc7287c5ba878d1bc31a44539844f01f214ca6efc62b0fda377c5554ad194aa298c50f8ddd14e223fc1a384f714f60b7c6f0830b061207441cc8b2314ea3624539862d0d2a2f9c5c984210e462b4428c4de194aa298c50f8ddd14e223fc53d8d4914aa0304064834714c613dc4f18975135e0b7c4a5894916ea219c43d878d0ab2155c345811f050e366453a48ff943e0b7c47f4ddf87c21cb43df48ff8ae60d1c28988fe9bbb0d1c27b82df0d261e34493887d0c32186c30e8a7314ea113c34f8ddb8e6a1a0240ec501059a295453184f7103a37665c68a709baf21d44a8481d943e0b7c495887f1092186c40e48ff86120e6438987b6859b14041668a6114de23fc29b8a9691ff298427b8a2b11fe370e5c68a849b7b14e450a48ff85be1e44495887f1092186c6de42cd8a0223fc1668dc30b8a375629b8a528b0f162c2c387ee9ba70d1c6d1c2df1b45370e29b8dc28a1f0c2c3be850f0ca1370e47f834714be370c6e8c78d0d161a4c3488a5714b218b422787130d0a1984331842f037a007c6e7c2f70f0d0b361668a6d152a17145ab8db5971a2a0a166c2cd1a9217145298db514d5373629c8a069b6b171429c893b9af6281a208c5310a5e115422885f301020872166c94910f6252c16f8369127629744c289bf13e629ac27b85750b8a219c2ac85570c320474090811f08e22d5c5408287151e365c38487b10f5e1b9c0b2828d058216e413784b1037e199a143c411129221ec4a88bf50c5611cc23c86c30fda1fa45fd8aab074607641668286927724ec2e28d751296220c4954d75971a29926adc4f909f61fa249dcb5712a220041ed839b1a8e1e443ca86a9127523fe50d88ff18eb14dc51348ff943a17141ed839b0f8225444008d4718e9140647f850114f2287c5318a711466356c6ce8a769ab70b7c50f8a7b0f2a1e446ad8a7507b624ac1cd8b5710fe222c59c837706ea1efc2a8824f0e461c0c42486190dc5356e345833d05be287c0ee861d1b6a252453d83db0f7e1c946ba450191fe356c2808a351462171450b8b7f14761a4c6b04dcb89fe1fc26b0c3db069a32e2280cd5b11fe0b7c2808d61068e367453285c507b60e6c3e0894b12a2220c5ba8801060e36c66d8878c9b3b0d1c3498d9c9b8f1bf402a89109ac335845328a810b8a35243ca895110020f6c1cd8d47127535865ab85c514d61e541ed892b0736220444e8d4706ba281a280c5011ab623fc5108a1d144a17141ed839b0f82252c4a88b751002351c63a8a271ada1e34346868b144618d46d64c759af627fa427c25b10c620a2280cd5b11fe140451089d1143a213c3458791144e1a345118aaf162636b40c486370c7217cc6e388c6909f171463a8a270f2a213c5c58a22909f0cf430e899b12c20b7c3928d890f7a13fc27e894b129225446278db51002306c0eb87ed109e0cf4103835d05460e6c6b04c758c3a31d4511853d13fe371607c8b1298eb171439287bd129614f46278c7513fd14066ad88ff05be14046e285c10b8a2994535861d03ba1e4429587950d16110419e8db511f630845c58a669b8b14045ab8dc49b9327ac4db8ac09b8b2dfc540450185be140c1a38dc50b8a29944b889df0c3a0774349878d124e2e0c440887d0c9e1944183830b01461bbc3788409074a14045fd4dc59b8a1a2c34986910ffa29f45578b131b5a062431b86390be6234c6e3cd6701e600ea6e2c3470f1a370e4928b391a91356e47f8a3f1ab62dfc54b4dbd8d3a2a326dacb831102194461d830a9ab72a145158d5b068e36763c68927110224aa47fcb8d1b6a170447f8a7b135e29e44ba89e312ee279450f8a6314ee28cc6ce83470b9a173c53a8aaf1b8629ca4f0cdbd0cc525ce07c852e91ff36d42e08b8d1b8a17144b98a1d13c228c45368a6b068e36745348aaf14ce1a44392862311fe1e326e2cdb50b822e344c78a97131a271c4fd89fd14562a645378a3f1b3a0d1c2e185c715262abc5468dc38d221e3449381bb125937063148dbf89fa21f20ddcadf05be188c43e84ff09fa36dc338872910321fc412b81d3037536de1028203155936d65c68db5152e28ac51f834705be36dc54686910f1a249c440843b0a4602e41cd83089b7b07446014dbb8e4a2cee59d878c9b6b2e346da8a3d14522a541a38db715161a443c6892516721ef43928a911b7318bc3808c9c9b6f18b434a8dac821710ec589844f0a46042c2354db58d56336421d8b250a3a16c438f8669052e1ec26d9c3430f19369e1cd8a891446) (ReplayFast.packedGroup 6 0x25d44d78543067e3892713c2df127a24dc441886711160ddc1ba81b90d92096c02781d9024a03041864e2585be0e9c7118b710747252c4a4888316b221e46c78da319020ddc2c883a310662fea711c2df074e203c40a88391c4632043cf85910b262fec595cda304f22cac43f4e2385be24f449b888311160e8c1bb4e21943e0b7c1d38a77068e207c5388e21124e24945ac887916721e7c1ba87bf0dd61b0412787231b621b8c53a4e2194ee287c3c686910a762f4e5398dc514112b462a182df074e1624640893d126e220c4458b3906ee0dd43df87c1055a172c2e48ad11c42273c4cd880f10722f4c1d14e21927a150c1d3833f055a220c16f8cc31b460c241d181d30a1220e443388630d92096a70fc0c906192b462e088ff8a6e14e470543a385be363c18480c102490b361b482cd0746275451e88ff15a228ba70ec61d1471380e29c8a009bc314dc5194db58d3e2e4a678c6210c3e1fb21d1c2cd06d20e8c53c89e519e22b4452a4cf194f6287c4f189af0a8633c4472892b1bb136c6316862f14e633ce3928a7491cb0e6c1ed82df10fe222c59c837706ea1efc3e08173055a132c2e8c7f911ca1742678ca1f14f60cfc1cd83db14ee33cc6018cf1129625445ba88011b6133c653d8a1f07b61f042e087bf0e460e6c19f8a77103e29c44f2897706d2380c67887b1159e0a4c355877299e729dc43f8b45167224c43e0853b0f1a17046f08a08874733cc1d18a991b6a386e29c8a1281df13e427d87ec814b02940774e198c5e198a70bc1c504dd36d65148537152a0f6c70b892b1b69385e43f8b391c2b1f04709c5c112e50e8e67982cd0746384a702c39b1c09384e29b8a970a7235ec50a4c7585ea0bdc47643a3874631d47098d6d144d384e19f8c749c1f086422b8df89c13022c04782329c0f0a9c158822c8817102c43e4e039c12381a63ac3a318ea380c2e082df07b60e6c7028e0d8a6e382e4b98a109c07150c6a48c019296220c6d18d8f05be2c9c4a88801129221e41ed839b1bfa0fe41bb837519860c2416781af018214dc09289bf106e20e43f888631bf6096a1d1c3a3067e30026b7cc631399326664c89e898030e8c7068d6f05be0da47048e030b821eec7078c01111e382c3d9839906ee04642b54e118bf60fea705ce070dd60b7c2d4839b1236382c5c04e0f86d21c8c3d887af0b520f2c14986b50ee5380e1d18d6f1802252c6a44d6f9ade07741b48d490b8238247038e029c13015c02c8c5b07961eca703ce0919e216a45c04e0386d21ec43d78cef0b520f2c3d882930f5e16a462d83990f7617040ee872306d2381c440889d1a8e380a703c7b105261ebc2d48c5b0732077439182df06d20c240638e039c0e380a588c1251622096a703c6a90ee5380e02f8e03141535be6b783e31c1d35be2a18e070b9235ba706ce0d192a252c600c8831801383664a83a31c1a17242e58d6f87b6252c4418d8f03ba150c708895110020e6c1fd808d1ade1c4c4d94e119296220c6c7894910f207640e981dd05be150c1b487b10f5e0e6462d85a906120ddc1ba83cb0182049402f8839106a218c4a888011296313c0e883fb07f20234167822104562aac12d8c1b136626dc3168697160938363de8951100238341f18dfc9c1f25444008dfc9c1b150c1d187bd1c0f252c4a4887912a220047034e0b971625fa704c71312f5381e4418d8f05be2c9c1ed839b16ae351c1fc8cc306120ddc1ba82cf05a2074c0608125106e20e4431825b1bf61fc44cb89b306ba1aa43c94dfb89f218a443343a397a627444b183a30b8233c456785a90b4e0b7c1b48dfb0e461eec1cd8e0313fe38160638d47170e0c22701c52f0a5603dc07981370ae2135420d848b1a9a1c3c700c63d1bff098c3714dfb93a2258c1d185c119e22b3c13985cb1336273c2a183db1bf61efa1d1c3db0f822f4c4a88801129221e44a5888307360f6c4cd89cf0a86330c6fe83a31bf537f61cd819507f50e8e1d182df04ee0f6c1ba4dfb9296220c6c789511002252443c82df07b60e6c6b783f906ee0c240388871813e049441c887105a5363e16f83a501920c226b7c9511002252443c894b11060b7c1ed839b06ee0dd418483f9013e04941508d6e99e70b345bf8cf31b1e2a626fcc017002600fa6fbc30902860dda6fac53d142537ae366849b0da5363e54a8a290a86363a6cbc62d0d2a198a085c78d0d161a4c348853d15062a2c0858a129b1f0d1c4fb89c307b636343df87c1099617042e58deb0f1a1a445578a8a99e70da4679898f13fa28ac5308a970b460d1c3d987af19e20e6414d881f150a1c246cb83ca99e733cc6c78a5c9be7187437786cc9b0318743968d809b1f286c1a389a713b6363c2e585c91bdf37446f5c9271262220443c88011bbb0b7c1ed839b1bb933ce6f5833f1bd6168c3d987af05360e6466283691bde35242e08cf30ad615a402d807913ea2a6c40f852513d21c24664481f83ba1a4c40f8cc29be3077432a4def8b461ecc1cc82df1bcf379c4a54ded83ba2a026f5c5a30f660e6416f8a271bd6252c6b68de69bd7168c66289d119e237a62e08d489bcf220c6f2c3091bc702e42904d8d92a220044a488791296220c16f83db073636326efc2ad16dd3776184837707f2351c1fd809f02820b3c0668827103133c63d98cf10f5d363e16f854307b6)))) (q (q (ReplayFast.packedGroup 6 0x10462088a771a92295429d8e6a9cdf25cc5044e6d8d322e4a735ce13141139a62e28a530a6e29aa690c3a51a41383625187ee882338342084e658e12199a706c5390a7a2972702c2df074a30126f7c2df1c0910462088a270f2b14dc50d44119a92172c2e4841114be276c4d38a5d068e37ba208c5c11c190b362e28d488007000c1668a3f14661044732879512a1399e1d4879f04f20dd23cac8011af61e545004e6580060b3451f84111466380c5198d7b14022d9c4a188010f29391e37c891e8f2b1e5419e8e2987b62b42208c003059a28fc2088a2f1c8e25245ac8b670ae638a2731c53d140138a65198a3b1cc6285c6b086931c51398e2e0853d12e62802723c003147628fc519853d1c8d39861ba837905ce0492723ca011c263522714ce211469380e2fb8d489aeb1a2c3498691146a360c51b4c8587b638544a48b5916cd104651983db082224dc59c87c10b8225cc7014ad18742262e0cd83fa88231044519493b93aa004c00b801511b510462c48b6680070b34001841114560cfc51583a71abe320449d8a61127a2dd44418cc3128e0744542898b171a2a5a4c5c78d0d161a447238a8c92772b4453d441180060b34642833d1276287c50e8e5b07aa38a44b1833d069210444ff493b990a000c1668347068a262c49d8d749b632d64640493b9cb624ec5354d7594ee35ec504498b990a0cf43ca8c85067a0d1c1a2800307aa261c508841181f20ce419a82f505ee10444c54d1d8b123472642c003059a321450f8a1d07b6396a642c00305be0b341d38d7514c60f6c642887f168a222c59c894306ee1f042a38c80990b0f6c6428a6305be0e9c53b881f14e2398c6d88c811ca621fc4458e649b6324f449b8b7516721e343df868b0d221c8c6d88e609ccb2ce41bb85470f81398e53b82df14aa15fc27b8c81127a24dc5ba886716721e3430c87bf0d161a443918e61972629ca723c43b17cd38fe6d886629aeb000c16683db1bee396c4b889ab13be38fc7308a6b1aea21fc5a28b391286391c3e04d759cb6251c6ba4e61874e207c3c68a650d161a446d78a669cbf057c08b4e5d9416371453e4e5b8af217146408bcd0f810e8e1ae8cbc8007000c515833f0745394e1d382df1ca30c2405c8b6f1901393640f8a8518df0b7c7284b6f8ae614821d1c3a3000628ac16f82cd074e2dbc49e88830612251c54280b91c5e29825b7ca611456379454b83a719022dbc44288f514c215cc28e84211c422e2c5428c6f1519391630d868f0ca12dbe2b98b6e9bcb298416f83a7103e2a1472983a7103e2a147228a6096df0b7c6f240038746150c1668003143e0f6c19f8b2b93c625d44d782df074e393453b8b2b127a24dc441888b16720c241bb87bf0f822dc40a1809f10ea05cc5b74b2b85be0e9c640879f09462cac72a8145029e0ddc72cc3091caf220c4474e558b2a1fdc46f4e4d94aa0b7c1d3881f14e23934729c93d110639461848e4f817238ba726ca55074e207c5388e45990236462b98e2080070e8c2a182cd07b6000c6c8833d1ada38a2718c015118d38a63ca8a269bbf384c4ff4d9192c2273c16f83a71bee36443e0894b1292220c5ac887919860c24640837706ea09dc0d7809f0b1a203440887f71096219441c81e3024a3044037825a9b2337dc4cd89cf05be0e9c2e585c91c9a24f449b888311162ce4184837706ea1efc04f8dde80070cfc0014863802a2432420ce131421000e722854305be0e9c6fb8e291bce24f449b888311162ce45938cc31b460c244a3837706ea1efc3e081d3013e0ab42e58125106e20e44138863019a096c39286c910ce21040018e4b13ce36444f54de785be0e9c64085731c9a379c3e04df785be0e9c6fb4e298a860b7c1d38e29127a24dc441888b16722c9c6618da306120ddc1ba87bf0f82074c04f82ad0b96049441b8839104e218c066825b0d92219c42080031c9614f44f94e2985be0e9c640879f0ae616345958e291c9a1f044a58949110621e45938309128e0ddc3fb80b9013e20a4066853d1c6139362fb8c809c8b0cfc7224df79a5624f449b8883111637da722c9a713b625b42a182df1b1a1f047228e4b1a4734ac5d08d229c9717242e582df074e391c49e89371106222c59c830906ee0dd43df8e49817a377a723c5c90b960b7c1d38c810f3e163459587ef10222aac4878e470f7e252c4a4888310f2370c1bb4e4785be0e9c39682ad06ea1bec4478883128d2cae16f8b2a9aef35dc0664e458a86390e71985c11c8336343e04e3f85be0e9c493892516b2220443c8b39190234ac1bb87c10b1a172c6e14e3d800a033271dc725151138e607c83350a620ce417a82f70a3a105401f4e378d8a096a71ac43b0cd138ce4b98a049c6329745408e2f8876148a716c0f9022538ae2908a5c9c530e9c4f989db103e38844f34e258a7a26fa710c43b0a39376621a851c9b870b7c6d183090fee027c41c812487470b341d18a7b14562b4619f8589190224f44418537128e370c54b43a3859a0f6c5688a1f1c420e8c19f82df074e37643e0894b1292220c5ac83090a2632026ecc2df074e05cc1bb888f110632164a38dd88747388450f85431c4a0cfc4f1897505be0e9c43a83a30f7d21d616f83a70e5a1cc41568a7514e60dd431a869d111e21d444189431986251c3cf81d1190a29c2712ca1f13c6) (q (ReplayFast.packedGroup 6 0x42c5158345067e2212472cc6d0bfd22165158a7b11ca2a140ee8947110a2d1447a8943190231242b9858914c21474210842d1c8a31d45698a8c91cb29ec4728b45128632042b985891c422982472ca2b11ca2a5c1d382df165629847248c6f87462852595c3a718dd239653d83470a6e37921a2c10b00062a643ef834490eb066c0664345821629ec54b83450edf14dc53045478a7a29ea1a2c10b14562a5c1a38a990736207c54287130a8e249c44083448a8f1e3434586911b062a321a2ca2b152e0d1c1cd8e4c813b02e42924035813a00d2085c2df0006042c3b789af12ea278c50f87df14f20e9c1ed833f0a8e295459587c116e21efc43a834511ca24f449b89431106222c4008d8f06ee0fec0b98cc59d020672472c3db12ea278c59587bf067e0e9c4d78c810f3e15fc37588e512562c3c53881d10d5238fa595c33f074e0b7c4a5894912a2220c5ac88791002363c640837707f615fc2c881691b85151e19f83db074e0b7c2818cc50b822cac2a38c81127a250c441880112e60c241fd81051411331619f83db074e0b7c6d787c0868b0e9c16f83451c9221fc5a2888b12860ddc64081730afe388a0dcc1b91c6d151e16f85730a8e14841bb80b91cb11e5644183088edf1e54662876f14361624640893716720f6c3e085c1180239ca3b7ccc50f2a1e6c085800306d20f6c72d8a1d079a1dbc3e085c11bbe04041a08ad11d1222742b98db08edf2874281896313a20e9c16f894b129236344418b5910f20cf41a08c810f3e0ddc1ba89ff0ae61bac08c824f0a4214743cb80b901ba1dbc18681d1053a019c253856e998b1e541d382df198a0f6c72d8d231c661624640893711162ce41bb87c116e21efc0b985c11c3e37dc6ee4e339a46396c19f8e429c4f17047194d23874e0b7c72583451cb6348c7204e1f92e6265a6eec2df126e222c1ba82ad06ee24f44418ddd00e6203c55588651072389c27d80ef024a074c70f4e4b8b1239246c5cba11901348e1a28d8b05be348c72d896d134e392a724c34517ed37de4b989ca9bcf2e841844d8b8a72276a662c795074e0b7c2818cc50b8a172c1ed8e49067e37dc6f3893d126e220c44583091b160dda724c3451bce0d144a1880115a1331628183db1cb633143e04def86ba31da6eec025004e0c326e8c579190136be4a5894911062d647284da38d2e1e5a600c3411bdd2786089811502ba069a3cac7950006042c3ef8a288f2b042c00187950fbe297c1ed833f1bde284c709833f07b637bc5098b5707462a0a427c35d0f2d1e5616f8503109e1e544e1898914da17141ed839b067e1f044a5894912a2220c43c880119860c246d1837506ee369c1fc81d3023a048416780cd104621743f48dc104b50c9631a878f0d060c943c3484f8a06150c1ed8795198a1f042e08e750f82172c5b887bf13ee270c2a182df068a0e6c6d38e79113e227444188791c0a0c2472483748f2b042c3ef80028823135424542879d0615a2085c00302161e6c3f341bb8e021982085c1bb1296220c5ba810b14f2287c53b83470f1a1a2c349869114e229cc316871313c1042e0dd810b0822289c19f810b000606ec2088a5d13e626fc4c28a95144e252443d894b11060b7c6c787951cd229ac27b857510fa155c2ac861908e2048408f828716ae2a3c54087090dce1b84490875d0cc51e560dd810b08222974513854318011046208853714bd10464a58b750f2a0d1c29b8dd0821706ec281810b0b8a1044735410b8376042c2088a27152a29ac6d78e8b15120cfc4f989bf0a062544400894910f2252c627888305be368c1ed839b1bfa37741bb837507f2330c1848071023a04840e9822b0442033460d884e9d17289c4a5888307360cfc5ab8cc31502074473fc6950c5a1c4c3314e5d951e18745404daf92a220046d3c3db10570e6c6a34411821606ec4a58b75082228a41a3878d0d161a4c3488a831b5e2a2a208c1bb021614f42818411143a2544400894910f2252c44182df1ada0f6c1cd8c0306ee0dd41fc830904f6047409082a105a603344158872882306ec4a58b750a7a0d1c3c6868b0d261a442084bcb81d62c4a208c94b16ea25444008883000610441ed8da688233974316843b1795042e0dd894b16ea10445148a95068e042a208c5430a0606ec2088e6b944e331619f8d8c88230da429e841113fe168c29080d301ba147466289730bca03e429884151cfe0102208c5430a060d1c6c641bb882239ac53c8a1f1a92170473785c11d16298c2e785cd14ee0d1c4bb89e312ea26bc5578a730d221e34493892d037629d4295852f088e03f46a68e8f85ea3a3631e87869d1704042d18e898ad63a1e73d85209d0b0bd45754e6b9cd63522741c1850add3a0640788469cff33ac17a856f0f0e18f46644e7d842a0cca73dc157015e038a735c4110b8217147358a9514d6168c2b5811907b6210473cc2df0736351c1bb8e7790f22272735c53d0b8210447358e7592e6284a735c5c50b8239ac739c97313fd39ae2e083471ce61e3434883db1cd62abc5334e6b85be0da42d18e6b198a15ac2b4851d0a4221fc08c84a702ae222c1bb8a9b073201645c087b49ce7170416f8369124e22047358e7192e6281a735c5a3198a1474290856b0ad202e40ab80af026e105c2538309010601d41cc848b0e1e1ed2690c2df1a41) (ReplayFast.packedGroup 6 0xfcc0d480871c5a34f457b4ef9864600b4017835706393bde3cf8cd996b222724e2c201067525be66c896f0a6e25dc35589c49deb0b8c43e4ef38646003c3e787d11c5a1d140c4821d06750a8e15782a2835b06d40d6830685470a8c1fc4e658c5e3992065c5190a76032a778c1330ad53bbe29c88d69d87235c29d8ec29ddb15fc3d04eeb8fbe2e2a6d0c3ad1b413ba61d6830704f709ec1fc4ee78b123202772c58917f13b8e35086829dc309ac1cb4edf898e19ba76ec26b0dd13b6e13583ed072d3b661d883f89daf21ac1694ed58f822dc42e84ed38fca2dfa768c9770d6a2712766cde70f3d3b2e39588148fd7093c3f54df18dee37c4762c49f0f393afe04f81229bfb17143e0855907aa04641c84de5801e00340088ec299a314f446b4c83880e11f24b5cc8307211d5e1ec8dfc87070f8c692414987fe05241fc4327870609ba191c011001e0034191832712321f8c3ab89768eb7077c1d68306864f0044007800d1d86334419389311002249459c892710f22d644b5875b131e0044007800d05ba3b344ac895300420f6c1d08c9516ce399c5b8837706ea0fec0a585910fde3792668c327124a2ce43ad898f0022003c00687c107b63b32193c75712ee25ac008800f001a0c9c486878d0d16271627a8ed092d70044007800d064e24341a18ebe8eaf0044007800d0ead258e13586e28eb70c8c006800f00221f744bb8757864e243429b8ec286473b143ab875b131e0c8c3e7475b8eae0044007800d0f0a25640188021005e2714493892d124a2d6440b8adf16721d6c4b1897b0cca199c35686950dd61c0438988c711aa260c48c8c1b0c461c94365879f0f3a0ecc3de820518421efc1da84991cf9258e76289c5124e2204008800f001a0c9c48682eb05e6236c4b58cd9125625bc4b1853b06b2257a3adc011001e0034193890d0f0a1d6a4e2c7571d8a0cf4008800f001a0c9c48687850f1a1d6e34589c512f61a3476547579d8a0cf4008800f001a0c9c4868031005a1d5c3c6868b1da2148c4b7853709ea25da3abc011001e00343ab898f0e46249459c8c951d991d5e3918ec5067a0044007800d064e24343c28031005e1cf43a287430e6e235404389830c461d5c333897b0d1a1e344968adf0cde11042f88cd10fa11d5e3ab875b1da300c4015846e9d8b0044007800d1d8a3b0a767c4f508dd3b3617988c49d9736d44bf4c2f8d260774617878c9d93062c0c283929d8f17845744ec58022003c0068327121a14ec5e7895e9d87336400f4e2d8e8a1d0c0434327864e3afa30fc61f0c421fa2193c011001e00341938c6112310c9e35a8326979f00b40158e2c864f2f3c3c289c512f633644b78031005611bc3c88797064e031c1ae895e864f33644b782dd0022003c006835b118e07741858883127a0bcc193896b0a5e3204302858912ed3b0608b811302f6069a75fc2eb12cd3af60648ebb884e109455d4eb9909224da646c4d70add1c360ef8c8c8e171c3438580669d6f037c18d4eb580c601843904eb38d6a11ba758c3c70792019a5eac7b10f5e198c0b28bd49d5f1c043b84ead89ea11b2755c1dd14553aa61c8828d072d3a9e15481b304b13a960fa86629d470ec419f81dd1d353a8630c8e9f9c9a193274ec78701620be40204e9b91e6220c74cc64f1d2f1dfc1834e9587d60e3a749c49700853a4631082e110cd2ae60eb8ab8994f08046534ddb8c6a376a745c3b70df21e7a741c62105c221f2740c357066539f601c87ef1ce939e62f787510fa939d62638175155539b605e82e3061139ae022846a9aa31e146a84e698d261e3272dc015002e00f272cc5cd1769207e1a3881e9ca71cd43414e5196b222047294e4d8842147259ecb3d1c89392e21e8c8a9c9317343de4e4388420272720c7e30f5d38fe29d8a0a9c6f13dc2ac4e33815a038a711c9270f19387e3f187b29c2b09dc1ba4ae395c60c2213bc1af04ee096a0d8c1b103c537960b982ad1555377e31288669bbb048408e80cc97ef0d045fb4dc38b3214826d8c5df0bb637e26d7c033006e26cc0ee822e96bf1c745af4a9b9c1207744f347ad9536025404c87ad0c2d363e2d685209aeb187442440ab89ee0b7c060812101552a6e04a80990c29262e3168e6c868b36543e042238b5a3882001c003068a28fc50b8a33131635d46c785c10b8a172c2e48a3107b6274c4cf82230f7e14ac2278a370e4a1cc451c8aab1536250c40082271c2a280254dc9d312ca0da45b38d8d0ae616342c485690ad61fbc517848304e62a6c2904d8f87b628cc50b82230f810c962fe83fa844f0d2c714422392922d645b38589145e16342b983a10f3e36344a888011296313c47983db13a625947108a350a3a304437c842114721fbc1138325146e1a3c30d8e450ce2088411183f8864b1cd4192422787b6274c4cf8723064a28dc39787311c8a2aac0ca83fb044e0ff2192c325126536362c783ab0f41360e17a8e7c9aeb262c3cd87e70005262e1a28003147a1f7c4c54c318ae630c2691c2e706ed31d61a5819b07fd262e1a28a3d146628ec4c58537145d31b631382030ce1262e1a28a3b142e262c51a8693068a28fc5198a171ac217042e28a310b4615ac2808c4992e639ea4c5c345147e285c4c58002965739ec292498b947628cc71085a30f5228c46ba85c51ac122161ed898a868b))) (q (ReplayFast.packedGroup 6 0x2bd609a83948daf3cb44fa8099012a1b5c30789e50a7a25cc4e64abd8dda193a36bc6d71e42026404b807700f22af44f4862d0d563cf479b4abd957a279436b89f11e5a27d43cd805900b61904376872115ea3cfc79689f51e4227f42e088ef11ea2ce449687c10a6e1e341ea89dd0a7a0cf469989cc957b1b5c4f88f2d13ea3c844fe85c10f3601dc03a805900f2016c2e987ad11762af471089e90e421bb46578af50f1a2b947504af59e5a27d404c809701261a2c346877508da19ec4f64abd9e5a27d44f889dd09ee15fc3c2853b139a2db457a8abd13da1c943de894916b21e845b383991e0a27625b6c9f10f361e1404a809300ee01d402c805700f2006413880f3022203445898d1312760f4c4f6839517fe362236bcf2d13ea3c844fe85c10f0a0264049807700b618d4317863d0c7627b44f488b70d1a1b5c5b68f2f08d211bc29486b9188208743c6892516723c625b6c7ad1e4227f479689f50b821e6c02c80570a4232bc05780d90f1a0f4c4928c6b16d91b5e790863b0c7a22dc04c809713ca357479a851d0a4202bc056856f0a621b5c36d845b0ee93cd67968cad13e93c8679689f50f363c843758f3513da3cf44f4868d1e3e279479c879d127a23cc79fcea119593cf604c80930d5619642374f3580b2016c31a862d0e413c8679a8f1f13ca3c847968c669e7723042724f3980ee01d403c85e70bba22ec2bc89e49e6b17744f2807500ee01e42f388bb0af21064210805b1e6a1a2c32b89e91e5e116c34f85210a6202b445b863d13e21bb47928ce09e6b026404b87750f8e1dea798c399061d3cb662d8f2d13ba14745bf8099012e01dc03c87d91e6227a4316862f0cae196479b4f3196fe1f944f287d913fa1f7c4fc8c5b1e5a277429086b50f2e0cf47988af513223cd2798c05b18b63cb44ee851d0832190435a8797067a2dfc3f289e50fb227f43ef89f90a42026404b807700b201e47988f35116e18f43908f378eaa1dd279ac9f900ee01d402c805700f202bc06980d9139a24ec1e9819b07622ac46358f3399b20fea798c099012e01d403c86eb0dda1dd44f886db0c7a22dc05780ad0ade17cc2974f2d8132024c02d85031e5a3acc797c419087d3cb6317862d16fe026404b809300ee01e43ec86a90eaa1dd432c8eb29e5704d42b74f2998b21efa63ec099012e1bac3768c7c9e4f1cdc4f84f2591ea24fc3ce4f2399c627f2790c51d13b93c7e3ee87ac9e3b0254049835502293c6e3f982e89e330cec1ea87c09e2f037c2904d058782341278ac33700be0cd2789c01b01c93c4673b83749e1f09b43734f07863a0c640b08f069e1b0bb418c8f0b877a0efc0334f0985de18cc18e83190cc619940b084b31e0f0a6c033436186c20d8c01d4f05871e0e541ea81190f8a38dc781c869129d3c0631986669da312d40b280669b9713f46e54ec3889e2c4c6da8687136203cc31c803e9d630adc3ba4e9d9c7216cc120897b1cb70f0c3d84e398f661ebc1e2897a9c231c3c1e487b29c1f23cc4418e970ca1381e35082110d0537e66fc85f70f4137e64a188011c21379617782f1064536c63df8b7102d60a9c55546558052009c32a495d92ba272c4084d9980aa244437d4d658c863a5a646cc8d0ad500360068eb09ac700346d84d57801a396a5afc00d16bd1c2e006870a9aab00346cc4bd5801a2f526a6c00d1d3934ce0068e3899d300347074bcf801a37e25d5c00d1aad2e060068d6280fb003403e4b05801a355203dc00d00f500f6006803c80ff003403f403f801a00fa020c00d008125560068954959f00346b245b1801a16c2566c00d175509060068240959700345654ab9801a34ca4bfc00d19d125ee0068b8092ef00345674967801a2c12033c00d00cd1c3e006870e92bf00345664607894e1222193c28d064d14ce0ac8136864700346a6422d851609ba018c01f0a6e244a017c427084a2ae2010c61b00560084016802e80432c2c48f8020805f36dc555822d04fe1fba016c2051c0e19c2015c1db0043075455d401183ae0b84185400f81fe0cd2006c011001e0034010896700560d5c1aa8ec3121900ae191802180420cf4008800f001a2f3c1a088d6804300c4016802b0022003c0068de51da2243429d853712be25dc07c8111004225fc22785330c0e11a2010c02f12f60044007800d1da224346f2853b12be2f3c1ac88c70d2607743c689271706008428a8e449da33794768853912be0d745e74d8b9b162c3a3a5c6350e96258a77fc7470f9d3bf63eb87ce9df71a845cd47e18fc21e4277cc3ad03be0c3a010c02f12f607745c1888117de3914187830b050a0ebc0104ef3832e031440d495987360b7c48d4953876a16143d04021805e25ec4ac8021094210944a98bfa9c5b173c3e04d3d81fe0cea4e0c3b901860c3a191c32312cd263e39287be930f0b2c3ba495392a6008417182e10fd1260e1ef8ac086470c8c4e0496f8ad2137c370416b82d605b43e047eb866214d23c9c7d50eba1f42043c0f9170901760d28614805f00c4017896f130e01743898cd480bf0b0c10e405d810e263c006800f002224644b789871df2236c191805f00ba00c40178cd50d520f4c37587010cca2f9c55889830c32235449f89370e4a242459c8c950d9a1efc3f588c4810f25bc4c3805f006200bc3ec86a90f262f9c1ad8ef307e2) (q (ReplayFast.packedGroup 6 0x6e613c81b893d318c46c349e5857a385a193c1cb064d08b60df822c899f11ac267846e93bb2f944e6c0570026005c00a89548daf062419d4093944e084c544407580ae2e3a02cc015179d015e02c89e90d56015c02c89e9164a024a02bc9f500ea1bac36b89dd17e2273402b89e518c6319a36bc05913d21b5c5d149f987aa1efa4fac9f900b232624bfc01903de25fa4ecc2f90f0d275617180cc93a30bcc1f58332916f0bac07c8355066d038e00c80e290070bac4bf8cad00323c52049c9d513b901d603a89dd00ae27940498c668ffb0e9c766409786c61e5a049c05713ca01d44ee8c63195101d602c89e900ea32944fa407580ae279403a8802811317245da407580ea0d6402c89e90ffa01d404981e9116e034c044409380ea0d6403a805913d2025c04986ad049924ee06f835f06391ff602c89e9086a310208bc5730a3901e61d3879e80ef0d943cb407593a201d408b87fd13e901d64e8811713ea1b5c3c3807700ea01e417982eb13b224ec1a383a71a6e1e324fec6950d05045e02c8ca513d101666388058812b106c6a84089812a024c08b405980b227f458087d7011127b60df81fa811327d45ff89cd18b6022204cc0df0a4902264fc809915421bb403b807500f224ec58089f506861d745ff89cd0dae36d404489ec963709b4371409981322a8655089f517fe273403b807500f232ec4938b5918b62ac449d409980b227f404c80970dd61bb4793877495432a844fa4b0193ea01644fe8b1b0d162c045f44b1b93ea2ffc4e68b1b18fa316e02b89e50a6e316c78b89dc98fb27e463e807700ea01e449d8cbb1a27249c5ac8ab0996b0ec47518caf927a1e7a58dcb1b13e932861058332981f0d7c06f8d2696ab2e0c4408e9896372d544f6805913fa1a7c58d4b5598b6015c4f286d700ee01d403c866b0a6e27745aa87b317d61e1c29088f707320b7460780b9168a24ec1a1830898fb016463e89fc97ff015c4f28bff18e301647914c5d83360ec460ec3fb08020a941694b55983a01644fe87d718b61ebc37589ed0c3602640498b5508de27d42108ca10c99307662d805913fa1f5c3d786eb13da186c3458e9e97d301644fe86410132025c3bc873717d12fc602b853913c92fae216851c91131cf44444b2d8e621efc15788c893ab27d402b8c7092af2e0c32648f98036038a404c7fb0f7d09f62c4879c80b3016462d805713ca1b5c6b7853913ba14742168b2c80b3016402b89e513ea09f44f687250a7a273447c808981f202223d6c27f050a1002044c68d1976249c4408b830c360254049808900ee01d44ab80790222045478e80b906b224ec77c89d103ba30bc722830f09420ebc1d88dc684fb27d402b89e50a7a37144e641ff84fa0b4a02cc8090d16190402c89d5154227d45f589ed0d1e27441ad8c1d0f5a07fa5f5caa118ba27d2550c68b0dae1a4c34689d1154227b24eac68b012e024c4c889f50d261a344e889ed06a62fc24c8c68b1765232630d8670901320244fa899113da186c6b788c91296254462788010ce208044ea86d71965275602b89e50f7201dc03a89d907ea369c4ea89ad85d63a02404c6d71011264636b899113a22fac4fa88099976249459c8808932323244a5894916ea2d644a289f5135a27e44c88ab113aa325e1ab893293231a744c84c8f8dda1874608864f0732074418c4c6b837a07ea4d6c8c912962dd44a28eeb13e925161a68e6891931b5c404cc95196627623d6c097012609340de824a80b71c0c3d740578f5a323c47c805713ba202404a80990c1e3c7c4fe8e2113d2170402d84410a52113c4f68ca1187e1e341008925167235243e089d907aa32d202dc7ad00ae2774404809900f226b471089e9195e27e436b809300b611a44da846d0842122434589450eca1d743c689271706193437688c8989b052c1fd480980ae27742cc880898970ed45dec5930f41015e78f89fd195e31342818099012a024c02c805718b6183c2e08c4b177a1f0407c835502220f4c6898c6a977b32bc4fc8c4d1d4227d462d807500ee01e44d688bb0afe312c47c894b12922dd45ac8bbd0f1a2fe44f68691192d312e28180950126045c6258114977b026404988f90f1a1a2c5de4d71866a35c419c4f19818e0c3a782c94b0f79313662689f51d431f943d64d5d87421e7a699c4870ad12a7e34d8a9e935b026404a85d30c1d1b5e36b89f9135a2794657c7e30f5932b618e80ad12fd31c629b89e497ff14f44fa49ad9e5a27d44d68cac93e309fc1fc49ad98b6310420c8521135a18f445b80ad13e214c211dc33b04760cd24f8cbff13d201e403b807518b614846208419135a18f445b80d91276186479689f50c6a27b4346842101a627341a4878d124e2e0c32881dd13a201640ff80970126110422d8c3f0402091a4d6c9f1135a2ffc4f48f2d13ea0264049846d089e27b4346844118e22b7c4968cba98e32ffc4f48f2d13ea1a3436b89f90c32026404b8c210cde27f439187d70ef126b662d852118823cb44fa868b08b614c429580ad0d7227444d688f5125a1e341a3835118e227524d6cc4108422ffc4f486d713f2316c30c807500f2193432886eb03ba1ebc3da8ac313aa1f8c2f983c11359310662d851c97ff18b431786d713f21aac04c809700ee01e438987750ef61f5c3aa4b6d83260fea36bcc5b0dad) (ReplayFast.packedGroup 6 0x2e4a7f3ca9d01be148425885b1001a07c41904fe58a5614bc22b889781ee36821f2c89707c93f8e316869b0d0535e608e8d789f4f113c7d34fe182b204ea7d1c5f11f453b0e34f8ec29fbf1f5c7c64fdd81e602da7d1c5ef00b13d7607883669ad30bdc17a832298cf18b434c8f4a98cb061417983971a6a0a3413846778be217bc33b87cb0f8e2c74633878513992c762f885ef0cfe086c58e878505ea3f3c3444b1d84360cec7e48529042d19fe17b801304363d1a33bc6770bde17c433f80fd05ee004c1f88f5c8cff19dc2f785f10e7a1f3c1f88b1d1aae2b3c4e646778cfe19dc632467f80323ef433f83f107e63eda33fcfbd05ee1f5433f8f468cef19dc3ea8fa3186a3f3c29a467787e20fcc3e48b1d1f6e19dc03f86371ad20cc434446779aae19da7edc2f500f53f6607c852d1a5a1f341f98af89faf0e5c15e833a9dfb1d1477e4fd5841e0cea7e9c20f06712ace3538449156535a600b84511ad13f4607a83389dc71cf47714fcf88aa01027d1c0ff1f453f2669e833b1e8e3e8c7d68fc9007934f61f98d3c9f9b0ec41fd4fcb98fa1a1254fc62d153d3f2622a86889f8f2c4c7e2c0fd1f593f0e55784d113693e1615c87769c3f1ebc7c28e1e9f83004c00b88ec9f7f137c0c582c700293ef607e85349f77212c4064fb98be203fc33f85349f6f115422b801300812c7610c8639002a1d4458e46779ee2273433b853499d3086c67485349f130e845688f8911393ed66d083f118fa1f527d9c2eb06a6354a7d8c0671f5f10f428e4fad8c7218dc01e4fab96b2343a7d4c683043627727d3c6a70d0d3e967a685209f471d443a98da09ad335a429a4fa1889614b27cfc3eb0fa93e7639d82d70ee92e465c885fe9f370bc417788ec9d971cb47654f9984260cda7cbc56b0ad204b424180669c1b0ec444f893d12963b641fd8ab117f209fc6d8814b1c192e1e5c383069f2b0d741ad803a9a630f0c6984f938d763e461ad87969e0f0d4c1758f069f1f0d3c5074f8d97e63e147c5c7b10f5e16d40064cb18e4a32c460d4f8996b22cca7c3c7b30f5e3e1638c800c96c724ac30d8b628edb09a400a46118c1e1db43084f83872a060c09c4f818f6a3dfe1e283c300cd3df63d987af078a2d7a7bdc47315813a763f18e9c95f7187460886ed15f524563df8b71122927c614289f084f70a0413d4f798272019c0c183c304c20e3a7bbcf770c7618f44634f778dc21b9c16087391c613b467688a210d2229f2768c68d0d26288a02bc0571da10d8602b83609e0f015c7834f0d80ae3c3274ec0571d3938e602b8e389e13015c784400d80ae00326b1c0571ac5355e02b8d5696bf015c5af470b80ae1c2a6aac0571aa92f5602b8bd499d3015c6744bab80ae2eaa5c0c05717012c1602b8b04802b015c00a401380ae004a00bc057002d35a602b8d688b63015c2d84acd80ae2b32120c05704812b2e02b8aca9573015c55c4cc780ae331a5f9c05717e525ee02b897a92ef015c4bb496780ae259a01dc05700752be602b8af880cf015c033470f80ae1c3a4afc05712bd3dd634681df16160a141834f738d3e1cfc22686869ee3015c02c8013002e005402086869edf186c346864c98a30d646284f6d8e061b927b5c0570b4a16840334f6981be3d9e0af8520957b187455e4f6586b23692736c3411cd93d8e3ee8d2c9ec30a6418f486380ae005c4314f5f80ae3d7c2f885ef00253d7e02b85f10bde00546b4890c9ebb1f3c63e833a9eb7015c0fa8ea50cca12cc7834f0b80ae3c2a7acc2971eaf05941e84845904a21127aac589197d3d4e02b870f0dc538c602b80171c6132a602b83370d0a32a43414f5189b215c459a85691e9f056c6e44d35831634d2666cccd1c893d3602b85ab0b5e019a137c6e10dca18f415f826e9c23015c70887ae9e97015c21d8e210cc219944cc84b50532019a7a4c4d50836122258fc6a7163d3d1e07e833a9e8b07a46ac4f438ea61f526e4c1811b913cfe0c58f3e9e8315fc3ce4f3f830615aa79ec12d07293ce63468a369e6f176c79ac44b0a553cb63928a3899331ae464c4ebf8aba155c0b98ebe9e4f1ae43bd4f2385aa1dda790c0fb00f53c7e0c380b69e3b0a240d44f0f814e048a775cc95179a3572751c21b0d053a8643e8e9f92921f1263ccc79197d3a6614b838e9d2b2fec42e82589d273574740cbcd1a9139d659c88770f821ef42ab82b3098a2452665c61d1995392e254848a9c8f3ae43ce4e17948e077450c4e0780c216fa6e4c0b3026d36de02b87d119521f326d0c0570026355a68ecd1d14aa15fc5314d87879e15c42b4815b096216fa6b7c0f70a5d354e1078332808f069c023815d008a044a6a8c16107a534de1ad8397038a0872670c3f119c11d362f7874d0f9933863a787ce997711ac23684ad087d32a60c38af8994b10842354c99808a092a63ec2c500b131c607f852e80b3015c02c4c6780ae17c46b480150026318e01f803d0675042e17e810a98b71af4670470d8de21c324cac2f71329310602b815700cd00ae013802a805f009c017410b8f72042a617c0371b6d30861a38c2e97ff25f46e44959867e25625f8c33f1b412fa638a8e4a923f1a3c48f4be589be354a5e7c62318412e3e3478e46964b1d047034b01807239d210bc639042d2a8631e8f0e93eb101c749416f85e63a52052c16f0149))))) (q (q (q (ReplayFast.packedGroup 6 0x42ee0018a4d148e286470b8a491ada42cc3c648c58d72231285cd0af0a4142ae1438483010242dc2b581890bb202dc8559014a16f04a409890ab00cd3d7619d83331eba00f2462d0a308b6231485850b59ada2cea859cae51c8942c6298878701fa18f401e50af8ad242a42b750ab9c0201ea462c2eb05ea0bdc46d8919118e234c46283a1103e2432851d0a32126256c22d90aaa15b3ffc54b50aba12642947fc85012153061482a50a5a1264292853c8f5067a0c846b650a3a04a419405a868b08b61a7c35c85c10842429c85490a3175142a62f285e90a6226546d08d830645428e19e88f591ea1e34493892517062ce43de901b2146425a853c421203b407454b50a5887e0f3c2b780631b9214c2851c72518b62a2a850ca77142214e452e4ce5950a2a4c54c8ce5155232fa4adc56912b60f3a84fca471496385c30e8650a13b0f6c523509b87b6293a84cc72519292ea652683db1751425e1ed8a4aa12b077451e50938b460b6a09bc013026d256e2b4895b01063322848ca5b211f14dc53a4ce7a0e61e8465f8ce6816b1ad405a508985da4222846c2650dcd0cbe29b8a1e816b0cbc05a908b883232ca797c18b1e5d421e3c3908385f60be419140b5816a119422d90652106168c2cc832f0fce3e14843508985f207f2843c3e90a56179482ec01520b942162f3907115f21f32256c2ed0959420e05a90818d560b6a1c6c38d0ae141fe0c38da0a0fb167c033507b863e0c641aa80e4a0f3058c0b2831ea0ef0d4c82f432f8d560cba83ac35520bd41ce5b38a46a0e3179c295432f8d6a40940c580b5065e166423285a320ca0fd43f38f85858e3e12832c5e720493cbe0418183199215c2197c0b50962116c7978787065e14c22b6c761053912b6785831e816b3cfc05a856d095a41722b6c3e70ad902d62b680b5095a40d66998ad71a8300f4020852c97cb1b941c6856e8adb1aac2b646579a82004a2b6c4ad016a15b479f895b0cae12b479f905c954f010481a495b9a7e15aa32bc4ad016a15b41638aa700fa116c32b85208adb0f3c2b6838b12b615a45f284df1e5e0194137495b879e256c2b7438b858e097c13740b5871610ec1c586a901690ae662c898e816b12b41c5865d016a0ae483290690ba6179400b8013006300c4486506995ae41842b442b9810a0afc15c8cc91e5615bc03e8381025a10cc83450138026135c7954657815a14c2228c52f08a214aa05ad0650716195c05a83f5010a332480987b50ade05646e78136a0df35b43c6506d949a28ec16f8376a0d30a74033501387161aa405a906920ca0fd415c82c70ba61194809506b85d632b419b5069a0ca02d41fa8085199215a2833cc59179d02d62f380b4a0cb020c664856ca0c70b7c1cd83769653000c5284ab5965225a205ac38b0cae12b43c3856b0ad202d4830438b956a12b47fc813507161e1c20c8322a0c3332420b807e9cef0ddc73b8884a0bf0bac18e4e179c2e28b2796cf2d146d41762f2905b802e004c19150598a5e410e2958da108a303f42288040a05740ac6a4501f95221c94545500b86be0c6a55acab51ff2060c69fd0550a412ad669f83cf20862ad2718c9490f812ad680f86b5156a0f3c2b683d508421a2c80585c10bca004c43186b911ea0d347184ab5879e15b422d8ab5206b368459a501f9a7e0f3c256856f026a0e2c03e84190f0d23d647a8ce50f82252c5ba878d203d34fe81a83cf0ada416469f895aa0b30f3c2b7495b802e004c4ad843ea0af14cc3da5035879e15bc81a845b0a6237240ac87b4a06b0f3c81a8568a0ab02bc818503585720b1c23287770d6a1f2c81a50538a72280a828ca5f0a6e29e2672cce51531413e5278a3d125628a2826ca57209714dc538504980c601941e85047876228d2810c1eb053912b625690211e7e41161f38014895b408479f84ad0029410629e8a14a057365411344ad895a18f481c44ad810212b400c902b1ff112b635584ac9353099c0e744ad9352408400e843f079e12b42b486b50316005415c83ed2082410e3da83810add41067df9034a03b2a64542901d207f251451549a98d5626a281eca41207714ec5015039858e0afc3715037948214dc52249a9803a10fc1e7856d00c626a27ffcfff14c12ea65d48a96a06b1ddc2e987e691eb23bc47a8b39125a1f043c68a968adb062c0c1856c935300644d4503387e60fc400a503182ae04da817c003149d40b654c8a9119622a2a815c13702ae14825ddc2df1775039e089811502ba039a814c6230ce1409e52d862314b1409622d852aa01b403452b50238ca2316c51c81dd144940862f28f34a03f2a3c5408ccb15292ea65478a8115122a544c78ba918b540765728ce49c7738ec547501b94fe1c9453e50198fba183280bca97200340045305011a0222a6280ac1a920271f9c3bb5011952e28ac5428cf5184228fa807c6390f0d333e6678a7f0c4629f2806c58914e1402e1e78568a0130f140334f3d85da1b8c3828ab91e163cf2803c18703020e5a802ca8b0afe299a801c1dd067e08ba59bc68d11922cdc3c650018a6e29ea7ffc5370ba629ea7fec2051ff71ca43384fc1802a3f027fccc8d199215ba7fbcc8d0ade33242924ff58e721cec6d04ff38eee1dc415a82890d5a06a27f8c6ad1eb53fbe17388489fdb1d1c3ea4feb8f0a0c727f4c6350e8e) (ReplayFast.packedGroup 6 0x2afc48650a7874e0b7c1ba509f832e2b0284ac08713fd422e2208cfea113205c365507d8b1229ea83dcf6b0ad541161f49044a0cb0be41cb82c90266005257ac2fb15e9415e81c818b1e092f465e887bea04b3dac2925013888e107a7ded0bf0a453dde2b984710ad13cae09a8ad71d520e442b88f6b1c36059425485be9e473dac28e4f058026218a74cce1b1f2d258e39d89629c37166c83e4e079d3207e26acc4850e721b82577cfbd15dd33ae7548f6a99cb00c4665c5990a3931a60328e0698c741e483d4aef900614d247ac8ff14ed23166b6906f124a2dd459c87bf1e5a23144c789eb136e25f47068a8a918b27bc4dd89811c1a2a42401c6310c6600f22f5ca89179e2a3a299c017026615c2232c3b114750c865fc8a38806300c481240b5851a1b9a018c6b518c6119405a80310ac60c844bb88c5175217ac2ce8ccb08321704210868b19d61a7c35c8803152e326c29948038b823ffc667842121f643e446a894b11e62dd4328878d03a20cf440145eb87862bba232c031064225dc46285eb0bda1f5c23280170e8a3c8a190c0310962332c2e985bf02ca058c0308c63118a00742b185c10ae602d4210868b0bce33ac672869f0d7207ec63490bb064223d2675c42f1189332e21688c498c7231420c80310ac242945d448c5806202d446284b118c61aac21f4c638ac63dac6318ea905f60c8a631c2f904c20e5a5d4c5e50bd2005a4d4c2ed0f0d25be52f8e1b14f114ce46a8003129623cc84f40318d6a00c420b85330ad1159e84e8ccb213514ce01884170036159c299856f050e415a299c5e70062159c20b8419070a10bc2b7801b19d601841438533215e170400e84210d161a7c35c896f03f6429c5d4496f94a22a641d089a891ab436c3de48c7945e077450d456d841e0b222b3d08b00610f3e26884df0eed0e16143896f214a005a19cc7d919b900c635a86b9079e02d44628339070a159c355869f00621a2c232856c8acf2a842b388d28adb15b43c286df1e56318a36fc7850ace1b7a2b6c42111aa129c7bf856d11aa159c179839704ca09ac36e806702c2231c8559012879f0ce446280b51a121ae41e74d0985f234221e7c8c5016a0f3c3c2839111af04d419143cf8d3e1aac22d838506722314018868b08420f3c2b6c56d118d0f3e2e088d7079e430429048d79e560a1c3708f77121a236c4768723212923562b783870dcd234e17c88d68adb17b417d81351db6404a1c2c6b90d5600c419c88c51f2e09942b581330ad2121434f80b508421a2c1c2838f177242242b6438595ae0e1414b88c70c7a2e046ac8014918f243446d88d311aa231c83781dd2165238e5c18e4486731ae419c88c511c6341c2b7812d0d3e419435580310d161ed42e0842107320f0c0338437215a43ec51d8a8f144e2a047828a88a1f741bc4938b83199e42d487c8f2d0ca20774808ca230e4a289219cc6b9067126a65428a9321fa2a6219cd0650d5600c446288e31a0e0a1c34f833905f202d43459011071e071c49081cd1351404666790110b8210841cc90f921f62a3c87e8a9491c74194462833905f202d42b4856b11c611948498133025a09841c783c305261ddc3f3860f12e6069287dd06f124e2e0c66790f920464064328506994c236ee29d8a14935317944d448e38ad215ac253812d00cd0ce634f88c5016a1a2c83485c11a0e3cac48688d511c60ce42f38dbb11d90ce601e803f067a0ce2863c2fb0f0d42561a38b3aa103136c26f86889e0b077419f87251c1e3c1280cd0951451343640b86cc91af09b41cb4031918a02d4176803111ae12c428d8f6b1e16343425648d78d6a235a668c43d0959235e4628031016a3c5c29080e101b2235c21b82ed1e16019c1c78261121a334448948d78062231405a869f0a4203640708f1705da1a2c23284370d7240647858067071e0994130890d11c641a446b88d5118e23b42e083511b7500c684080308cbb24b456f8bce80631ad434f86ab118a2ebc05a865d1e560bb4210868b218e1ae40188aa120ca15a414385c10bca0054133838f0732407487c90fb20c243f662d8aa91821418654a8a2915161c9483050fba1222a3a87cca811442406c83050f7951e251451249a993520052863c8c5016a19748635061869a2cea80cc5d72031197617684a7079e3c2c32e838f11e212b409a8c4104ca098483050f584360cca879d0bf1e29231635a88c4a1e342bc7fc8cc921df020c82a50ed94fa288c4958a36967b077459e892aa0bf0bac1ab905f0f0e070c49a50c5a18a2a2a740ce8116cd43ae2958441179d43a65b38bcd1929439e3d083a117f228b2872c3a1076228b2871c8b71421426653990991489200e1758da5100543860a58400a1bf296486ec53714e5436e3e090970e4a435a190c33d064102ce059803ca1b3293c52285891481435e1ed8a488ebf17642b590b702f21d743af8612918b1aac462496f890a25ba86ac343147d434e17583530631434624285d50ad1433e0b88124a19b0dec1bb82ab04b5432e7dd81e0a193273410b895495c72b8c3c650c78ba615a2862c58914e5429637082c10dcd3f6e17b8fdaa14707c418c48f591ea2ea2849c4d919912316851845b118a424c02d87b50eba429421b8501001a05841e58e012181430e1d3837aa18314c485fc0ad064542f631e876d0dc5)) (q (ReplayFast.packedGroup 6 0x275c1cc838f1a120e4413281351c3634cc44c403d924a2ce44968adf165a17d430d8543112a0d3401e4c4d926220044938b59076a31343d0403d924a2ce45b889db125a2b7c8848931100217d42e085430ba2059c0b583fb0a560e641d08b850896111c52080fd007a355c1f38d08912b276c30d892d15be44243dd88949d8b2d645c186f71d8a3dba454c68b0c3624b456f9109124e2e0c5988b650d7a42cc4548a3d0042297a454c68b0c3624b456f9109220e22a2884c039006e19ca883c5430bea03bc6b6892717062cc45ba8e0d010e43de29d8a0081df186c4928b39125a2b7c59687bb02ea2324337803701dd42ce4e98347153522a64928b390d1624b456f8b2d124e2e0c5988b5916ea186c51789a7118e276c1a38df10ca222a43dd8e0c9e6317043558f30a11f16743f1805a9e63295c29d8973141539ce30c8c9a9c3f1cc46f9c3dd0f7d2ef61dc8bbc912b05d433780ef898e1742016c6ab199e00b40778a7f112a43dc4938b8318be2a745078ccb0a7a29d262fc68b0842317c0184d9b8fde13942c781990bfd27b614589ec912b296c847853b1129260e62589829b0327c448f495d8f76441a44ac973141d0eee0048203085619ca0edc4270dee1932077c02d0d561a2c0778a2314fa0eec4ae81db151622543e08c6392962dd44a2495d8d16249c4a4878d0f820cf41a883d5141a0bac6d241db92fa26dc4f58b8316b22af462d8cbf1822076c210849f02a225744a58b750f1a14441a88a59153a28324aecbfb0f7a1f041ef8eca877729f4667868b0a86214c49383bb1516257452c90dd160316743f18e1e92bb168c8878f8c912b0f5486b82eb078234145b58135025a25ec5d789770b460a2c63148538b821e341a8883f92e628321ddc6ed12fa27ac5c18b59102e2af462d8cbf18220a040ea849f02a2204402a8865117a0c8457f86d10e5a0e8412c43218986320a077c02d0d56333c345872501de0c841dd8b3b196208041a788b713fd103e3de8949102e2d644a588f318f22af462d8c1115fe127c14081510982366c64143bb939e266c2e083bb069e39ca1ddc7250f1a2cdc493892d124a2b7c59c8bcf131e131c1ee817500e6206442988b3040e103c0da887c8643333c1a6832086d72e0c5ac8c8e86431c9417e85430f1a2cdc59d8927125a24944988b6515be2ce44008bcf06d61e6c190804b00920234026808f1c1210041758c9503a20e641dd89d70632225474e835513c614f44ae4321931e05d426388170406081401b87251602206442f88b3192a103c190887c86d71e344928b39131e24b456f8bcf124e1c9459b8203040a2cec17e85c10a860dac7bb89f686d705d4263881716b200dc580881910be22cc207887d06d60c86190805304b237ca207c4c7081e10aa1b5c36906d6304484d4321911a217c41f40ef8d5628843928ccf0d160d343c6892d15be441a016c6ab199e1a2c190879b1b0227bc4dd898114fe2a1c51c8a25184207741a386eb0f1a00c449388811e62296c010c1dd068e1e344938b830ca2109461084a1125a2b7c5b2802d126220044928b39110203bc397802107be42ca010c347102a242c37e804f1eea0b8c01050b393e21bf4485890f102a20440b58ef5875e0fea077c1dd068e1e344938b830ca210944968adf16ca00b41a3878d125a2b7c636866f0ce2249459c892716761efc2638175160230bc0778ef49b031aac1908ccf0d1644245118a3714fa30840ee83470dd61bc43c68031124e22047988a59146e288c1a38a7d03ba3602798c5a30a4a1ed405c8f309b031e344928b39124e22045c1897d136e27ac889872b21661f041ef8d8101920ebc18750b38e561cb43c689311002249459c85430f7642cc0b585cb07f629cc1cc859d182d444e3c6892516722cec3df817507ba444a88ac17902aa0692889c5c10a8642cc2e48a730b3a44463f18be2a16726dc4f590b2a2131a2c884510f8eca4436018851c907f20fc003847d0d961b4c3788ea6a2173a9c3695109a0de24b456f910891531e344928b39125a2b7c59d866f0f7e2c0420288a90085441e59d9061a11619ba811c72511f625245e7908b0f79231670d860c8acf077455e43218d56333c3458543118a41bc493892d1706205c56f832113ee2a2c5418a91213628a4830901f147a306c5e7901906d20f743868c21098e2c0432886ef10be22342028ea708fa2bca190c68b0d5641bc493888116b22e0c6b68ccf0ace441c53f8a39144a0c8481183b103ba15cc210809d813a0c3a883c68b0d5641bc4968adf124e2d6488391098e4a2f3c84590b49eef205c5ac8cbf1eee2bfa087cb4709ea16645f186110eca05e40aa8031034a11a4087851e8acf1a2c355906f124a2ce4493888116b22e0c6b69109220e1c9464a86ab0d1641bc4938b591ada2e0c4409109220e23148858b5917060b74179891d19ce159c2858a40a2171a2c3558d6d20de249c5c18b59110244244968adf220e306c10088c507aa0ccc19d80f906cd44266678a7f1472289452d832120460ec40ee85178a2e0c3a883ca3714fa0ec4608510581fa111c020508f94b6174c8474f079e0e41248695103869a0d3c4ff510194921c9452550ff81b2149287dcb410c6242fa87ccc951481436e64a8a2ca17724244a640f181e200f2859c5370ba140960709024a157) (q (ReplayFast.packedGroup 6 0x7740a7830e92bb2a744a2892516721f041ea91231ac2145e28b8a4490a715cc7b587a104ca0e645dc445f805a008463185c112ba00b40108c6308be2a2c2e0803d14e6288c1a688531492435c1d08df890a700b40108c6308be2a2c3458a2310a6249c5ac88c5069a249459c8b8316ea170401e8a7312fa26dc4f5810f07aa0f741799107224237c47858a3698c71c1424184f1086e168425b445f805a00842e0845f12bb1c1c7b5907b1882148222fc031005a00842e0803d0d16117c5148a1f139e266c4b0895d0a7a41bc54e89fe92bb249c496892516b23b1456f8b39118a2cb4883445f98c6117c4a249198a7a272a28bc53d1405117e4968adf0062186c01680210b8200f4345834d08be25741a6861b125a2b7c884892717062cc4498880116ea1efc6c0872311b6145c001902f1c1a28b228bc5c1153a18442b9851691b7023404783fe8c2315ac69990ff0a4a42dc8184517925a2b7c88d861b2212249c5c18b310a2e147e6fa8a788a2f2d647628b67220e291222fc34d126220044968b65005a1aac345845f011a023c85983ff1e160bb41ea912088bf0d34345892d15be186c884892717062cc45ba810f0f764182087c031005a00842e087bf0e4605540878d3315ae3e5c70088db1c1a2462087c5c1007a1f9c7b582650dc61e14087829308be1dda0aacf0b05da1474087cf6b04ca444c372403d8b322d1c5f1861121a234cc3b2875d02aa05e4018810f034a42f428f80d30081008601686ab007a00845118a7d14b2145c84790dc8a2f296428b84f11132437228bca8b14b21a2c1a689451ac2249c4928a4917062d644408b390f820f54179912107323c2c3cf87a1146e35940ee832f8a2e1942010c03d0d5600b4197802114ae423c82551199efe2b1a737c003148d00868478e6f211e1c0c018868b0041389e30d8c21069a25144938b8311020c1c5f88e45075e12846e34021a12a008471351138aca0e52713c9451ac224945208b390f820f5471340218c362514493892d124a2e0c56f8b391662442488e8020a12b1c0c24184f10b4e12da804c003148900863e0861b0e061e6c35e8021223d3cc627884b69c4f0bcc698d1211a62402244ac00d0f690cbe01e86ab005a0cbc52b8a832096288434585f509ea22644d989e70d7a0d346b0878d1676291c493892512621cbc3988b5911022ce44008c4b0f820f541ef82f315562054449884322420e64785879f0f4228d42c886fb03b21eb418780c703390cbe01e8895143628a4197868b1436273c4cd89611c4e0d3c84a4e278f1a2cec49389250e5e1cc45ac8b39118a389c3e04895912a186c01e86ab005a1a2c4a28927125a24944978b8316b22b7c59c88eb1662442488d911d1e62297c52a88c51d8a2ed43e083df1556205445f8d9a9e631f9c4a2834d16763cc439180650e0a120c2789015a02a1ddc15a86e4912b0d342e988949e63186c4968adf2212249c5c18b31124a2ce435e87c122262e3c79848958d561a2c3c68931100224b45b2802d007a225488c51239e160bb4890c391071e04b46ab48958d16225485951198d161e344928b391a9224b456f911b0c3644244938b83166213d444c911914be29047628b8f16762ed43e0872307aa0f7c55582f30fde04fc55c80671c023aa41328135157e007a88cc68b0c361e344968adf2212249c5c18b3109ea226435e9119171e3cc46c051198d161e3427a8899222724b456f911b0c3644244938b831662249459c86bd176a1f047138f31a232008451e4e2796b23b144c1403d805a3cc401e908f21be423c7138e6f865e286a713c68b069a1e348478e6f14aa14f47134e6fa11e444c737511f8a6e447c5194e6fa11e1c0c3458537125a2b7c30d9109124e2e0c598879b0d7a00845198537223e249459c8b711cdd447e1ea83db148a0bb45d78d3112ed39be3458537125a2b7c88d861b2212249459c87bf0e4617042a185d102ce414201ec02d007a29645c290dc91331c140188898807b00b401e8a1b065e2e162e080ee918b1be41d9879e81df13d45c280ff1fea41443838765118900f62e0868b007a03bc3c683511cde14dc71340ef807a3cc401680ef06a2389c2e085371cdd4146295852f0896111c07e90bd1a8103be3f3905101de44764ed91138a6e278a077c92717062e3c762868b125a2b7c88d861b22122cc45ac85c1220e2954077845f88be14aa883c5c90b962aac3f788a98b1e0ed43d040ef924e2e0c5c78ec5125a2b7c88d861b22122cc44988801124a2ce45ac85c10a86312c29b87ef01de1efc5b88723155605b41ff83fb05960e843bb8a450dd61c1c3ce85731f2d00f679889450d563cc42e0802d1262200445482fd220e00f4889511b840a1cc4464511987aa426c1768f0b071e34241c8826503f6310418f5113a226297a6c0c9311002249c5c18d80a22f128c3265113810e22c629d8a12807b1a2c458803ca20f0d3444ac2eb011e023444a83fe9163249c762892516721a2c4968adf165a186c88485f50a8603bc3df8b710e4617440b5834d0b82059c493892d15be24c440088b09aaf099403348b197062e3c345861b22122cc45ac8c4b07fe0fec3f78bfb074222c41dd8d5b10fa20f404d8007085619cc110864f0dd614ac2258447217a010244cc7050906166c25b4895811e02341ea83db0802) (ReplayFast.packedGroup 6 0x86355802115122a04513802d0dd61d9401e87030e361c6454789770e4a043c3de894b11e62fbc51d800d0f65043e01e802d0e3625dc381876500421aac34585c11c72256c1ce403d80421aac540868b0a862a54207802104fa293454a86ab005a1bac5408a890e0e2ae43828e93027e293451385c1021e360401e8002821f17045268a950c3627cc4df89850d1629745c28a770b92172c2b2810f1afe096a13ec021152a1aac540896b00422a5401686eb144e1aac5408a890e0e2ae413e8d81147627e45f7427d8d562a245408a27152a0e3409f86eb0c3627cc4df89850d1629742f58a7704fa16242b2810f127a24dc4a087ef189e2ce447588c122362ed446145eb8ba63a621c6c12d027e1bac30d89f3137e261434585c120f6297474c8a770b92172c13e8565021e24f43f78c4f22362aaa016c0210d561a2c018802d071a23d41ce89d5151e2a245138cb1040229345408b5714762c044c1439d93aa29345138a8114ba2a2454787250c3627cc4df8985192a252c4a6895111e6220c627839d1002303449585eb18363ff451d84c704022c0453b85cb116e2aac50887ef06960e7c44248f5805a00c44ea802115120e345478725005a1a2c47a87bd1296313c2f5844114ba3a7453b8539154628424c1ca7714ba14e487148539182214a47ac5c1004229740168e9d11e90e3601680310042289c3558a81212a260c1c685a30f6a22542928a3b02c22d5c03383c314990e360108a5d0d5600b44c18031212a289c540838d149a2d5c51d8b01001a22543d88a7712ee1d747008abf0a72284255fc2eb06aa0c6c18c80d1051642aa1c6c021005a00c484a838d05e634c40c583e71e0a121439c8f6d17ca09944bb438d804200b4018909505e60e3469849d58b461472016c0210d562a043458543152a00b4207c9d5081d25ae2a1868b081e17044b5440f95122a3c39289f3130a103c3de8c590bd527e65548ab093ab1aac5408a950b821a2c4b5ca89151e1c947bb852b11f611042f5402d8d5600840168a27150228ec4c18b5712d629321c6c3e907ce3c142428739071a1b924b5c96b0bd21794782873b04d6258c1f386df0dc9260e2e0896b8a5e03fc7fa905092bb18f417c8b8091872aac272816b0bfd12de17d8f2a88bf24f4706815587ba260a016c021152a00c4513802d153a332c5088a7702aa293481585c108be148c06c89bd1a810556631912302aa1ce439d83e91e0900b601086ab150200b454443bb84020cca12dc61b04b61cc4794911a84b72aac40c88b304b5043e5c786f9021d096e42f86bd0fde04fc6c683ab0b7e24f449b856b189e222c08c83bb04b60de2016ca5d152a289c25b802d149a3a042c48a770ba603ba016ca27152a027430d868b05da00b453b85890aca230c8918065090613c44ae87230e721cec3de8f05129204cc5ac896a92bb1f9c80a48c38b1227cc4df898507aa1f044a58949129e313c5ac88eb2236312c02a87ef1186214c25c889987d20f9c7824853955613940ca85fe805b13d444c8f0b224600b42ec85d51e0a415c135863d0c762bd448644b7952a00c42e08853090613c425b857308be15c408c895d149a0f6c1d08b6721d224dc391888b0dca093c1bc495d954204d448648538b822a5404e8a5d0062186c4f989bf130a1a2c5c28a770b1217242e5845f0aca25744298a4d16ce250c40082271c15214e891885313f1257604e894b1292313c5ac911b220d214e4f989bf130a1c8c3988aab0fde04fc03385bf1c022b5c48645658dee076c087caa904f902765c78aa9118900b678582ed005a2b5c6998569121a121431e826d12c60e540998862805b386c1328abf15ea0e54486856515410086355868b005a008404e8a21021e1bac381870715722a0c6c08a35068e344c3c6410f813a1aac016802118c6043c2d1908f112a4464737410f8d5602745108a7d1366279c0108503005a1af43458a8319ca29c44298a35068e1e34493892512622d644408b39100234ac0878b3b176a1f0439883df15562ac41d88bf9104a224c2c686fb03b20b445f8830f124627522fccf6b1f2d043e355868b013a28844298a35068e1e344988801124a2ce44938b5916ea00b40108ce50006291c5388a831366279c4bc8c63021e2ac45fc83dd0bf216343d6910690a70274355802119ca00c454e89a488bf18ec2439012813b00b4010809d0b461c0c886409d805a0084631868b08be027437587070eca1d9c55c8f6b10a636044ae8a23151632d451b495d8d563604345861b12ba41bc5728c5e9b033dac598c0e10a41214e30b815d1b85027622f802d00421a2c0188ce51662288c5458d81000628dc52481dd068e1e3459d8927124a1c8c5ac888116721f041ea8853076202726c0ca7300622a746b0c53d14192cc6016802119ca00c422f86ab18c61a2c4ae49eb93720c8a4aec95d12c2266c4e78a29143e14f44ff8a9d20de35b485a8a17124e2dd439787311c1a2d6476283df118a34ac560495d8c36140c4ae800320de35b485a8927125a249449789310e5e1cc45c18b6515be2ce44758801166242cc88487c107aa22045c1861b0d7a0f7c5558815104a224c45f89eb14f2293c51e90191842391471382f309420b8c89086fd0732013c1688ef9124603324f5c88116b22e0c7628b8f0fde366c1da8a330f42)))) (q (q (ReplayFast.packedGroup 6 0xb7c1a080c70f2b1e547064ef18ef60aec3aa40e5815e055c0724eb58d1e2af274cc4b5095e1dea74ac003148139be07e8f149cc7313c875407f926e1e9203ec07b00fe01f4613497f85de25fa71ec29105260c7a713c6b50041386e1ab89bd05d6417c3c38f150c7642fa705cf2d147d37d680d8a849b37296c3928a609b1b15a47a785709a631c7c0f6866699f707dc3334cc789b2122a650c1f520ed317e1e38ad4988f0fc43ea4b8582b2019a588c3f907f60a840b48b10893f127c88b4adb946a186c51b4ad583e2434a4bbc4dd1ea124362259070912f225c297486389062b523c9c7d71709008635580208acb162452c42f1895215c2018c9770e36396a010c0210bce00843c9802118be00c41f683ef1e0a1d0c56d4031806200843eb8cca8063008401887dd198d00c662f8021006234c43ae8cfb14ba29dc3e588fe8063008466580210eba33ec018868b18be2a545408a4d074230444a1880116b243f42108a7700421f2c1ea8a95149a366c51d8a9d14222b441a586b9144d00c60108ccb0042179c62f8a8f1b1a1d9453b8a9511f6227401880210e6e317c5268a891502186c3458cfb07aa32842f58d9b1476311c4318a9d0aca3dac508890d15a2327c17880d9067a3fac0f889349b3722744158e0a9b1b293454a8b5916ce15cc8874d81868e251a665c5e719953586378891e99d7158c6754adb95b633ec29783ed1e6a3682613c137002e309a663ccc71a59317e62f8d31004135661f887ce9a6341c42f38d139b6e14ba665c793198f4214650c5e719ad317e01085e70042317c3ee897313a9317e0108765006241c4291852f0896111c3c99033217d31761f6895d00f90e1631d8487070931661f58792988f01848124c298bce1f32611c32301a204d47ee4c198fba1cdc2eb87cc976f308c4c74b01941a14ec52c49d591da281429b8a0891db14f429d8a549183398c51947a7826a01fa387c70f0f691dbe1a18a368ecf0bac4b988b71b4a17942f480748ec3358453947299c7e295a207c63d039d00f61a18a0080431ae401086ab152e103c5158a85151a186c345834d0f1a249c5c18c5f13aa00f236dccc70f5d103e35c840e8c27028c066403d807a0084856440f8d5600845158a99007a2a14546861b152e316481f834d127a249c5c1888118be103c53d8fff0a7a285454e8a3f0762077418780b90c2330645fc440f999642b21e6cd5b1fde1fa21c6c441173903be382838c807b00843558a85079a103c5288399152e00f451f881f0c2500f6010803d079a03bc00687190062147401e80211602405a207c03d0042103c01e83cd07863dfc38c80311e45103e3088e9d14f50f3601e840f004229ec1e6861117e61d943da46118ede2a5a207c7e318510f3601080ef952e168c2ce9000807b00843558a85152e2a3454c8c59127a103c1cc8c11152600f482480ef079a1e843cf85730dd634cc2b480311f36184429290ff0e461b7436d80df062e23b450a81cf069e17e61008b36807b2a641cc8c1115261d842fc8707007a1d9c3948a988ec32a641cc8c11152629843b088c10dd60a6c3d38e9920f9230654c839918222a4c699876795ae23b477885ea8ec32a641cc87298ae61e82309c6b91455103e62c893d113e223c0108a990d562a1454b898d13f61a2c5db861314a20e846ae8c110dd633d437b86f901de140c2b58119081e29ec6c68bfb101a1fbc42e882710da1ca451f90d5103e0b7c5718c5d1c7a4332394c569090615ac69980310c221d8436e852521fe310481088ec881f00c420788c081df1aac0108a9918b224f45288d5d19ea2d9c530858901de29ea309c6ab00422a14546861b18b224f45db890715322a5c4c689fb0d160da46508cf51526311c558879f147e0ecc0a882ed1a261d943b38eb51ab229842b58569026611c42558aff0da2019c394829906320c7c19e80df0f1a06944938613170629ec55e858d1a61356654c8a93150a3d543068a7a9a271aac01080310a3a344a698c1af1d29344e623868b14c21ae4288901c99432b5c69988ed04da0be46848395030604b455c85ea976f2a6454b8573188e2d9c5db8a5098b31aac0108a8518b22a5a623ca99150a328454b4bb7988e29ec5db87070bf21dba5dbcc47007a34c42f58d1311da12145db4d318266400483d826515ea0e5417c88ec9a2717ac7e088ed04d62bd2623c59f1c362ae46238265007a1ce439d8af51f8223b40998ce585f20e52650ccf50f3a24f462ccb750d7240fa623c265007a380457a88ec986f143c47d4c0d857e0e425f2c2df10912e162d18bf300b61ebc4bd8cc702b23fda12fcab90e76097a287cb831102143c43e4b81988e431a5abc39b06860fe2572ca4505be28ca55fc14b1839218e87f8abf0e721cec79f8862957f149487f80e1215e2ae42b28483090a1844486863d20ad27e617a8ca093073524516496b83ae4332010c6b90041256e3868aa91d1523d62c686f70f39230e1de81f105da0c621d4c6f907521e7a0d6c1ad040d23067b5907b0ad2120c62085248ebf3a2c5fd45eb8c7a356400a873b2179159631d8487083e30dc582440f80ca16645a38d330ebe34fa147c63b090e0a3a1cecb6714910e362418aa084fb120c0b1806684b70f541cb410f85f63cac78f8012807b18ec2438d5912c614ca016c7230f7d) (q (ReplayFast.packedGroup 6 0x256451341e585aa1ae410481e50489431e1f8821505ea0cea6a1ced120de350c49350c386b201145d44a9b93a62a6c4e7456d85ae15b2605ca451816280a85fca831c8a28a27b0c0571ec142ee5418b9f151542de1f88fd4816302c419150b589aa106c7254f0183de3c02859c5e70ad2147479a8cc8960f27d45838c82a15f112420f50ad9256289a855cd330ad215ac2418129157242da852d0cf06f5423e4e28672a0e31b941448774a09f0ad43ba501786aa0cd202cc3eb00b1093616c81f1049901661798f9f1d521d143a1813300b107b631981ed0cc50a6616c824d05321dd27e5c3f11ffd3d9e5418a3d184228a2098c1311c95350e4408b5919ce413c54142fb8c5a10d44ec878705f600fa643ca8f15021bb454a4bad9ff21472108c2110d0d2d360cc83fa95ef0bb425683bd05160e5257ac73d15ed1a961798cea82bb069c0ae8f668cff18bc7a54453a1da2922018c6a51f21007e82e803108a618dc31c8635003e04cc0c58ad6803f2bd482e84530f0a00c42f28c0d003e004c1f3867e803f18e431b801e821b18b4227846b0a621e5c086803a95eb2c5c82e4ad7810201ec17d84b681db03b400a47fb8ff61ef2229c03120ba1a744aa845301da17a400a46838dd6365a229d05d006217a434e89550d0a1a0c01f801308a62eb2341c69d12aa006c341495589b6137c34046839f9e41f225bd017072d1206302879088a70af416086828063417458b8030821f099438386e280634174018810f0c7218d4847813515ae0bc42b88c69010a12044aa42f1826a0bc456b410fa0ba1a745ed905d0d3a114c17c8031096e043c34247a780c6350a229d05d0d3a2bd439f90710d0215c422987a695eb00c425b905d0d3a1a140c38133021e15c417d807b08362d324aac5bf04e2059457a426184c20e52178c2f1190d043e4d4810e8d0b41f403a8af90d0514ce36590bb0f7d12de82e869d006212dc8478bdb212a00c425b905d0d3a255401f8fcb214a106c29985710e8204b434185bf056e12d42578774807f00fc02086849f9715a42b5813320fa106c0204955896e3f2c39a8ab912aa04b45a450a5806231a482e869d0d0a1a043a08c7d04e204cc4d48d450725425617c900e802f005c00a8d40a11f18dc31c8d409f9712dc76e874b002e00540208fcb219141f63428c7d0d0141c626c84d50d01418634184dd0d090d963f28364a0bf1354233505d9da6039a82bcab90dc9414e31186cc975b0bec5d6505183520a24149838ea01305ac1fd4f3d8cca0a643304edd98ba04cc25b88d300f53176040808318b9039e0738ccb8fb2332c3c84d9b9b3629626c3c981137627bc560491392f226cc4f38ac0803f244c00f4c0d81f20d7479e8da497530b5c107824a81cf039c074c35718ed039e0748f9301ce402474a800320a5276631989d8970330341ca4acf8c76121c5d4873b1db903a635a879700623e4c1798cb306ae3e5482880e908d62e042258447008241140e6838f159e351429485691b0e122c252846e81d30bcc318863301d141461798b1d137203a6714832301d24072818c32301e614c2812c6ed14713a3607f8da0963b0be474647679552194a231c5090611039e07c835d0f2e039c231853081cf1d9c07c835d163a039a725c5711c9615aa567cacf2043072419d446b88d6106465d501d8bca17a482e4d5385e60f9c6a942b985722f3a074c135203a03f41f380b7072205840744bdd81f22f7280ec2f312e603e41ae8da50bca411478a4f3d80ea0cda219c4330cc1379e6f387a081df0bb431e826d203a3cf439c801502660e540778f0aa03b1cec1358f3c90c7218c0334cf98e2a33e2660c2ed1e163c3418d81f701b6019a02cc0591b420bcc66050179d5209c2358c35b0d6138e635481ba8bdb17b43efc3ef0fa11aee3ef82fb026a3b6a03bc6bb00ed317624385328fbf1d3c1358c5d0c76121c37440318fbe00c471c4d3785e60cd469b833aa02b1f043de83d50e462572087c081026615ac2b884a91a8a31a42df839502c6043c80a848b003a09c280ac48704da01ea0ddc62f0375404e10089ac9fff0d647e943658d6e0d925f0c7e50d6a13d45f04fe78c5e1c0481c4d3b89ea34ea7dacbfb101a1fa442580c106120c3419f81e290171cb44054f8781fe3ed209ec01902792c7600c8b1c8ea70fc43a94f478bea042a632c18b18c93bfe1af8fe698530bdc7a349cd8e8e30a431a8eff172a1f342f889cd057e1ba481c84ab00ea3d243444f798fc62f141208f86821f04d40874e6f8d2632d26d8c08f1b6104f67bc813c999b1a3c6664b1d85ee39ba3a9c753163931960408c649ffb1a345964ff78d1e446a7fac51b21e13f0e2258fc29fdf188c7fe47fd85be1ff23b3c3550ecd097e030825e98bb1d3c62e4fdd85be430a616c63918593f662ee8fd89e8b18cc7a24bab8c7a2eaa698c6331a610c8624b83209907125c6414be98c5a2fa2303c4170c0d015e14d80569f830b7c2c48eb919013e6e046808f080138663848e189eab0f7439887c29ea3027c8664dd787b632546eb90629c5314bc882852a99b32d9c66c8e289e9f29846de8a7a9e5707d48694f0983de3c22791c4b10cc13c7e392891d12921efa782c53914890d961b287989ddf0f6c7824db7a14a08b437349139dde244a3edc52f0a561f6c6db4f058742) (ReplayFast.packedGroup 6 0x194477c830b094210943c08d42a28f111c551417d82fa05ec19d44238fda108c3f7514585da0e528a1c6e309b21b9a8a0c2ed15a6386a89fc6e30dd212ac244513d8316005278cc3b11e3144ee73d8390a10b3c2c18a90849dc30f9c77051398aea29ba89bcdcd14c531ee2e28c7aa26b169482e40d781ae0c8a672c26d19c944ce39883e10f7d44c67a486e49b7f18946df512f885a119a896ca95152e43a452650a18c6e115429585db1f6314c4830852a99773d347d849d582f6183a11cc0e10b5e1482056c44f0a6214ac0c480ad1f5a1a7c83e423793aa4282056c44f0a5614c40c4801b015a44ac34f911720fa32ec343803b047208dc7f5512b8c5a1a6483ec95520f91b5631a84ab1e921b52894c5c514a9449e7e78689224e01d2259c4b3096a1472893c18b0a551b5636a8680a24b1cd431a8db4a24304a42b7511f8afe298288dc70509e61dc288cc2130d42394a88bc7410e7e00526a7cd630a69245e2268d4e8e672aac3fc87ef122e3b143994e538c6a394a889ca950ff62a5a03dc5ef0be2113c03d8014a1a30d546d2405d9f722d3c2ee85af01fe01727edc73d1b6935de3ee85dd0fa5314602290d0953f13dc7234041888e01020a6c1d7000a0044183814d1aed17ae43b8936808f01144b980f918a205fc023403f8bd600fc1098a9f15f2061c19b84551fb5443e2f885ef00290ace3de82b30f8144363598ba297ab12c45ea50ff87e600522d9c7b30b663552878ca1d125629927c1c2ed07823e0c6824af58bba2bd22b3c6930acd43b637a83b70f3d19c63bf82e105c61fc461788190e6219c2871c55d09361e7286ec3431c19434627a86b908d936563df8d951db12d8e16f8b62a1931ad4756505b89ea11a200ac01520b52b0e3898ac2a16b01841328f52a10b42142914c1992f603846c74041808a0d7c07b80f318320102859ca610b122a627adc2eb1eb54186294818920f9404e4aa907d031214c2614c3d520251a6e3c08349061100fe54f845504261a6c31690610bd630a401f82f5186a3d1474650ab89620c7c83c851b0b710696306861502be0692393c4790e4e1b2a5aecb5d0f1902d602b81650c76199c2588417016a019a851c9df002627ea84fc5e90a5542162588520995f3a6c65750718b822aba819c0610b75408631a89a8a02f17147404f73953217145364da19ee636826afcd5f15313f8e29c8a5e9fa7291c5278c11149533d667a8a989f7b299453686ed14d11e8e1d087a29f7317743064d519d5235441c84f8b9e1610dc54e4f2fa1060e42130c2f904c13b8e85180668fc307dc033466583a20c3a240c883119a0d040808a6117ee031c3c082df061e29440e8801f14de14e453d8f93145600ec0ee8a850d5e1f8454c857f0a32108423786650902392e3198e289c0334745368a790aea297a6c6c5db1f4135663d887af078609026a1c88110fa3a0c18782e31a831fa41d78bfa8f2b0ec43ca4d3f80ae3e2a652c441194934b60068cc5886e149a645c3f907f60b3c84f4c75889617bc2954c19803a079c7848bdf002a112c65d499383ce082c1244977859e0f5c63a490d97062af40eb870d16b2187465f8c11093e0c041dc887d101a372c72a47db8c5a322a2f6c0e11c5d175e2ee87da80b329343fe8a3a8027004c60c805882831c1c4c98772802f05a40a08cc4802701642eb890d0bda004c4bb87cc802724346a180590bae34b400b80128bdb243402c85ed210a34b269ec6f30dea2032699c3eb0fa12bd669682c70f9924363ee805891ff108434586688bcf1d146ac40598bce23fc02c8af520b923fe486805914ba29dc2f388fe99973ee469e4c478266392a613c7170ee92cd631686950d01243648685e71a86004c02c8d6f13a92ade1068ee2802f061c0c1905f1669004e0098016954f1cdc3ea49fd94aa28bc4158a0492b304941bd47938c7224d235dc1f50cd1195e14582708ac30bac2b045eb84263f8a2b0c0f5202d0bc631689fc8423259c0f98066826f0cf47e98d6c826b367450d40fb97ca249203dc6a70421016609b8f6b00b21cdc2d28ab91c020a3c2f3813500f603ec297413580b2332c86485e7026a04dc39b8f6b0b4a2ae41788e01051e004c6a042f189d61214838413780b22adc09a85e70e6e42ac32b8d33002a2a9a09ac5e71996432402c8737010204d42d28f6b15720a3c16a85eb0eea14ac29784591f7904d62f3856b00b21aec0408d3e80fb3dac2b0825e80b301f42f38ccb219242cc2d28f6b0b4204d421d842d0a3601641758c9b1ec238f409b873d21261d0c31f8d8d2066408209bcc470faa1dd479784eb184d04c6768878c80fb04d421b842d0876179c3c98ccb05e242d439e90930e8a1d0c2b485711b1a15cc2d2813712b204c4797807d1fb6082c19d50cf808a044285ac2f1026a10dc2f390b30b4a311c3ea8f2f21690bc609a85e7219e424c3a287430ae20bc40998016a19f179c7cf41318262309a09ac51d0b42169409a8d430bce433c3ea874318e2309a867c1350a3a16842d28d430bce0fcc85acf35184d417e85a8570826b179c66590c9026a434409983ef219e15c43e890b50ec6119a09ac2f1026a417c2b850d18bce350c79a8016a19f0fbc3ea505f89d6417a6a1c5e70e8a311a4accd43190e2562123c045048d432634f802092b328ec5268a811512))) (q (ReplayFast.packedGroup 6 0x30b422a80fd222145de35082130d0d4446343821b1a9d3fd634f844f18562c4c07f8ff489a71dcc2698754a1b329f43768a86a1731e6c6e78ed116b940966718cf49feb445c22a80fc81e714c429580f701e641f276fcedf14e13f4e7828a7f0df2361a782c6f50dda244a76fc6ed14e939d637686f913de2b045434e1d94b61bb452b4dcf867a38746e78a289c3b456419e8dcf869a31dc6434d85a04a28d269fca0f0dda282a0c0cd3f0302006269fc0b30302006a654c2d91e4d302e0518874976b2ed43978ede971732a41994b178b9e0f7c3e0476787623bb203ec07d1bde280a03ec07d162e29143b3853914811d9e6058f0500fa00ec3b38b8b087636143b48eb2981700c403e47679f263fd46058a430026387470b8f05140628b41a0807d168a318452790e5061e02e46e18523084210b43b386351b9d302e70e8e171e0a28645168a03068201f47fa8b45100231845278fd321ca270449b83070f022e2c43b8f051406387451683411a7e01f4335896913ae268c3f287d91816291452882cf05a2351c2e283df0aae3dec73a4ff5928631847e9ce1d145a34fc5fc8a4e9e0b0bdc03e4e3983260ffa70ecc9700f9386e4de80d89a7f01f458b8a4518c2293c2bc8a4300fa325c34e8d3f148215cc290851d05ee3a2480e821b1ca63fd23b3ca4b149e43945288a471c3a3f4c70b86ed0ecd35560de81f89a7f140c88885f518c2436255dc6a3114901f603e83a3157629045018f0518c601f25d1c6af17452aee03e8abb18c71aa458a4abb948a2aec03e83a3171a10ec3578a03007611bc0cd84e319c638e43b48a5122022e8c3198e211c5215cc582c5c117212aee358807c91fb3d6c6508f0911df18c406c425f9aaa34fc708407d99c63184524807d14863b4c12f8f931431097e5278a4514a21714523868f013a03a410f8a4f148a15e452389d7134628b470b90e521ce32d419f8ba7127a24dc37b878105c60b844418e0f10ee2aec187407d9f2645dc5238c61149e2924528861b14321a3c03e8a4b22021bb412f851d0842193458688ef1672110429585c11a15097e376861b0ae61e7463c893d0b8223f203ed17700fa18ec24390b9226a3dac582825f22964074638407da2ee386c5168e8f1492291c50c868f18c2293c77080fd0a5e17a480e914b196a318c375807d0d6a1474290845901ae1dd416a8066a2ef37bc5018a410a724442287c1d70a1e3a0a265c4cb054e20528aacde5063d453e45b8973041e358a888ced3148943462ef80f716f942c60a5914e95833b147fe8ac08efb0d64023430b85c60304185450f8efa1e042874f8799e2193c32681d708453d764418bf69577009455d4c8b8696322a78ccd691eb93b866b490b097bb0d0478c47278c461c9a17ac2f517b92b5e0978ad6993f0bbc64f4c5585d64552559c5ad222126561798ee090070bac86843238e8e315209ccab31ad1036606c8322825704ac191412f825e0c8a07ec0fd0645033e067832281a7034c19140d181a20c8a057c0af0645026e04d83228037006c09c4019803204e2228c2eb08a217c42f78075066a26544018c9a88a311448bb82eb1f0e0cd28bbc3f300e911467d1897f08a145d65028a071dda284a7d1c2eb21a203e445b83f11f4614ba8b9c53b141945c60c7860e89d313a422584668b5f03742d78bd8954b0114552516fa1062f028b6d10f0fbf1f7c00a516b94f2066c5094c9f83de073a4f5cc9f13d540168028a58a16742cc53d4dcf9b9e3a3c19149dd932a27e419146658f6a19a41cc86648e9300543a489dc9f07058c2d885a301b20a2c7c1450b8efa1e74285864ca24f1e1419b81c91e2941d62ed89729f9f037c83a4c7b8af231ea7d6c39312913e2e1768f8b1d6d3af675e830e957715642ab8143080e2aea4afcd550786257c2d887ae9aab1ecc2db8d5481e703cc7d64ba7974e0c1a606ce0d0762241257cc5731bc50bde1ae89731546115c57c818b05ee1e146064af9932a3f3a17bcaa308ae25cc0c58c0d15f20bd417b91269f9f3f3c2948c348d0b062c342516988423912086c10d11493fe67b5851d0a423fe421b8c40a2cf037c7604cf394e633cc53d5165a22e1a1a5c9ca3f19ea2ac24d8c4eb08d922964528b9288ab11544d84e5b82c20a5c18b83ca8e3f3df42d8871f1cb5458e39b91618bba1f328afc3b1145d2b9e2f78ae6a27344e4530515d8b8a342a106c20d163d3dee23c8f7aa253000c50c4bf3a252294a36dcbf30b5a1b6c6c74efd810602043aa4ec79d8e3bf42f390fe9c3b387430e810b1495456e1ed8a42816f02dc1914efd9dfa17845764e1d9c3a28d27d8ca5105be28fa5eacbd50f5d2296351844f155e137c7d843218986096443288a500e6173c1904cf98d5633e21c9cb5910f61e842ac839902320e4a8acca250dda28826a0c4350ccd338615d801499a7004477c8d41061d305e2d68c1691230df4448855c8e9b1d346708cd30029397e06d8e5e9e073c0c2ac5157852206a28aac0db06aa0c6a855d0ab0f69178e48886fe81ab035419145e18bc2178a8a9c7e10631364e31787011b25178e2f18014912321a44484cf784261a8467b8f991f8a32a27e8c3591fa1454640a914f90d630728a6c65b0a49452e39c873b0029452677c830b00220c3c17183af1d75350e19f81dd0d1e186c5c1888117de) (q (ReplayFast.packedGroup 6 0x3c54893826d208a3e847df84d70dd132a639a86e29877109432842cf867e0b3c1ee872d1b2930a658b88151d963922607ce7b1aa12f864778e2e8d0f03340028f50865b2c4c227846d065a1d8c3434bd7a24603bc24187050b4215bc1c288d696ff2dfc57ac5b1078e2bd25bfcb7f16be03841e485250cbe10d48aa4b7f96fe1472477c63311dd2dfe21e889495eb16dc2d88b5f03ee2bd418f87851a82379257ac5b103ee16dc5af851b15e9261e38f82ed130e16c42d187a903ee42ac18f8af58cce34c4477498785da2ebc5af871d01c212b48a687868d33113c557862d0d32404a473cb1301ee44ac29547df8bc21f7a454c8f901c64302450c2f5229d1e662c2880c8f170b1c83f471189da0692352c63701f91936175836b11f6252460d8c29131d045e8118b8316b219343ce8421022d185e49e88f31106194c61d830e8c131e6c0108c870c1237bc69f46098f36008464390250f721e6c0108c870d6a3fd437586091c3a14e476f87e509ea2f843cc87711f2a1d5426e90c88c131e6c0108c870d6a2ecc6c28341076243643dc81011fea333c8bd86eb0c123e4c3f291591dbe000c0cd807d0d4a3ef42bc85c517f21fec30b89370e4a1cc43978d4b167226ec4f784e5082a1c42352c2f30d6a2ecc7fc878b203a0f9c12e83970d4a3a1a3c5c06107621ad45d9852b0a5e3cd47148e89088203fc0718573002a148c5fc82d508b224f44a18775189e200439184010cde089433a4617a1b21e6c0108c870d6a45ec47488e716b22ce4159841501123f4c5d9917c8c131e6c0108b7f190d0086304879b004233d429e918e8c1334fc3cd802119ea185c70e85371dbe1f742ee8af515ce182400a46178f363fd4450878b126220044938b591b9e008467a86eb11523b7c27a87dd130e36141d88bf90ae6183430b85e1031e1d145a3c9530801261e4c389938ae63c5a4c3c79b1fea22843c5892716b23b446e78b5d19ce0e641768eb692a70b2c3bb48a98f363fd4450878b124e2d640108cf500263ef42fa857917f242e46738d8507320bb444b8f17153a2e04258815b0b7522863cd802119ea1ae44508edf0a7a34fc8618897a21e3cd444b48a18d721e6c0108cf50dd613d43ee8cdb19521dc42f087432312005470e86098f36008467a87dd09ea14ec30a81a11a7d0a661af916680431e2486c8ff5199e1e6c3048927125a24945ac8adf16720a6434580210d722ed47de9159162e254c73a429991423b7c27a8609126220044928b39125a2b7c49390d91fea333c375879b053245646e78ed111522ed473a83df02d61efc1ff8723130d22a67fa82991da21e6c6e788a11dbe13d43048931100224b456f892716b2436466786eb076a1e842b9858502963ef420082cb0eea1c8c59d866f0b8211042b4909308cd0a664508edf05320d3c4c98d3e9143436430489251672387c4938b5922f6022420a88a91fa510561ef8d248533436430489251672387c4968adf124e205c7fa8ccf17ae45ec20a868d14fe279c80d86f5131e342c64a83df05322fec7e98e7d10ba130c8858b7a853345ec5eb90d9082a1a3453f86f51366279c30489251672387c4938b591a16441c76f84f50b821e6c1da8c4b0f4238742b985850c1e3ef45a382992229105610f90d90c12249459c8e1f126220044968adf1fea333c8bd9109176a22841ef84151fa634fc0278049076a065c8a848a1a1b218244928b391c3e24c44008bd722f6236c62689f10fde3f4c436816b22fd10561ac821f114236143048925167224b456f8ff5199e43645da8e1f22f60f7c20a8fd31dbe2f7e1da858f16b922863048925167224b456f8ff5199e43645da91091c3e24c4400892716b22dd45eb917b07622fe47cd90dd07be3f4c40a804f216118267fa879b0f161ae4304478b9b9e04c2304c78b1c3a14ec69f83590f16387429b8edf09ea14ec69f80450dd63fd43dc88a117be0454304897297bf1e2c70e853b01f234fa020c447089601140208113022a03440d081e717be00524c9c33d0686361420ac045132613d469d846f082a034407881128f17303c7fa90d90d1a3b443c58ec18efa2692450c7710ef611b477e84dd19c11e2e3c590d90d1a1a447fa8ed10d161bac45084f518e23cdc00a82d71f660b1c3ba48a189ea0a6469f8c9914fe1bd47fa901b13ce26cc86c8bd722f61bac6c2904718e23cdc00a82d7041e1dd416382c111424274179833b01fa0e3c1cb8e7b02b2370c00c4c99888e44ba450d0dd176e22844418105101a0c24187884b05c2078a638c5df18e10a6627a804508de10b421b835905320374069806704160b6464c42999a76011427a87b91fea349c0d180670532430c26e8754981f1e6c3c6833d1b9e0d3c1a186b91a7e3614607804501be3da41268ec11e9a3c5a8c7cedf1a2717743ee8d130a550ac633982b10cdd40261ef90089d6f0d5475b4f339e661e8219cc7d906722b9c8b6518d81a6044a735c447085a39aa8c5c6f51a16263c73e8bce9ceb3fd466790d922122f5c8bd8fd31cea3fbc53f51899e9a2f8a793c4f51e4d34a62c28d28a1b33fd486c51878ae62d728c2c8d7016d460e3ee8cdd0bc21f32450c3b50f7e20244a8814b114146062ed8aaea2ff0b4c1ff517d9a5636128bdc6f70de629fa198cc2d01fa0cc431b8688a2f3176c2ef8014a223) (ReplayFast.packedGroup 6 0x1fd46cc862519860cf41ed833f1e3e289c01f8a8891c32d6403c887905be21f41ed86c5214d1fd644082df074e0c345ac87a10a262204601809714ba2d6403c86eb0372025c37a8a8f0ebf18bc64e462591020b7c1d3830d16b21e840a7857300f202e46618097081621e428680a30ebe09e4733837b02e2152c0928837104e18923afc0a30a1a053c2b984a3017200943fb88290c4b03341a48e2a87c303f405b41b991020b7c1d3830d16b21e840a78025198606e428680a307c2041c06643e196b20e9c3d0807909461e2c205887905be208c41488330fee3a2c13c8e67150a0dec1f1854b024906e644082df074e0c345ac87a1029e01e425180251986025c205887d03720d2405e89bf1502187c3af41b985be21f45ac80790c121af444083a7061a1e840a784a3004a330c3c58097081621e417e83e1150226cc5428d9904f2399c6b6911906f629f404f86270c4a1fcc3fa8839105221940dc86879dda03321f0cb59074e1e840a7807909460094205887905be3a2c74187f7102220e441488650d0e43342bf83e088a717d472a43e196b22ef41d387a100f221e416f850d018221f4092817108a506e61f083e303722562229d0a71776114c0dc46b796b20e9c3d0858500f2128c205887905be1adc47049df84ee429a470c1b110f90d962058b59074e01e43d085851a7a128c2058879074e0b7c1b286b710f90d9631586f506c91e2e47087430bae277c3c58b4e93bf3d8c2eb4955937e261455648e18bae1f748b0484d8c5e2b123e9c7430bde1f4a1b2c8791b821b141b246b78a96372c0d78fdc8baf004c5ac83a70f42025c6b5834300262d641d387a111020b7c18480b90f362dbc70043659af20dea04bcce3012d06c61418fbb0361025e35b836516b20e9c3cd80970bae335235bc3651dbd1a164aa86848baf1f9463f445380de04921b2c87916b20b7c55883db17f21bac8538bbb049e175c320860906ca21342298a5920ba186c4ef8a5288a70b7c5ac8bf915621bac43c83db214e093c2eb86410c120d94440892b177605142518e670f72102c17e836908a6150c35b89611caa17d489446b796b20b7c5fc857311020e9c35b87970a420cf468a445396b22fe455886eb10f20f6c853824f0bae1904304884d17763e4c22947398dc61b9c39c86070a39114e320888105be0bf41b490f115f2114a1b2c88116b20e9c16f85031dce2fdc776836520ba213631a8ca886cb22045ac83a70f3643c4531836522e9175e5ac8bf910f20f6c5dd81451562128c37582df1cce102c44083a70f36175c5938b0f061220440e8890f0df61af43048d97109a140c286905d1e3e4012426cb5915620b7c43c83db1cce2fe4251840b1776051444085d7164e204448786fb161e429c362884d035e078c10f805511c228865ac8bf910f20f6c5dd81451562128c16f810b10fa17d42a585948baf0cf419f85d7197a28822ebc33d1a05102e5ac840b13e6318c4fd90a30bae37444f14c63881627cc4408b5915621bac7a783db00da01ac034804d011a012402583a712560cfc4f38b0f03a2364c6cb8d87176e2ffa57cc61b13bf152c43e440b8816276c4408b59074e0b7c1a18bf915f20c22205cb59190222042c4857f13c6277c20589f31b46031c4e58f5118c6279a7a8c88106ca24ac4e74da38a064174036806b00d20134024804b074e0b7c184830d067a368c48981dd1e9f3e4c4e7440b8afe14ec4e589df0b12021c4f141b18c8606c2204c40908153cfe2c28b5c80bf0bac45b805f1b493ca6655879c9e4b10b447c85229dbf004c75ecf93012d3a1e0f882eb063a39d64dc80d89c9307cc71a4e1d87422d726edc09714560d1c54b4dbd869e28526cac42d01f911a654e851d0a46266401d80d900ce111c234409995ea0262310c6211abf0b944244add8f0a0b7456e4cd59abe1e8454c4c6f82ca05848908487016d2f3607c833b04362e8e63880149727034c2914887803a18f46c247e18de6462a2f6c29702c2019a277cff70e620f7479444818dee3c940ed4361979a3d0217bc4ef087211ba04bc2f70d5e120451f8097087632f42f68361159a11bc66a84f10fc1025e17b8481147e1abc04b8ed31e9d12066308a9905ee3b4c515833f0762221c8598bf9127a1204637488794f632f421d8b8d18c22a641d886af07463e5450a852308de02e427187691746335431981d11c4238a418785730b82221c4758d4a85ef3b4c5158a8501d228fc17b8a8d0d1e2e4c63086b5109e00ec6de8d95165136f654c8a8519ea32d26cac6b5109e28fc6308a9907620cfc34781dd1aa21084707893d0f4215cc36f8d5e9aa30bcc291846f1cf613ac6a8899507d200525c9c2f71da62a1451580e9147e365453d905d22722984546868f13f626344e381dd067e0ec45fc8cb5174e24f437c82e305c2220c75e8e0e85ef3b4c53d8b9314c20bdc6de4b9381d228fc6308a99076228ac19f8a8503ba376c5498cf51726187430b4ddb8d46376c22486351da603a48438b2888d312bc2344dcf85da18f484280d9063d36566308a989b0b1b8c37384d9091135061c783e907ce005269fc0d9063501ee03d8aae9a6318dc31c80d88c9b0d5c347864c8dbf0bcc4dc86de9a4b2f5c07783d5176240d236fccb31d1e40d446b89950ade323400a8f3f0dbd339e17980f91b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a20e7c06900d6012c0368049009a07045ff808f0116078c4f986910b2a1e344968b6504622cec2e0820115be114c0e8852b0a5e1104223844b01fe19bc5e78d6901fa005430c89ef04d2073a048c09113a61894034806b009601b4024804d03822ffc0f189f30d221ffc0f189f30122274c034806b009601b4024804d03822ffc348850d00d201ac025806d009201340e08bff03c627cc34882eb1c12074418c835512310246034806b009601b4024804d03822ffc0f189f30d22087c046809105fa1a5c496892f12622d9447588011c122a6c0e887130d6e1f8c4f18f9b07321ed42b985ff0a7a17046fb46b78b2a078c4f9821f0d6e278c7a389d70e3e447235bc1e313e61adc4e585950f72070407c871309ea1aac6c68da91c323bc235bc53b0446276a34bc1e313e601a4035804b00da012402681c117fe197e348878c8b2b078c4f9834d00d201ac025806d009201340e08bff0d221e3432f81e313e60d344fd859513ee01a4035804b00da012402681c117fe1a4410f892d12622d944008a9b0e262b241cc8f9a8cbf078c4f989fb0b2a27dc3eb8f791f1a44722cac1e313e601a4035804b00da012402681c117fe1a442ca834d0f1916560f189f3069a16544e98931100224b45b289fb00d201ac025806d009201340e08bff03c627cc348808f01160234118820105d60ffc1ea833306aa272c7b1853d13c51656498880103c627cc1a3856683c7078c3fa456787623e6a0f1c1e3067a31da0fec1bd116d078e0fe89d30382087c0f18f9b11b60e641d083d513ae0bb460f89ad037a087404282bd1a81078e0fe89d3113e264442b882f13a6023c045808d1c1208c40e8820105d60d5c58c831d01d602e408481e283fb01a4035804b00da012402681c117fe087c17e833f07623e6c44f885703fa244c3478a9a83fb0ec419f8f9b113a2d643cd81c103f32fe42b98ed31c42417470041c180da01ac034804d0092012c8928d870b2a0b743c588a513a607044f98c6113ee0ec437d8f9b0d2e227c0e88904838322944e9878b03fa07044188d9713ee1bac1d886b6838322944e9878b0b2a0b740e881c113ee0ec45c38f9a8383229410f8595038207e414b81fd0d2a1e146d5865f17aa2b243f180031966275a0fec8a513a61654025806d009a01ac0248069224a361c10f89130ace27dc41881c103f9229617585948f171654452878b13e522961a382eb13a5165634c88a513e616540e8804b009a01a4035806d0092244c349834d08a52296892804b009a01a4035806d00921a646c38c6113ee3c1463089f7192e1bec4e947998c5a22922cac04b00da0134035804900d244946c3859513a61e644f988e113ee159c49989e68acf0d1c0ee86930ace2e6470449338f3227cc34a8be70876276c29b89e30a76272c487d0d10c8523862ca89d30f3227cc418c347009601b4026806b009201a473f891303ba1a4c22947998f321fd663089f68f3344942ca89d3009601b4026806b009201a46c386970df51e2e19e89328df70ec419f86b79dee3e6a34bc06d00d601a402680490dd63c1431686970cc516562ca8c9713e516561a6804b00da0134035804900d2023c045808d0b2a02e462289130d2639a4496892f16ca20c411886b713962f2c08446b7840222da321d117131518967bc89e28b2b16543498c4513cd165618f850d87322dcc7cd445388a61e32264c3471cd1114e5978e0886cb0a3412041e3916e272a0e9c42d0a4506e654c901f217506c650a8ebd152e14ec5304171807e0d1c711410b81b21482054cc6d04062e74264842a812f019c7a68b7680f321cc169403f812e0bf43c5810b152e02a400185f511020e9c16f8ddb061200fc51581d31ba636044e3802708162d6403c87a10946053c3fb8d9911be0d940b885950c523ed2054c78b012e042c54b82fd043e06e405490d50a1902a60dc821f0f16042c01f8027081621e45ac83a705be29ec59980790f420a0c25187f7036220e443e8453015200140d790a483731e2c0858097152e22045ac83a705fa1e8486a8d208217190c0f18b59074e1e8444082fd1e8e35b408581b90c49190e0f18b59074e1e84440821f0c860d0c690464396b201e41d387a1094600fc013840b05be06c443e83db08a72d641d387a1007e21e48538bbb035e152c05441e396b2025c03c83a70f42128c01f8283004e102c43c82df137e0f6c8538bbb035e051440887f717f6243c46f81e310fa152c6ad80a9043e28820f1c2830c861b1437d4171807e009c5ac8079074e1e84251828308162fec3c582df05fa0d9443e80031ab6114a054c03f16b201e414183a70f42128c205802710222194406884b0fee20e443c82df03c6304486680a9024a01bc0b889de8d0f14ec50446259a42143616f840b007e009c5ac83a70f4201e425181b110fa0a0c2fa88810612143472a86251ca2269a0dcc03f16b201e414183a70f42128c013840b10f2220416f8d8107b60d1c5dd83091a423664470850d0371189601f8b5900f20a0c1d387a10946009c20586b70f3106e62a58e54807f220416f83a7061a0094661840b10f22d6403c87a10946053c0dc86410c4a1fd43fb8d99107220a401f834910fa1b141ba837b02e2027c3438124807f1e2c04b8a9708162d641d387a100f2128c44082df061a00940dc8641029e) (ReplayFast.packedGroup 6 0xd1401c81f918fd04de01c899f03f22e22046c03903f22e3201cc223132e26fc09b89c703f200e41a6899b1fb21df201cc223132e26fc09b89c703f20bd44d78039125a2b7c3be899b0d224424311874d137500e601c8037187e26cc29b808d0f190bd61118997137e04dc4e381f91fb1088e4df853d135e26fc09b89c71ec626fc0fc8137138e0d3c080801313560f541f983eb07e2268c887801515d2270c7c48711135d07de1ac82f4826f07dc1118137135e14dc4d38349954610ec2238e85172504de0fb80f903f2363409b80150342177c5a8413783ee088c09b835b1c260d221adc68b0d22430c4cd434983f200dc6588b3b13761c8c27a86ab1d5d088e4d981f704460cf44b98aa3088e112c6b48da503160d2209bc33d01f207e46c681370342177c08a861508c214b209bc0f9002a0d244018136869301d445b835a844700e401b8c3e83ef00dc01c89970692266c34883510c4a267c29e853b135e269c0fb8c3f136507de11c82230876388465d89c30a4615cc0fb88ef1a3e3ca2312c99706a21a444cb853b134e14f44d782fd006e00e461f878d1366249c4968223087638845ac8adf1386148c4cc85731902442445488f9134618646a64349932e00dc01c8625133e0d2461f89b30a7a14ec4d789a70d66025421d8cbb03e61c5c3344625806e00e429d89a7011e26cc1a78c3e8acf1c5469c41f98c4a270c3eb878f135e07e44df8567133e18944e1869713661c4c3c589a3175e2bd433a478b83f2271c4df878b13361a4434b89b30ace267c175803907b60ae45e089ba8f1f18943f189c28f1718944e1878b0fc626ba3c5c567133e1a5c4d986fb132e07e471246fb99420d4c17a80d10d6f18c464d46978c4a270c2b3899f03f226fc01b8039187e0cf41a7834d132e266c4508eff135e19d629b89a68c4b159c4cf81f9137e00dc01c8625134e19d461f833d069e0d344cb899b11421a5a33ac79b0ace267c0fc89bf0cea18944d386b70ace267c4d982eb0c4a07e44df879b0fce1bec3c6892d15be442430c87868df7159c4cf82eb03f226fc3458691133607d41a988a11e1241ac656820f1ac614ba35bc1f9137e1f7434bc537135d18960fc879b0ace267c34b81f9137e00e401b8c3f136618944968adf0ace267c047899b0d2239cc8844697937e19d619e834f069a265c4cd88a1100625cc3e587e68c4b159c4cf81f9137e1e34345859597c23d2a2b3c1f9137e159c4e3801313561f743eb89af138615e41a18bf9127a2dd401c803703f226fc61f89b30a7a1e3429b8997011b1a2c34889a7011a266a2b3c1f9137e00dc01c8343187e26cc2b389af0fc6270c2ca89bb16f61c9447d8adf16b200fc496894d17f2268c3c687bf0ae60bcc34883d513363d944cb853b1c42269a2cac039006e07e44df8343187e26cc31789c30b2a249c01f8cb31345165601c803703f226fc61f89b30e0218bc3c6868b0d2206ec331899b03d213d42178f9d01fa31c46c680148acf1ee40fc85f5007200dc4df8343187e26cc2b389a70b2a1ab4312867f137518960fc89bf006e00e45bd8adf129a14f46858e13132d16560fc89bf05fa266c001869113461e34659892d0c322b7c884456783f214dc4df41f98ace07e44d98037006600e42ca8b9d1202216c8018f9313351656345868f1f22266a2b3c7d9138e07e44d980370072267c3f289af0ace1c944dd8595173a1a3c59f899a8b2b271c3358adf129a16544d182cd1356389c5d9459585da19ac58e87870c7616544d585c50f820f5407e8b688b2b417469288d701b2168457b8f6a8acf31844e1861b0cd600dc01c867511f62b7c4a68c950f7e1ef403e83d50b8217144d5905d1eee2f5c4dd41f98b2a159c3588c610f7200dc01c86a9162a000c03e81f916f626ec38081bb1b26248431786e7082e45ba0fcc99f138619ac47d8b5903f116563ec89c68acf2ecc3c78cbc8a1b1aa45d9445188a241aa229ce3503e616c2205c2311e950d6e1a1899e868b400c4cd42318c6618c45c941e3a26e294a0e7c0831a8107066308a6a8093443c7f240478092273c02389f306b6011c4f980491a06273a059c44f11cd025621d8998811b39ac7a5843b0c662e4a045c7dd230633743a187de809b3d347104047812a011c4e9804d0092273c045808d0166272c29d89db1e6e31c400a820f0382275c17983e7067603ac0e7889f113a20bc5ac81090172363c4fb8b6f17f1073e4e98f9b0ace0e644fb913b1b1d070604a804713a601341cd8f9b05be227c44e888308160c244fb80b91b1d02ce04a804d0092273c07c8c7112e617042ee85db13f600547ff83d5068a236a04ac049139e278c29e877d139502461078d6320b1023e1a986b311f9011e1758049139e0d4c026808b011a011c4e5853d0a76278c4ed8c711e6e00546a98fb3041e0f545a080eb11b6227c4178109017214846c7831d1eb20c6a023c049139e0d4c4508046809b01244e7833d009a0d3c02389ca80db02546b4406b8d663d6a034c0df127607c47d2404d867a01244e7834f0686272c45089d280972fac6b4404983c627cc1a6859500d201ac025806d009201340e08bff03c627cc348808f0116023404889f70f1a24b44988b65100208c410081cf0e461c944f78f9b07fe159c1cc83a107aa274c4eb82eb11e2257419d80b30c76)) (q (ReplayFast.packedGroup 6 0x98c4434347868e07745a18e6889cf1ae4278846e895f03740af8d26853301141af8f171cbe0a62226c62510e50a4622689b084970ec41878e97017219442108610849301141ac824b002a083c1248067086e11bc257851c849701141ac84e700ce133c2168249041603c48c6424984920a4412544e7886e139c237450d8b8a1704738436381f21ae469d90c3154a068422580148383338c0e041e382b226520e0c1c11da6298a0abc2ed06360c644f69145039e03940ab8019003603420e0c5f51f26143403e80030382281c1b18c7683833af40f18a650f1207045368c9714ce143403e8f93143a25c4815809d09de0d2c66c85c90b9616342c789548a1b1e240e08a6d03c629942868a531f2628743268a3103ba0cfc1d886b114d23ef430e861718211ac62fa865985e626e48928ee11d1e112c71480fd0be602041f48b268c9b3af43c481c114da078c64b8a670c9a29a47c991408c9b3e4c50e81e30c9a2992286cdef1b99078e5c681e30fb23af20f1c6a9109e2e343f281e318ce078c58f87b90d52281c531819b0d6228741a58a6d14ce143451883b1000601f41798b2f14d22edc1ea8b3f0c66196471a8b419242381a32cc6310c662b3432c80d70256149402b8390967f1aa47a54b2f8c5e32ca593c1851a6d2c7e3c481c08793058c1e4831a96331d4c4288206961f132c1ad473f9b6a2abc589869f0e7e418257ccc19182d1c6638c87b6958b09541288914958335a407e8f14955b0f9c6c14aab916a0d6a550cd690675114e359845295371acc7108453812a2d7c2294243883a326412189b4903b1c4440e4a2180ca40ca4fdc3d505710bbe177900e93ef0bac75b49f3886a420a4f7c637215d272e2da8719086e3cc225dca770b8217146198a6a896b10f44e544959a96125425d8461106101e60398078847f10ec25a84af047e38d24f3c061184e0a444b349e381e204424efc3f121fd276e07088ef19f6019a4ebca2b059a28624e9c6ab1c69260e4c18a3e939f18c431980d0937f0bcc4df80148acf07d41a985671e19272e38a8668938f0a044e1c1510fe126be80e905f0a550a1e14381330102407482f909e850f26bc62e84870c760a1c7b58265211a0a6c76449bf87d212da4ddced11e5126de304879c935f04cc4d7907b21060fa475449af936e420c0c5818919d626bc14349b7a106020c623818b19d604cc5d649b3952a304454049af82660e44754848311a631bc03349ad93b245bc56b49ab81f23f2c7af440f84da103a4d3cd6903d607c41aa80f11e29268e37a86f306b5267e2af855b101615ec296499b8fbe1d4a4cbc3af1699264668d8a5893171e3c1ad495991f62b7c5ac894d18962c5c4aac71106b5011e02389549267011c6cc47e1808e1f82019c033008e3b5248cc033008e30a248ac04700663dea487c04700663e1a265c0470066132a486c04700662b02482c04700663032190c033008e0c82211c0470066108a0a6c04702992406023803319a523f601980471a85239e023803322911cce01980470e6519c602380330ce12386023803321b9236e01980471d751e5601980470f2922a601980471915229602380331219005e0198047002d216e02390ca801700cc0054857808e371a429c033008e3bba1e6c0330799117e019804708bd20c6019804710a5174602380330ba10556019804702a920660238033220d205602380331229204601980471af1203e02380331c19187e019861e901b00cc0238eca901700cc6e547ff806636c2015c033008e00aa017c033008e00ba3fcc0471cf91fde0198d5a8b0f011c2c347f5806633c23f9c047006635fa3f8c0471ca91fbe01987f28fdb00cc3f647e98066011c6cf47df80661fc23c7c0330fd11e2e019804715551d4e019804710311c46023803310291a5e01980470ff11a260198047101d01ce019804700e519d602387f68c4b011c4084055808e0152296c0471019118602387ee86b7011c5fd4351808e30ba1a2c0470066202a111c033008e2fd210bc0331e35074e55084a9110d02363a28d7680931ae423340398dd2135c89f40379bca037c0e940338066271c04689bf006e26bc01c853d132d00e601c89b712e61d4c02440378066271c01c8223136d00ce04689bf068a266c1a68037135e00cc6388039136e02344df844f155e2c4c79b8c670b8200544d9821b0d262cec3918689042e1a9201bc08d137e00e44db853d006d0d1601c89b7045f1a9c1098b13089e0d1458f4033811a26fc4d38033045d0d1661586a485eb177c88b4033807226dc0198137133500ce4d3808d137e00e44db80330d2626cc17a8537121e26ba17ac08d137e269c117c53b132d07e688b8fa8806702344df8039136e00cc1a880379b8a265a019c08d137e1e344d38039136e00dc0198927125a2d645b2822f03a207e44cf8daf05ea265c73f89c31dca1d9c4d7808713550bd6046853b137d07e60fc89c705ea268c4928b39007226dc1ed90710f810bd64928b3903f2271c01c89b705ea200c05642f5807226dc1ea83e707d2005422b911706622ec429a41f9807226dc0fc89af0447177455741f9811a19d44df41378d4e03ce22780f2811b00e44db844f15763f142984039807207e4046868b0f21023601c81f9011a186c5c689b2811b00dc01991091202216c04689b3026e) (q (ReplayFast.packedGroup 6 0x174224cc4f50d561dc223ec7bf05561b3436786290932130c555847c96df29943468a6696d3070453586910d26299c6338a6496a31bdc2304ae981be3312218c431021522865a88ae9038229ac1a788a1140d2d460e08a6b16a20d3450e4b518382298c5358dd515d207045318a6b169b0a64582c53d140d2bb630d8bb512192ba60e08a6b068628c2124c6b9049121c68bc89728f23127c4e145e78d620e3a156ca63038229ac29e877d140d005e0e08a6b15d229bc1b4915b02d232541cd83431a922dc4115801707f508ae1cd82df113e2274441887906120dd483182ad02e6027c0a18790802f07045358ae914de0da48ad816916e232541cd834302d6179c00b889d07f20a9c019401787360b7c440887906120dd48318105055a005a0b4c39b05be0d0c4a5894912a2220c5ba88791002300c184878d06ea418c1fd8ee907f208ac0a382a102d221c22fdc69114cd179e2fd85e695d30da40e08a6b1a26298c2f385c10a7a39c22f3c1c114d6290c1cd83430bce14f43c68537140e1a2c5298ae910fe2ce46a48a6f112e1d147618a670d1a2c7c5324ae985be07045358309017238bc53290f10d1a04dc53345e79486249c492803f167229b46a48a6f03431f5c2f3910f15da2ba44ef4111838229ac349868d143a446453340f78f36070453585030f1a1a2c022813714ce1a3453284f51a760bdc22580f72186005207bc5df01ee0684307811102c616f2450c1c114d60cf41a688a1143917b673d85ed072927560c489d495bb1474290843701ae019a1f2c07307c927ae6f289ea93e727cc56e4ae78c362e741588b188eaf160c3ab44c597f22e841d88ba71b160c3c3c082e10ab2155c3fd8143098a2c1226bc2eb15a5026621e809884c309842f38f5f15d909862d8829304c2277c1e7c3cf15d10dfe1f783ed002a1d0c3818ae909ae1b941bf87b0958f2b9c66e916c92df297427b891c8eaf236449e90e28dbf1b7c2bf859312e2268a36fc96d12de294a293c3b521c10e16227869f1856428407e8530864b25444008324865f29cc29e877d1419026e197809b15110cbe10f82fd1da20cbc440892720dd0cbe10f8ed1158e1bac53e81dd067e15cc7348385124e2a2c5c1852714b214dc53987e30f6e0e6474b832e8a4f1ed41cc8e97061e390c3284385867e39a44938881170607742b9897d07621be41838e97061e0b8417186510172053c46d84210a4e296204dc33f14fa15cc4be8ed318c229cc54585790b1a163c0e08013151a2d3443f88811106222c44e893d15623a2c37586090cea0e1436f8e8f1072292486b809b20c61d5c0924b4d94fa31845458ed3218a29641d881dd067e15cc6f1830e958f15cc53e81dd067e087c17e8ac71d3624f45a88881124e1e7c8378b4c96a3077419f8e97184232d45a6ca8918c22a2a563ca7d07320ec45458c61151230845638cce8ccb149405c866496871aac21d84f5009a11bc0f9803a92cf14f453940db81b6273c4b34b3f81de40d22bec4730afa155a593ca231a16289258acebd1da61e6c17e8f93000601f43e083d505e62b62582cbf9126e21dc3e083df05660ec41d18753106a202c2ac881d16092b66607852115b2148a582cde715c30b8c0914ad9896216ec0ad8ad88327064c1ef8bb695770ec449e894b17f21e7c3c9896f8b0a268a3c9cb171cb21c42068c6390c6e03443c948e3802a176c0d248a78dc63c743bb40f5834203d408a40e79da6039a423c029004a146210bc811042d039e67180e901ce211c29c8def1401211e07385891d7a211c0e085c51d0201f41798496908f140c82e801f192e01f47c98002892f171427b85890f362fe41d8893d126e1fec4668b3910ee1f041598b170aae15646fe83d5098a04643d387110f163aa44538835111a019c40e813f0a32048c203849705c610a46ba847e903b027c0a181228f23049441a878a88d712f42ff40e78a061ad43cb8f950f22039c82e8abb089e11aa3c8c6b51f26287c3cb835714660d745708a091f2a1e4428181c11a3a13dc3b3893d119a220c28c8bdd084207440ee8eb3174a29c23f2c47b08e609444c5479998c201de76986b500ee213c4b7440f9c8a145447e43a3962e0acc3c5432d8416103a0fec1fd033901de03b8ed314f101de6718a99065a2a2c03b83a3150617d47c98a2900761ad43cc868f176640bc80c87e51522407c685894b11e6313c85f8ca5173d1f9617986b517663e4c01d86591aa226e436f8e8f0a3603f48c2479987462a0c6718f930d6a2ecc80c832d151628a434780770b823dcc295852f1c523a2422091351d1e38cc0dc852311f61084471432d9f2628a434e8077043e00ec3c8832d0f2d12f625e881c8c3f187c32841fd8d12211a03bc0771af607f43f282f30f311f9667187e5205d1e661ae8973154603e46d284db066e1abe0c5807483fb0d741d182eb01be3f3c0fe893487471abc58a8a790746284c5828fe281cf1abc3cc80e6960b338c3578b15074645ac3cb8f9514f22a64633843b1c4219fc742846f0ae6407c71484e316092c7e21d840a93632b34118488799423c523ecc1bd0439105e31884170cc11c5638a8f228f13217c3c546b182b20602326c0c10192262a30bcaaf089e17a483e42618b6e25ea09ec5b50b62168c7bf813d04c108c621d8231193918462da85b10b46) (ReplayFast.packedGroup 6 0x1a2c7f4867f16dd01ee36f83b114de0704535800714c601ec533873914ca1d1c152853d0d162c7c5034747924e2d645fc86df076229bc03d8a670e7236445324739838229ac3468c1116b60a9203dc6bd0f360704535873d0e7229947de8e6f00f6287239ccc670dbd1c7e493892516b22ce41a287bc8e1734248418391071e04bc13588ba8dbf070453580071baa298a36bccfd01e10c76532862f22190c5e2b9851d1c010a960e08a6b11421e32134c45722c9074e0038a6303822c1453541cb82de3e7c135910e827b16dc09e41899fbe28c200ec1890c7a00740038a63038229ac29e8a0718ea225c3a78269227d06260e583d50312299c31e800714c629bc36b826d03a629b41528927124a2d6459c87bf202a1c8c37186eb0bee1e72152c8a1038229ac3c6868b0d1a1d1a0e9c6d704da0a920e5c6df154e074c532818914ce072c5368a6f062e26f45184317838229ac34688a10f1a249459c800714c602244968adf124e2d644b88e8b007e34ac521890d0b9640520e5c1cb054b18f438186110e71072e15281c114d6062453381d314ca1a3413681bf04c6072c52185b114de0704535801714621c0c3da8399062e0cf41a7831d01be281a18bc00714c60704535878d124a24c459c88011a92221428642a58fae257c12f83171485074e31e801d0eda290c4ae826d1a12234c0ac870b16e6074c032843d054a06ec3ae871f07a51db63b68a6d0e020c5c30881ef112a10f4732476d838229ac450876d124e1e34345867e8edb18f401f8c9b14611d1e7a58a648dbf1b5c68488d3030a00660ac80188daf290c4de8316831318f400e81890e8e1b5c7f6803904d2443a36bc1890e8e18f400e86d7155d06265578007031217cc26f84db185906260c48b128daf00e40c581c521021db2010c1c114d6299453480211391149e00381c114d639a4233c2ad143910263a982e70fbd0c5e00b8a3081ef18246ae40078382001c07b8a6b0a7639c2158c4f503490a96785843d0cce0c5c29242958d1a3ca20a5cbeb15b9010e3598e48800f1b5c5338a5309ea001c53286ab087611bc0218b69143a38840228f4d16861c5c71a40438d5610ec0dd8a690c4613d4233844101ee22840e08a6b0f1a24b456f866f179e1c8c53787dd0ef2126414a9188800f03dc5298ab314da22840e08a6b0dae299c2fa89710d1a186c3c68927125a24944988b5915be2ce440086df05621e7c5ae86f90dee15cc3f88be3189a052c29387dd054a29bc5da83df22b60f6c3a98073115621cc60e800703ba088451888c90c0a1eec80a400791022d645c1824b0ca2010c003800910421022158c5f5038203dc5298ab314da29ac36b8a670d1a186c36f88a10f1a249c5c1897107320e841da83b30762290c51887911e521bac37b835b00aa22b415886510086001c004883d08110ac61798eb7140e1af40e08a6b01ee2acc53688a10d1a1e344988801124a2ce44968adf124e186c27a897103a20c64869831f143a00ec07087c708de416c62c844114de2e7c33982b1176a088439983df1c711f1e21684371b9e2dca36fc1c114d622843c6892716b22e0c320897114d226dc55e8c11093e271a36bc0f7155d1b3e06980d906cd18a60ee824a8c0b2fac08545fb84d618bc56542f58ee618143ba40f78f8e29b445081c114d6177453786cf0b8217d44b880f71486456c6a4801707423a0474989511462128c400880307f627c4503853b032e1fc207bc62922f21b3c17980f7038229ac7ea833b143a086c2fd40f78c521a2c2ed91790d9e03dc0e08a6b0a521ac417a911104ce299453380fd0d22287427a842f009118a63e38a6d1142070453585dd14de176c8bc86cf0b821e3459d86d7124e0f7c8ad8b590c5228c45fc8ab10ae62e24358826b04ce29a430480fd101a376436f46b185e6350435883969713177453787c7038229ac53688a10f1a249c5ac8a3115621bac36791790b821b5c8ad82f30bb603dc19d820104360af45338d410a6232c43d3913114d118a636791790bba29bc0e08a6b1142170436b915b05e6176c4018a0717120cec19a82bd1a820ef418a8fa50c512e262ee8a6f038229ac45085c116761b5c8ad8529171226a431d8ee0971329a4392838514cd1f1e7bc8a31002e3a7452146cf8bba1b3a3bcc4f50d561de2367d179058603dc2e081c114d61b3c5c48a650f8e290c00b8a3105e222dc5338a070d2214ec50e808f14a52e260e08a6b0d261a3450e8fa714cd1f1e1f391788d9f1b3c53746d7838232e453546cf838229ac16183e71486005c6a48a31129622dc5ba8a07069e1e3217ac1c114d61a4c3468a1d22ee299a07bc4df17121b3c07b8a1d038229ac1a687230b822cec34882f481ef03dc39185c10dae290c3de915b12a220043e38a6d11420e8477583f90dd62e361658f268f8f1b5c52180171ef228c236bc1c114d61ee426f87230b820bcc4508b3b0d161f1c36b8a670eaa1a345328fd51e8a13d429480fd085e119a36bc2130dae445a3e3c73b22f103de3e38a6f0e4617040e08a6b0f7a252c5ba88a10f1a03dc532868d05eb0bd453340f7838229ac3f18a6d11421e3430191790e82299c3488a1d1c42294c29d80f7140d2e26163913c96e7355c6c24aab80c610f429288f91cf602c41c846cf94de1d142f046298a76294a157c175055e)))) (q (q (ReplayFast.packedGroup 6 0x7c53b8a1114762a541a08f88825f32cc17984cf016e04bc00a83e7066a0cec7ea82bd1a82007c84283668a032a6450a8e9d05e625cc55180f91966136c20e84cf01a602dc280812f0be5133e17981c9208a0cea0bcca7b053a1e3481f868d02f22a32262c81106ad0e8e009800686230c4473a4357933e15dc2ad40d18d9a2b14365407d8f0a034200fcc771da63e4c00f807d19c60d5c0014149913e252c0a483ff16e22c5c0fe435d837e195a143c78904b1045e4328ea681cf21ec0e0855680ef122430384a90a49007e179801f01ce0a1c03b89b91d1e235c4ca8b61002901de63b835d06ae039c63082f3003e1e1c7fc80611e4a01dc3198e2f11ae303c1f389ae80ef01dc35a84c480ef039c6308077002631dc00f835706ba3fe403083a301c6370c17987870a4215cc4db893f1212148c21081cd039242540d5860904e63e4c30c8ebd050e0da4675838f0a560e641498f35022e110483280150e460a7c3fd85cb0b921e2c42f82590d9a2a1c53f8a250d1e2c32262cc7707463e54822832b1ace14ba1d1cc7706ae0d7400f80e71ff201847928f9505e61e1c143863f11ae1a8c75483e70656005405b8c8d0a36133a19cc16507a5039e19c80e70f310ca60e6878681d30bcc4dc8b1d01f9039e1948ed31d7a039c003801f074637bc7c981170b8a001c75e86091f5625243de8b1501d23cb208bcccf0c1229c453a8a73143e1a3c08b43a39da619621c0c381016d0ca63cd8ed3003e1aa421d8cbd1f2a11bc278899c81cf3b4c64b879b01cd09a6687879f076228ca073c01f0d3a213c1798ad90d3a1e5c1f483e7065209a400a403185e62b4a00fced318c201dc19c8ebd00623e4c0738a1b12da007c0038e0117e603a4517833f17f224dc59c8877098a07444638d9314ad00c619c8c61003e3b4c75e807701ce38045f98ebd01ce00c435a8d9b1766457c3fd410d9cb20e8a018c6a30062043226cc19507be0fea233c025004e0c3a156c07d14990a7675e8a96838311ec239898a82f314f409b8a1482bb249459c815d1092186c54690d716a505764988801124a2ce4493888109ee202c27e84ff10de1fb43f7882902ba29441cd8c1d0612066c0cc80cc82bb17145a987bd21ae1cbc1d1414b8b62052a0abce6b2106034c07890cf016e05e40ae41118dce1b8c26c8d4080430d0c3ad401d85b20a7200bc4611e75001e23381c114d60084518834302ae29b41568a690d02299400b8a43003a1ee400387e714c625c42c7858d0a4e0444493892516ea2d6459c880f1562231420a83dd0dd60d6c40c871116761cbc3918a670c6a44643a5810f03521a7c3b942ad804228c40ab8a6d0dbe070453580070d7a119c2b98e2114ca3ef41568e6f1439119e00381c114d60084518815714da1b7c1d8834316ba2da423346819b721b7a33fc63d1635196e10381b30012301a1ddc21f0d220d9c1dd8c1a8a1b0bcc6598ad30c7218dc56b80fd19d20cea0abc1c114d6001c531853d140e055c6e28a6682af055c0e08a6b000e298c29e8a07003a0084518865b124a2ce44968adf002e290c28682f3154603e465987c1088218641ea908e82af001c53181c114d614f4503853702ae294a32dc1c114d60d0c0038a630a6e14f43c68a53140e055e5b48a1d026e2a6c5b74021838229ac0038a63160a005c52182ed038229ac1aa865b143a0d340ab8cc1004229b436f8eb701be2da421e8399230e1492010c355002e290c0ab80211981055e32d8355002e290c176867f07823adc0ab467f8cb628740e08a6b000e298c5328945124a2ce44938b5917061a4c1aa8101002e290c176801d14da1b7c06f850d191e24d480a8a688cb7001c15641d385d6003462a8ee2802f074c53681c114d6001c5318017146214dc29e8a53140e00de01b8f170b6a003475b43f787b61ffc1fb883508c209d4730432586aa0bac0068c5522a50a961ed83251c05074e00e83db000e298c450807b874237e43e083251d01007636f801d14ca01ec51881c114d6001c531853d140e037c717418991de196c66840998c6618b44e780f106aa221a010c1c114d6001c53180991ba900760e08a6b000e298c6ea81c114d6190403d8a31000e062453688a1003a0a9450e8e690d26249c5c18b5903a6037c33f83990742290c1768021063e299c0e881fb1c8a2884609467f80f628c40e981c114d6062453688a1054a2874349899316b9112606f900a854b01ec1524021831229b403d8a310c820bb48108787136e00846988c14854b28c40e08a6b000e2d34531401d94de0704535801d16d21a3450e8a670c722ada00ec641031200747de8a6900f628c453688a1038229ac1528f29124e15cc5c189c908421124292418994de01ec0c44449800e298c0e08a6b01be2c1203dc07b14da29bc00b8a430fae2b1a1bfc95f0f522ee413285b0863b1cdc3eb837f0f9d01ee537807b0dbe29a41d8879b038229ac00b8a4306860bf433f892716b2220455886eb0e721cdc18e8a670c6a1a7c48b83230e961d2434083ef08923d243d3870a863b001c53181c114d61b7c534867f124e2d64695897117f216345328e8b0c4a21cc1a18ab10dd624c4400888117060ec418e87470bfa30723a7c2e30fbd1d1e53281c114d60d0c314473993e62f0218ec1c114d62da4346831d143919fe0e08a6b054a) (q (ReplayFast.packedGroup 6 0x3540b2826703761cdc00980070396021404090bd04de1f542e0810b04d62ee437186e507321e1431d847109123b6c03287a7023202bc0fd80771fd6380419e855b11b221a45ba894102621e8454a410b803e09bc0e4816504ce06ec085817110060b245048a7714f229141a78ed11c390b2600f826f00261cdc0dd826702ca07240e587d50b82042c0b888030f9e021406a8081217a0c7454a8a4d144e28445b383a11282250c4758801046e0b246a589230c0a18ec27182cb1dc228843ba845b08d10c76768853d2206284c70e8a0282e3007c0b88a3b147a28b47688d6d1c3905c600f817121ce24f44418b75062e2a048568a4c862f3b448374171803e2a545278a831b3a28a2085c01f0026001c0dd826702ca072408581710af22a545278a831452367451e4171803e29dc53c8a45143e28cc76881708217099c0b280131c0215cc0e5808501aa1cdc04090bd05d626e4085426f803e072c04280d50e6e020485e826700260fb481c838b0c76181c24484a9094a3e143e5852f0a3a03c411b41cb8e6e443c3ea81cb0896335c00a41cba21e14aa0e4c0d50e6e072c3a581c88397035419187370c6a1b8c00981cb13ca0af40328f4904dd0c4e5ac8013000e43945998a450bae28ca137d10f0fd61f520e5c635111103560098707039603544e687650daa394c4f2844481ab072c38387050e6e0354137801301f214c47a486e913ca112c22389df154109be00f816504ce0c4c00f8013000e06ec13381650dd6072c18b874d0ed21dac3b280d504de15e449e88f316ea0c741648a4c863b007c29e8a0d14161a3430d89451e52193c11b89ff067a0d0c0e88c99048a230410589ea862f007c53b8a7914e229cc504826f0d1a0d3c65543138a3e2a52164cc9b03010a4e3c6828d8d1a1d8206ac74d0c7a18ec14680d50bde0a3e07e852e851b3c842f8852e81ab1dac36c863b0c7a1e1430c870715721bac0b281bb0e6e0054146801f152a0fc407e856d059231ac06a8f66851b007c00a876b0db218ec31e878503961c1c55c86eb04ce06ec39b8013000e09bc49e8b7507e203f42b68d7d059231ac19e813115022a24513868f196a28ec06ac0d5063e056405b426f9aba343c52241cb95721cdc0e541e3a21e1f2c68b41cb9f3e072c0f1910e82cb1c0c56487d700b609bc381831d0e6e004c0b283cb05260a341e78f530c762fb47b6426f8e061f5c18e8737178a1ec4708800d0f9e12a4137424388923c5a116c54b06ed06ee39b862f048606ec3ea822d07121e1a116c73703761f547f387010c5e090c11686ab0cc506ee38087370c5e1b8400985ef0c0e1aac0dd42438e02213201cc01f04ce1cdc009874d01f21df43eb8531144e2a5422584471ad6277c6b487d510060cec6d2910f14760af419e80391b1618bc6f64181803e28ec16f87d70e6e2a54232801304ce35ac3d0893710ee24f4441824311d2227453b8985000e28440c084cf0682066c29c8e6d1c0a17041eb8ba71bce10046048a5d092a02e42ab84fd1c5e2a044a381d705a61f7c43742678fba458a121c01f00262d6401f82ad011635ac3d04181803e004c00387d51f3e1f341ea8a4d0fba133a0b7c42d083d00660b783eb05e6004c00c808103020cec86382bd04360e3c1cb8c2502b2006a0c0c019010a05bc1f582f300261ac415e82c104ce27447cf833d01fa3f2407c8cb30bba10640c083170a3e18244db89bb127a2dd41474181803e05bc00c8013010a0fac3588267057a0bcc65980fd08320b047cf85dd01f217044e8825d000e2a546438a1114ee35ac7d588e90a72352c52e84e315b2090c234401985e6004c1f5801903020ca434e4269803e2a545478a8108ca43f20e3cccf0262249c40b86cd144a29fc6108a38838b007c54a8a8f15f62a020c0c4b70302179a00cc019221e007c04582f307d60cd41ac83530676084c19e816f06d2004c0038f9f0e461d0c00a8167038e1824134893d16ea0a3c23281c4851f1e34144c9a504771a3419741c795060a3c54541c5803e004c00387b9152a2a3c5408c87151229dc6b58a110f3e2bec0cd893f1e662424155872707c9006617983eb0676004c0e3823b038a00641cb81851f3e1d64699423b85e60fac19d821d0e7a07268878f9e838f0bcc1f5833b0f0e072410e86790c6e19f456b8f9f1ee21344828877482df1a8c17983eb06760c4c0e3816f057a34bc138806500c20a2417983eb06761b7c11d82110c6226b400a87431f3e13443ba431385e60fac351833b0626071415e8387096d0c4e17983eb072e1a8c35486a30d6a056456682f307d60cd419d90c7058a0adc18986ab0eea19a422c853086270c4c5a046df843a1cf459a86951f3e136c6328f708d6b0bcc85b86a9a21e14ba351c9d901fa18c46594181896e09c403081808d3b401c00c4681803e08da00cc38f00320e5a32cc2e3038117e62108956851f007c3918a95066a0cec19e85f8819f033c05b427d8c760a3c43141878316061c2b8827d016d195e13583e70ad918366bb87d30e8a00522bbc0450d720d6400984f50bc203d430a860d08de057c25882490b79085e053847b08e6085a2a3c01f130a29345478121023a0702293c06100ca285454c8527112a16b42a3452792f62a620e1c523063e10640e180fc88932a74258844912763bfc7858f58899f) (ReplayFast.packedGroup 6 0x152c7504677853a0ab416681ca84470f6c11182cd92920b32111c2df10f221ec1ba90630446095c27e881088af19040d0827c87db0ab41728546869321ec1a4847b0aad0d2643d887d1c6e0b94408433193be1d4433b833084eb0644175834904ea2e544ef434986921f243e589df0663115c198853480fb18e431b82eb06aa03c47cc807c8693064417582758cee39e43ea8f43199600520c8c27514661f740c8873d22c109d60c8873d0bea3b0c2244191802605cc51b8349146a1a341d18a390322068451e86090f1a3ca449385730afe2e0c5178e4d18b506460b983f10976021a0b6c3d9023e0de41bb83f907f609d412b878105ce06440b681c10abd0d2651b817300261aa41a486af010e0fb40268a2e8b5f188c1518ffa809b01342d789b0809b2d0c026871713a50fb651e8173145a0e8c2bf8e1d0d22285c29d83ed14011abe25d834982e628cc29b8449069228ba354c1730d5228bc29b808b14651aa61a4808b08911a9e09b8a368d47443c07f90428d3b13dc75c8eec80fb18b403e467f8c7208645c5467da2f217ce79a8014858722dc16188028bd3068c2ce860e8b770d4c74340a98d1e02a2000c2e1000100e63c0803880bb3f6402e423f8d6608fa04cc6310131150e2a185ba8b7b150c2f945b98a8616f22b7c5430b71006e2a1801a891f150c247448d8a861232244c543091112462a184908277150c09d40078ade001a2b4c569000d15ae2b580068bcb235c00345a18b42001a2d2c5a5000d16a62d48006825304a400345638ac6001a096c12d000d04ce09980068b47168c00345a78b4e001a2ecc5e9000d17562ec80068ba71754003459f8ba6001a2cec59f000d166e2ce80068b33166c00344878b32001a242c485000d120e2f2800686bf121c003414d8906001a054c009015101061af8040800300040a646558caa243a014c02911cd19e62bc9016847f08fc71046178c2e36b2326c7e30db5181e7b3818284231ab4108457d89ee15f2012c0250c99159e355856680bf0d5402f45f18782261a211c029084517be01488da8bd7009c42d45e780ca2bda005c0290015175e81f829c865b45e482c41d386aa074a04ccde501310be617c832c85231a7c148406b86a601aa2dac2f31a8115de0fb914e8ae30d4c7ad456d8d72430a28fc51f03050bc639e82f089bb16d45bb413d85f204f2267c633193d083631c820c89771f5c7634497a06e0ab2232c76f02c911264608172888b435414e42139f1e06ea09cc9a501dd03d602280f50426011409c43379eca1abc19b43f186860fc209cc1390d4e3e645d48da0857f15c4003422d81f225cc5519179041e3ffc19b82bf058e1e146b4841b0dd1021e1eb834f14021dbc6b6833d1472021c00383f101f225cc2e085dd22f24354705820f1ffe354c3de833707aa28b4872894905ba43a443c822d1e3d0fc61a78a010efa35b21f6c6b921861f742bb4087869e28046b680870ef90f963508b9b0f0a33da1ebca3d0686060a1ddc4dd18fa1d54163833a866f03e41ac833684371e1431c821b0c6e0eea1e7c6310c6603f21e5c0f91ffd0eee07e833a819f03c4067401f803e0eea1c4c01f1c750e1e00f86ce84c3007c1304367803e25ba19cc01f09750ca600f89b28647007c4d54047803e011a18ec01f1cb90c4600f912c8593007c8894059803e016213ec01f190d09be00f889884db007c2324267803e41b212dc01f1e31024e00f80928477007c4204237803e0d9a0f1c01f144d072e00f8a768393007c4c241bb803e2a3a0c3c01f0fcd060e00f8a948303007c52e4173803e28ea0b8c01f1421059600f8a8881df007c5404057803e004c53b8a9514ba0a742c4823700ae32145264057803e297453b8013046e2a542c4829d00ae25cc077894916b22fe43d08a3b07320bb469a85f309b62a8a077c01f14ee001c2e283690f820f541798803092e28ea02bc01f14ee2a5452e858900260a7402b84650f4224dc59c89730b82407456790150f8209ac46b908304b5015e17680ef00ae2b3c611405781de0bb402b8b3f229631a40b240578302015c81a817302e231a419c8b491e5d015e31e867f175609b417c810f025a0e5402b8f9682e340d40b98c6906722d24841817083030bb459f80ef18d205cc2b8848322463c2c0b84173825a09f446b417196c22e045a481870029059676e813318ba061a03bc41505661c4201cc5570aba05cc787401382e200e403b81c902ca099c0dd801281ab29cc29e8537141a0a6452c40138d7a004c0c1810a8027087c009800701aa26245278a7915062a2c51e82df07361a3430d834315c61e3449389311706220443c887d1b7e20047ba8c0309ee13fc0eb880b0f1e21844378823219a30740cd8ddc81ab004c00390e50626249c06a8579134229cc519868d1b6503560c08a7101aa28ca0c0c53d03021df4505418181aa1df450040d5868608ec5ae4039803e03543a68171149a00e40c0417180ee1cdc7cf8657221d0356009826702ca01dc06a8170830726f4009835305d626e407e8e1b016e0cd418d81831fc105c608589bd0c0a28847ab835305d6434c188831a8217007c3be823681ab1cdc06a85c11f3d035600f873702ca099c06a8a95002635ac56382ed1f3e004c003910f03c609ac76d83990dca04643d084710bd6156a03bc01f0392))) (q (ReplayFast.packedGroup 6 0x205c400815306060c1417f80c9018e009426c83f907f618941ad85ef02e220344328e0f16121a2c369847b08ee10341f6849102ca0a8c5bd41538a060724340830d0efa059447e81e2824f0bf40e4898f0f7e10545b887c107ea074c0b2872d092217141ad88350b0e106406483af024e054c44e41a78002140c0b981bf034d074e3df872d044506fe1aa8680834f0924156864104fa1bac5d783c1000210ac28182dd06320c6c1e481bf034e0a2c0e980e4851745145c0835c844710545b8878a83a70b741e483c10632074c2d38067051645142b1897283a70b7418c85030ade019407c8aa518d622da0dfc08106ba073a014c2dd055a0a7432081bb07aa088c0148173175e0f041aa8d0516d6056c18c831b13da0d740df81d3010202bc00d85a680530f7c1ee83d50f020b740e581c905c20b8c07c8f651b4a0cec0f1833d0402077427c872b0b921ef44a58949119a220c40b84e50b160324014851889f307740808711008e201421280231b8a33340b244e58c4a0d6c432878f04b211dc579446b878234145b580e506360c7c1a989ec8857092415680010a0606ec22b829d0c3a11ac0b2838908560f54179868101f23d944018da50676078c0b9833d04021a3c0ee8c37119110ae000842b09f213ec0dd861d08ae0a74124846b02ca0e2425786f10392263c4a58949189e205c27281e30d1e31b44648b9f0fbe218445c8ea715e6130460344e58efa088c000442b88ae0a742358165049200040dd86f10c3a219c4a5898f053a072c0dd8165071236242e485cb0c3a21f447d8867120e12bc1ee878b0ea6217c45984c504b206cc004842b16f513163c5888d0c3a2bcc6038009081a2f3c5bd868f163112be0e584a78b8a13dc6c4446b861a000220cc17303921efc5b883f50e461cb4248835b06de3bd21fac415101a1efa1f6c973078a0f9c3a0821b1d450f9612b8046878b17642418014861b140c166cdc50d01092622b8001049205cc0e5829d00060f6c60082538efa05c2124c369039605dc29c81708447140c340417790060b0c1fa8ced1add04ee31b80fd16f903ae0c2813a8003190413e81810dd600042d180eb023714840b7811b0a3905be2b490a9000d046e6838cc921de15aa075c5a30f6a13747bf40178b4606ec0758165002e342a075ccb30a1a18e410d8637090617944df40178b820ce42b584a716550006320827d030206ec22b86f10dde072c3758223055a0b3400b829f02de000400a84dd1efe1ed409e80ff18ca14ba000c1cb053a17141ee87c3129221ec4a88801129e23ac40b894b055a06040e4808302ee05c4129817300020cf419f81e304920f1425787b48003220c30e8001132e19d429688391016046c075425385e60f0475b4177839604046a584e309ba112c7bf87b5027a0126659853101fa10644da8049007505be14e85c507ba1f0c4a4881710f6252c15681bb039215cc2bd8baf0cea14b40b988390af6187407585491d22046e32c886681d701bc369825310160d5c5708866802f0b34320827d0302088c15681cb08ae0a742e281bb0de21bbc30e81c90dd6005c23c87bd1296252444188170da603ac2b9857b0f6a2ebc33a8625073205cc414886504b2001417081af060e0c341a080cc81d70ab40dd8479097217143de894910f6205c2ad86d30232093c26e8f7f091a0e543c29083088e05ba00bc2cd0302088c15681cb08ae0a742e2864104fa06ec37886ef0dd60f940b28d0b12a220041f685c51a1607242488b91002e139445f871102362544179846b07aa09bc0bb80eb172d12460cc819512a911ae2e28d0b129221ec4a58c4f12a207245c8801709ca22fc457871107be046c0bb855b01d611ec21589c516f50fb60e485730af61ed45d7862508c20e640b988730f160f7c0ca84d907fa0cfc16943e584460ab41becfc719650b36320827d0302088c15681cb08ae0a742e281bb0de21bbc0e486eb0e461cac1c4872d0d7e0b341be83e50ab615cc2bd87c10f6a2ebc230895107320dbc3c5880109b10f960e585c510f638c21bec6bf053a1cb40e585c503920f7c406835b0af606642ad887b11d2252423542cd83761afc22b829d0e5a0e2439587230c8209f40c08223055a072c2e286f10dde072408c82cd07aa0f7c5b5880d0ea605cc1b7886b06b615ec0cc83af02860df42ab88d911ba220c4008c3d18390df617981c9101632cc0d5821b096d0b3608c81cb053a17140c086eb0f82252c4a4894f12a2220c43d88eb10020b345d785b10bce0de6698873e859b17140e4817306de265c16684611a8e0e643da857310610dbe0b9833d067e0f940f142cd8b8a00044cb84610a5a1e2c40584d91862155a111c1cb08ae0a741668457053a0f6c1b481cb0b8a190413e81bb0de21bbc30e81c90dd621e443d837d04461b1c35783ed0ae615343da839906f1088e22b829d07b6072c2e281c903761bbc378837d102e21ec1b4864104fa187437586d30d52095412b85730af613141ab87b508c2100c08f836f0f16088c25c800d0922272a1bec87b10f21714395872d0d821afc33b857b08c21e2c08f855f0f020df21f6c55907da3a82357c7810aaa0df2354c6d30aae095c27e84c48cef1cac39686bf0ab6047c08e895484470a7415683db0de21bbc30e81cb039205cc16f82230cee21e41ba90630d82) (q (ReplayFast.packedGroup 6 0x3c400080d7002e0a7400e814501de1aac0b98017053a007400080ef032a1a040dec3551e12017a0cac17301de15c404c82fe828b0e8c0c081bb02ca188c1d8869c803b0004077862d002e0a74375801d0d2a365c178873d0cc22cd422c89e70eea08d46aa401d802e0a7417e8274802f0004077801d002e04960598680803b005c3dc80d7000203bc0dd86eb02ca0e240a28249024a00740c386ad032a0b5c3b982c707961a020cac1cb03021ee41c481bb02ca03bc124801d030606f43568589030e134c16c8271032a0e6440483d505e63d9434041bd81de1ab40734195832a20241ea8c52832b03bc795826c803b188c12d86ad01ce06542e083c51a160b5c4a48817037a099c2d485a70f56019c0f9825d0039099e3da80071efe11c420b84a50da6420c3ba824f058e0e5a0dec5630bca1ed431884331efd065635680e7032a04b42f28631082e198410884b10ad10656356856b057e16a42d384170916331c03384cd05b2309a092c2ad000203bc06b8017028a092410f81bb02ca188c1c487b90302072c0e48c9507b6252c4a489511bf6219c43c8801037a1e6c092839907363cac0b9412589f60dd41bb825504f2095c3fb87df10d6242c41b82d30dfe0ff40288195024909260dd8165095e06020a2c165002e06040dd80d7000203bc0e58145055a129c1798cb313b218c41e78ac10bca09242b58483078a09bc7eb424993b232cc31885e505e60f3c05b8025062a09246a2402585e632cc4ec8025170226fc1e2844b15dd096e7be87b10493169c7bf41bf84020cec1e78786828b005c3dc800101de000c0df8144837b060c2c48310828b326c31981d281cf18cc66f405585560a1a00bc001002e09240b840178776060c00080ef0202005c0b98af5034d005e0e5819b02020eec0c181bb01ae000407781c90dd60bf41a0825b055a099c3d680e71a8e0f5400b82f3037a252c4a481650712220c40b8623028a301402a414589260d746f540e78776060c12d82ad000203bc0a281cb0336072437583c901ce12742d885a30b8a2e441c4862d0d2a0bec79e426784b60ab40dd800101de0eec0c182fd02021bac44d8b39002e263c6338164802f072c0dd83d5037a05948ae85a3002e3e0212dc1bb000203bc1dd81830682072c0cd80d70dd6369c1ed839b113a226c5db8879167205941ba862d17d21a54360866117b61f0c21a848b0671051600080d707760f4c0b983410946072c0cd818301de072437583c9028a01541418b870f5905160b983410ae6072c0cd8101037604fc0a287b504ce3dfc21e8be90a4a059473d88f91c66038c0588bb707aa0e5c25b82bd1faa096a133c173055a369c1ed889d10f2099a1e9c4a3030603bc0e585f1055a0f6c14583d3028a054473b43d383920f4c142805487a70f6c07781c90516015444282791e210eee00080ef0dd60eec2b983d30202069a1e9c3d301dd0eee00080ef0dd60eec1e9c23102e10eee00080ef01ae1bac13f41898d5a0622145c34b011e078a13fce2f193a02e4477817304da0d046f340d7800203bc375827f01ae38bc4778c9c81cf0e641d887b50305035e073828b01ae00041dd80ee87930eb41d780548777000c1568237037a0eec65940d781ce035c340422382aa263a06bc00101de1ab437583eb01ae06260fa8bc7031219a206bc00101de0f241f5828b0f360a740e580e702e2066c16e81bb0dd605cc13682e105c60d044e981e903e6035c1e9806717d205945db83d507222aac111802481af072409f89a30f1e100c06b812b07c10fae15682df011e05ca1e4c28b01ce000407786eb030609fc1e482ad05be05cc0fa8af521a63ebc00643c9853a17c44e9817102e60d0435681cb033606ec0f985b10f6a0e647bf843d17d219940b2887f176e2ce41ea915d002d0f062f280b687770f3c89342ff81de05cc0fa835308a10a2e07382dd000203bc13f828b02e60b7c156801919660fac1e78335153608da145c27f000203bc04783a30dd610ec28e8f0113322bd423480650a8509fe0738680837b18b465940e781ce0a2c0c040e781ce072c0de8fa302e506f617f80f18342060a073c29d0dd6000407780b30712059416e81bb01ce08742e087bd1296313c0de914701e240c4225877d116e0cec001826f055906f610081bd16f611048188631085e105c20f421d8dae14ba0dec2010d16384c65840e7853a1bac00080ef016605940dd863301ce08040de86630cce1a2c22d8cff1961039e00080ef0dd602cc10e816503761aac31981ab053a1e0416e81cb039207b43308663087207a40f7806702e6000c09f82e3055a03e419d83d5208a263c7d08483129217042ba80e6843b0a7416e800101de06ec3758273043a310c142827f02ca263c4a8880113e20ff419e818f01f22a945758f14843b1aac14e83d507b63d9415680f91006371419d8d550cd225cc5518e8518ca0eec22c8eb104390d761278f7f071d0bfe3cd87810efe3f04151c0190559015602a85e285170004124c0ef0dd608c2111c15b023215cc00080ef039600642a1829d17d20e2401441d3988a1adc56041a79c421a020a9c6d3024f11c42b440298f02171478187bc804b17943188786800310ac12482ad000206ec22b829d0c8209f437886ef0c3a072c0e486eb0052069c17082e3024e252c4a48951189e) (ReplayFast.packedGroup 6 0xc64070806703e2440a01bc2fb03c60d2c01b817085f70cf462f85b105d60bec07084dd00cd0bee696831a85e310c403342d799ea2ac454c42d585fa0a74571830f187a3ec40e882f914550b262e28b3a858f171c3c542c180ce16c429081610f690af635e800103921b2c3f286cc84bb17045f1425187b61f1412e894904a2205c82940d181a20e140b242a9a0ea09bc5e640d18e4a188c2cd85ad030213dc12082730ae61af400081c90552219c44789070d96414c23d8e9d055a0f6c12e82570b9e0342154c2410e361f8c6ac8241055a0b7c5e18172853710b44f742878cea237a141c7af0f660a6c2b4856b15e22e1212ac4850ad1034615681bb00021b3412a86cb0392034423c8547073e348c023427f8d5a1aea122c6b9048909f63c2863d0c7634fa124c57f153d0896096822317561792111c35f0c761b8210bc6391251081e4058ddf0fbd06fe695858f11c906ce02286b308dd06ae033812d0ad5067e0a6856882a71c8c7a9411f825a001a073c019149d02162cd8568810743d4746833480e307d41a9906a80cb1acc0738531079e340407e400180020194042804d030201c43ee8c711f72183427689de80e3020c14e83890dd6000403280851c8206ec0c186f504fe25cc0b886f302ca067c0388c4f023e088c0e481b31212054c1d083db192a214c4a88173100206ac2208aef178e078c1a58193115106ce49f894d02aa1efa0a9c56908e2188c0e481530da6219443082a9036618944288073040e0ed41a58192823f06ec032808302ca021437580011c82060c37a827f12e605c414e8389033e01c462786230392047c4a4895116b2205c4008c4b1346217465b8b7b02a606ae0d58bce82a73a9c0a941ab87420f6c13e81e3069608941fc411f837632543df87bd055a0f5426382f3037e2dea038c6f30dea188c0e48907127a252c08f8c4b192a1efc3de84b900e2130c4d182ad0ff21b4c42e824f1d4e09642b585b516f606ac0db839911f61794440863117ee26a40b9419f92e605c40cf8c710be5067e0c1829d0afe43a437986f50c46072414f82170b9a067c4ac8222842f060c2bf84f7053a07246858d890592252c4a483b1189e21ec2ab8e370492085a13fce41030605940dd81c90b8217748bc859f053a0e24685894b1292313c5ac887b009a06041b384f70afe1d9c1888e370aae0f9c10b8393036a0ad416090290d160bd213ec6ad192a252c4a48c4f007e2dec0b982011d4a328407390fa84f317942b54085800209f403286eb1c81020e3758001010609f4042862d0d2a31c488b8efb1d46005427691570ee90216041868304f9020e37580651c820002032c00101061f8c032808502cd099e74e82ac84bb13dc1ed87c5129221ec2be8348810b00042ed8064810709f4032808501060004742832c849306d4111ccb716f506361aa8cc082cf020c6c680f90561047e49e894b044501962b980010dd601943018601023e121c2d685ab1e9a09f424681830b8206ec2ee91790bbe0a7416a86430eee1dec0b2838905820b1434586231a16252c4a48c4f16b219bc5fc844102e627a429884cf01f9047e00080650c02180c2e085730376072437581810b3e17748bc85df09ee0a740b3824104e60b543bb877b0e46445c0b286230d5603bc377811e82cf1bac7c2829d037609f40c1864302ca0e24685831112920e4c1608ff2823f099c15683db06923a7a046cd5f0799019613c81810ae600040dd81c90dd6019413e80ef09761f8c2cd86ef0de20a7474e8f790f620ab40b9839907b60b7c124811e80cb00040328ba3000202044b987e30561019613c81810ae600040dd86eb0306019413a8167002a190c14f808d02ca0a741c4831104de14bc07c8171031a0b0415a852b08821aac12e860b0ee506360e48cb70319097614f818103921bac355818d0582413a0c6d0e90c4613dc37986f5031a2dec0cf8fad0f79067e37a85cd0b9e01cc388886513463a9c1da8c4b018a065c49f8941102624242a986d2831b13dc47d89590b9a0e4a0b3c0010dd609e40328275030615cc0dd808101fe09740b385b9096206343ee89df0fa106360b2818303760a741c4831105e609bc19d8335040206343d0893d189e34645bd418d873209b468883530fb2199a0b3c1670ae6072409f819f02b6268c0c6826f07e60ab414e880d21d1097607f816704f2000437581830ae606ec0e4825d027e067c0ad89a3031a0f541378331055a0a741d0880d1011097634a862d00ca09d438a85b880cb15cc2fa806500c216e44b9817118e20e8c14e8065030606040dd8015053e190c0b283890c460c44179826f04ba0e3c1cc82971e161fec40487a102e60f7c49e80c7068217444668883189e0c243c084c70cde23fc28c427984f20002046c9df011909e62d6804d04f909d62cc859d00cd09c609985d50ad5099e74e8000813f027c28c426188361042124c4f71bf6219c31586c50d862044448411f911e252c08f42358b361eba08fc37706ea047c08e86c104aa0d6c3e285cd0e2107ce6b4838721e507be5518447172505163da8e5b0a49035e1918972802f14e40e54001802e0a74000801d01ae1bac0a24195953a10d46f28a9d1e2e12c42a1907902b607bc067414581de08c41d181cb01e2060c2bc827f02e103c63eb8ac304c2322200ec017053a))))) (q (q (q (ReplayFast.packedGroup 6 0x114223804108de10fc16d81fe84a71c8c24c42318fc6166c2cf8282841b18b45ea87da83ff33bc38c41f79e7228d205ac29722861b9c05a848883df1f8c2cd805a821f18d439a87030fc61d2c08782410f6e3dfc279911b0d42229a0e7c32500be1c7421c8f008227167c4b940b1867a00f407c81f7008a2a8c4b981131b1a111c0588336839b01144f141c385e63d941f38870830b1e3459d8927125a24942e685cf123a2b7c59c82e11836387c58c41798b3e392c659416f86820cfc0b8822d03c5057650c822d1405054e01e822d1ad904f609e8a0c829717342608556828b167c295413d845a288a094c1dd081d046e1ff81ff07f503fe0e48b8311023a0c18587f51876011a010c2ed004103c602a898e810b167c0424021900611aa00dc11b004203c4010801b0e121d7a00dc11b0042319c0b2829d003605cc326800103760e2431180ff055a0b7c1ed8dd7192a14cc4a5800310ce11c42298bd90aaa05ba08dc11b00422b0c64487130b620a5c4e9412190ba0d6a08dc0210c9a006c38980ff087608c44e9814508a6000c28b40ff80421c4c00d8c9d0462274c3c28e2f09ba2a6c49085ec81bb0b843a740d395de32ca057c44308ea104a010c1a10041012e4008c1c8093075c40587ef10de20a460e819918150086024804b150a006c7d88445147e29441cd864d02f2249c440830901720a7460181d700422ca410f8a7b131a14842d1815d1b8a4102025c0490c9a006c069817301de0ab40e583db009617143e0894b12a2220c400892b1b4e094c0f1404b8036034c0b98049055a0f6c07785a30236148405c816f090a02bc2e087c11296220c4958c9303c605c40258336815f168c28e842d0a42046c26e856b023241540578c410252375c31e826302a5034e00d864d0092034c06e814b07e2140c09e80ff129625244a8888316ea21e44008ab50f1a14f40c282df07b60e6c601906316ae0c241ba81af02420a846ee882310ba1e3c6e08276830b291c5018e690d1a286409b8a4881ff006c326804901a6037409e83f10f821ef46a4909d0e4603fc1918a490d1a3a3c3c68927170614f4501877d03de275c70b916882af110457340ff96262abc2278dc51f8e03fc6168bfd0b7a03f401d8fc282970fc451a8a2d1306000c4a58b750f1a112434686a6827b0fc45728a71148a28cc097839b1a92252c4a8888316ea2004184878d07f61a340828bd281bb0fc42e085c5155e2b945388a45146604bc539868d0c361e34493887910fa154483140d3827a17042d18521009203744a5888316ea006c32683f10f1a02e42d1851d085a012408d814b0a7a055c6488a47140639a434680d3143208345244157946a1a348928a3681bb0f142e085a30a3a10b4290811b0f820f54770804b01ba3a3c2948fd503e5052e5228a33025e0bfa09ec5a30a42006c624856a81bb2b4c6b4835f05350126024829d0c9a29ec3cd853d0a01012626e8f7f00921c0c16082650b6a03a45cb404989ba3dfc3268049039603bc00d8173000206ec18e80dd0b8a052c4a5894911e6205c1798cb31f8e05941c48bef0d9a078c127877d072a16d473d844b0a42148c298813d1b29052e685837d02c9037600d85a30309012600d864d07e201240a5894b16ea1e3429e868b01ba3f1c30b40dd803619341f8878d0d1604c406e82931415037606e813d02ad052e18f80490b8a13747bf801b16a61ef41ea872302960dfc06e81c2829713747bf801b05e632cc1c781cd02960184198863f228e3c92024c31f003619341f88a71039e01244a58b750f1a25143468a1f045e29ca198c6a5162501262e084dd1efe19343e083d505e632cc1c78d35039a16f422584d1154601220e7c64d14e213747bf831f00360fc45578a730d1a1e344968adf0662257c38182c104ca0d248a5875d0ec6073c64c90828693099426e90b51eda18ec79a8488866329c4539868d21d629d218fc01b0b460c7c0c2c0dd0a3a061429040dd96ee14847bf80dd06610c7e2d187030f6a097c7bf406d9d1e01b43c342ff82d2352217dccb30c7232cc286863707ce0fa407e8fb70a69097e0a68007044b0894099914a807b0d3c01e41c38a4239ec0e181610786038c0a541c38e1e3394030814a830b39ec01b412f94f60f6c522401b85fe27dc17d801b04be1ea4097401b9fbe27dc00d8d8f0386168c2d88523085a379418f81eb01fa14c429780b7089606142de41c38036148201bc0071a0e15aa00dc03703862be45bf80e109ba019c56a834906f204c44928b3905d6168c3cd878700360ce4293428d851a04e21a4c0e106610ce6191909914e90cc64bd87b486571e042ae401b85d616dc2d1813d1f06036418c841d0a5614c4632832b003623c2191c5c511a90c6e255848e83870bfc4fb81c30e061ed4097c6110b4616dc075c2eb1372386c77080fd089604bc05b80eb0a5d070e01b82eb063615cc2d685a30b620f1c57a80ef063a27dc56a81e3039605c47ef827306460ab419881c30e7d0cc614e83db0b8a066c0dd8001039205941c4915d09de2edc299894f073e23ac24a432385d60c6c2b985ad0b4616c41e38af513ee072c0b8819b1fbe0a742e28cb3027a070c31f8389088e2e44271804886370bec17fc4dd0019070e5898d3103850bee3da8b3112f500de26e803705d60cf400689f70636) (ReplayFast.packedGroup 6 0x6c01481cb053a0604077801d055a0f6c0038173180205c400b800d067e007e3be81e2801b0074156839b05be0a741ed800d02ca1f0430d81671291005e014805b03960a74005801d055a0f6c00d8181000e05cc600823a801b007400f82ac800f002c00e870305d6005c19e800d00c6169c0a680fb000e1e1c1e28dc9071635f200bc02900160a7400e82ad07b6016c0e58703010a1f044a88801001a169c3da8399110a05c4010806e801b00a400584d7003a016c175801b03021c0c00688950b52005c033817115aa03e41aa91270632269c1af8db6810b0bac2e08787137a18ec1474029805214dc042406f8b4e1c0c03740858016007402d801b148a1a040858003004225ca037c0fb112900a6005801d00b6006c520801f0d02042c00189bd00bd007e88c84d7000500763818225003a169c12f401d932a0bcc7bf8391072a0fa4132801500ce12142d4811e8017016c00d801f0c8202cc0e481cb053a060400e81bb024a1a040b283890c4602142e2857509ee45741288d89129625244a7877d0052233443d881711d6073c05385570afa1c9c366817308f606dc06e800b0fda20dc28c883100de2072059c01f00b6006c04286812002424408580f90166073c1f880f30a6e287c6798a7304621a444968b3b15be170468c8bce81e7295450d8d9b14b21a441644085803e016c00d86810d5602cc08581bd010a000c24b40d18d22286a042ce8505e632cc31883cf0bca021413c83c507ce3f5a042c0850f56009200fc01f053a06ec077805b003603440b2868112e62a8c3be85c10882078c685868f20cd034600d801f0302016c186401f80b6006c00f9000816b04f4010c2c30789007e02d801b209a007c02d801b004214dc00f805b0036045a010c94501a1007e02d801f0036424402d89251672342c010853701e629ca010c9251672016c685801b059a296200fc05b003602d42e285cd0b9e29d452a8a7109ee03cc5398cf30d1a045c493892d124a247456f8b3905ba40a44c783391c3e08040da83d516320cec010801e822f29c44a280a281e7016c00d82cc816b03cc09785cb0b92170402d801b027614dc1f88a5b14ae29646cd80b5145e2cdc34683690f1a249c496815d1706205c56f83dd0e1a01cc08b84c4827704bc079801b0b8214dc09d415d82ba14f441f413d916e03e4100838d0a6904ee52d8a5714b205741ea83db00422902079c12f0b8204f409d853700b60fc400d80f3124a2ce417d90f8827b04bc2e0805b00361eec09d853707e203cc49882fb1002290474a813713f903ce29e878d140a1a2c079412f8b82016c00d8a7514e204f4539868d02ba0f5409783df07ba00842e883f1098e19743c6415d8d1a32dc15c413d80b6006c09e414992e61a0209eca551b8a1a1a09dc2ef05d604ec3c340fb8b4e067a068c10b1435028e0858a1e810b3df412d85a916bd016e00d87e301460604042870300b63de407781730506059430d8e9d055a0b7c1cd823509ee2d8c3c181e3168a08b45fb8170810b006c0518181053a1f8c0dd80d1070a05941c480851d3a0ab412e80fa810b006c0c0808504cd03ee27b81bb0c460f6c00081c904a23a843e2858105ca0b9c4a48817057902160dd81650c460e240008f7902e60b7c1cd80850b3e11c44b986cb02e23d7448340b185e60aa2051c7e3003602c43818f7900b6028c5428a61147e14ec1c28e9d142a2a345288235045a13dc5b18a2a814702c405180fb0a76016c7bc8149062e061410f83430f1a04f4116868d1415052605880a301f63a740f7853b00b63de438186bd0fc6249c496892512622dd4440887915be2ce44008b17021e387c72c878b10be05241a1815d07b604d20aec881156a2e0c29d8a470b661a3430d815d0732059c0ee81ff987619c20a4c5f5145a436c1ed815309ea1c8c4a98148830b07dc150413585be0e6c70a8c02821f435c5248a37102a1efc1538b5681f70a0c05840a380b63de435e801b145e0d0c52b80fb14b22644346878d124e2494498888110f22ce44008e9d14820f6c16f839b180635cc6a4906304f6028a07dc01b00b6295c7bc8a2f021e446409a8a4080b71c0c3f1805a81470dd418481d7014615440a18b1081631f8c00d80b114c20614389853b070a03ec50a41858162006c5308a85070a2a3474e8a511ef228fc0ff8a2b167a141c5b141679102118c43e40fb89ea1aac24c80f90ef63bf46c68ce081631f8c07d8713046a083474e829b1ef213dc12980b10d1613d424c877b1dfa0aec00a917902cd02c60c2878d016241ba0c2c927125a249456f8b39192a292c5248a2d2202263c48e8c1b06860f5416e8201030a0cec00fc0f9003d0a6e07d820d1d3a1c4c3f1801b148229646cd83db21f2252c4a88b75100208c450d8f79053628ba118c34d0cbd083634a87e30e26083207dce9d04620e1400d8f79016a03ec768853b04821a34160c363141509061b18a0c81f713dc667853b01f60a844938241147235cc52542a1862e02c43c642418e4a24b44928adf16722f3c64a84411546280a07dca3708ca292407d878c816b295c52c8a2f1b361a341a18ca321f1016e3d7859b1ef21c0c3f18e9d0c5e2c8c3d7805b19de02d4120429b971a2d5a141c7030e6a18d4371805b8fc6016c1b285b283ff006c53087e30a7613d435c8a1518a2)) (q (ReplayFast.packedGroup 6 0x17420a7c2df16950536003892517ca039a0a3c3a5103d04d60038a4f213604d20a0c0071312293c84d82df073605a464a8d4916e208ac5ab900907f60a9c265886b05a6013c0298ee91cae0fda09fc6e302821dcc15a81a8818f2b5c7db4029800e2a0c3c6892716b21e7c1db89251672205c794858f0b1a25e4014871f068a11f448940a1814224f4479888301f50286558893716722c5c1d8893d1106119c4a18801127e242430e80a1108621ac0638c1d00a211cc0ce8aff0da20414396872b0ffa004416980551db104f602781d905a22fc4187840105c6067442280cc81f709cc0ef8ef91e9a3a5c05c8c130ca5031e43588d106b630740cb853e81432c5c0634023800e1e344928b39162e24c4400892710f622045c18989004603ec1d78d65187a0c1c32880a10286051c3c082e106560fec2ac840707ba17344cd40fb800e2c5c4c4885706b6031e4068df31231008e0038989005e008a051c69f1d9d00be0a78151061d008e1438596803f001c05180230396060c0b981810b122fe449e853902e223cc02b800101de00bc0b28bef003d028e01183f1000e008c0518a55145e295c52f8681018e29841d180131b8a15e4304829514b1031e0038a5f14aa25b41668a590d1a1e34493892d124a2d6456f8b391d1634ac04484151219028e011904b00463784003853712ea29e407d80a2805f0b34011c02f004605cc19f834103c60d8c0b8404b800e060c3298aa90f3d00be1c2802301de059430d8181005e001c0b9818304da012c1848de710fe1414424404b8a26142475c8bf8805f001c1c28023030205cc077818303920b8c017804b084a109c28a86450c9209b43cf8ba11201012e011838502ca03bc017868f03c605cc16f82ad0f02012c0e18007030205cc0c18171018e09b43cf893d119a0532025c1650d1e078c0008647045a001c3c08181030605c408680c717ba233c28c402f82e60b8c1708181039217d409f84250f1e234401781010a8100be0038165027a07240c0842501ba21bc288851505c6060c0b8815703ba077c180802f0f4a250c0cb804a82af0b8c1708b0b11ee2d1418789c1076e17ba09ec00705c20b8c0c085110a2a060c37c864b0bde0ee41878883027905360868518827f05cc0c0813f000e1e040c08183021a1464466813c827f001c0c18513060a0c0c707813d927a2fe209dc00705be0a8a099c591090103261dc85930192379a097c3b703be32ba086c5730afe01fe2cf8973023d006e09f8d2907722ae42cf8b5d044a006a011c0070046295c1c28a590d1a297c51784f500fe043453087dd158e3ee452085731c390436003868d14be1e344928b39125a2b7c2fa896d124e229452d803f148203fc0038a5f1ffa25b45ac8e8b1d8a34a408640ff828a03d458e910480ff0d0c5174023800e0e1407f83a30026333c0118a830c120924003819105be0064523402381fe004c0118609074615fc1c28ccf09ee1f740c8853b158e3f6403f8a028047001c27a80ff07461f740098191152204b42ee8ac717c61854527815f05be14ec2dc8023142612c4514804509cd04b600383d6825315ac08bc12d1572089207fc117070a03fc0948ed10a760b02094c53b14160d0c3c6892716b2001c54180f90ece03d208fc59f09ea183c88a856a822f0e1408f8101022e3b443468240822f0e1407f811f02520d0c08b8a8d0c3626343c6892717062d6401f850f03b63a2c5de8a5106b61fdc43e82e30bde070c7558650822f0d0c1c2878d124e24b44928b7517062d6456f8b3917923a2c07d8117020209045114129800e2a64545861b0d1a0d0c3c68927125a24945c1850f15be2ce4094887d09ee044a094c61b176a04a407c8b1701e904a6094821f02ae3142094c0070c362624514901903fd047e07f83851b7602cc08f868d22e5047e01e878d124e24b44928b7517062d6456f8b3917923a2c29d8a0d022f186c5da8ec508bd03fe1c280fe821b1e4c1ad40ff800e28dc0fb8adb147e28d44b28a3d21ee03e407a80ff045a054c2bf878d1376249c49689250df22d6456f8b39176a2c5c625890c81ff001c51e857f03ee18240438f2880ff0e9c5f2807e81f71a4c0ee84c9124e2e0c5ac88810a1e3a2c5de8df106160d6c2f7861e81eb167c29740f386b203d2059c007116102162cf8aae80df001c54186091561018e29d89fe80b71a3c39f8164805317243958b3a804713dc0ee86930c3a315a005c4fd09fe1fb43f481c100160d5a010c2c30fb222da00bc3c5002d00766988786803715cc2b5401784aa15ac0998014800f0684003400d83ae0c1a005c5c3058d001e00d805b0016001c006801703960a740c081730b8a14e40b880f9224a1df40b2800303c60ab419f82f3003a2cbc077401d8392077400e894b129223cc207401d8d1e077427784f7162e1f0472c810d0f260f5407f8805067621540118858802f0034003800b00b6006c800810b224a000c24b82f3165e1a0407c810b11da0fc47688317124e24b44928b8316ca2ce45e48b17002e17145a9853705920acc1ea8a2f14ae286c52c872f0ea60cec40382010046400a00bcb8314aa28cc5388a1f025229ca006c2eb00b6006c340810b06aa03e46e291270f0d001e00580071782007431787031ad2088c1af873b0dce36dc1938e190eba2c8a003c00b00b6) (q (ReplayFast.packedGroup 6 0xfc1d388fb12922ed459683830ea601cc3c5882710ca002c014879f00b232bc49e893704ee219c4458fdd0286184a014c3a705be1be40088d2b0b1e24dc6f38ba71116050c4b5400b800e060c0b982ad074e072400580110f3e0164657893d017a077c479865480231be45a8400b874e0b7c2c780c31bcd00167fa8005003e002c00887dd09ea0172008c007002628d45418609156224f45ba8011062d002e00380051506411c00585f5150a3fd453e8a3512f200a46fa8ccf14fe1824037893f126e250c4848b3910021b2c70f8d0b2012130c3a985d108f6153c06e88488053001c00f80051506411c00585f5150a3fd453e8a350a0600a444e89491c3e4024017879311a214fc0af8007150625e4523909d05be013e3ca81051f9900be2fa84870b3e00cc2b58117213900a60038005001628d4541803f02be291a00dc78d16763ca449385452111002e003800515063fd45389047001615e400d8b5c8017001c0028a83208e3fd451a8a710016006e76880118efa04e2005c00715062a145ae800b0ae60a940a08a468017001c5418a851bea29fc3048b3b0b9600a2002c0071fea006c00283a300162a2c5398579002618244b389bb141a15b444b400b800e0014009861b0d1a06441d1801b1fea007c281878d124e24b44988b8311022b7c4008bc9002229e4548814d0e1a1e0400583af033216bc183840103ba075c0ae82d28017001c1d1868d0f1a186c009814d124e2e0c548870d126220044968adf102e21ec44080e70d1a0e6c60185af03ae002c40587270dde14b2008cb590c12343c4528a74800b006c7fa800514e628dc0088ed1005e249c3be8292805f001c5458b59007e2fe45588a490ae615e40a086088023001c54583b116ba026c1978a22800b001c00d8ff5003e1a343c6892717062d645e48005153228fc53d803f17f20b5c52885730af2045c2b583c5000e249c54c803f132a2942002c0070d1a1e344928b39125a2b7c4938b591706186c0028a3d146604d420a8bdf15d90016003802f14f20014346878d124a2ce44968adf165a186c5da84150e2221ac3c588930ea624c4400892711022e0c0278051075e066460e81dd17de391418386fd01ba10145e740058d1a1e344928b39125a2b7c596861b176a10543c588251262200449388811706140c00283ad03be3dd477c8b5505c621d43d640058d1a1e344928b39125a2b7c596861b176a10543c58825124e2204281853d02ea0014066801082eb001c509868d0f1a249459c892d15be2cb430d8bb50f1620943a9892f124e140c0ba87810c260d1c6398ae682eb11845c1887d05c6037432a84231546126c2208412805f05d4346878d124e22041dc8b5d0236077401741758d1a1e344938b590c362e0c09a8925167224b456f8b7515da0f7c470416b8b421c1412f4169878a121415f4141802e045c4ca4103800e2a2c5da875310a21a5c45e8a91203e457432d8c1a8037344c00d40a182f62d3a00dc0070206006c7fa801f01421a343c6892717062d645e48141147e00fc16b8bf914a215cc0b4811704e215ac8a585d30cae00520b4c68d0f1a249c5ac8ab10dee00fc52883b10c362e0c09a88811a5214b412581d7101621f418282d518e20cb40a3d14b0cad050610f811b8d1a1e344928b39125a2b7c59689271d8a186c5c18b59026a24c4400814102d60f7c626844d02350506346861b176a2cb45768073076a21cc55f8b5c8143007c050807f890e01fa050cff502062a340a0889d146e0ec44a490090036087c00f80a10d7a057c08740a1876217d42818609150e028455841419fea28dc1d88b5918222a1c01f815f149104d637c879f0502193a094c68d0f1a249459c892d15be249c09483ab1e7d04a65ac83a90d1a186c5da8ec5121a1fcc7164103800e3fd4545868d1532006c10f801f0046001c346878d124a2ce44968adf124e28f408184870b3e04a40a04103800e1af430d868d176a2cb443c8881147a2c5c039886502be04d2011c00715321e344968adf203e06e48458b3a8037051c0118ff51da2007c098892717062d64440801b0c5228aa00dc023028e040c7fa8131124e2d647458ed117062f244988801124a2ce44968adf007e007c0b481751432006c1d8900915d905d65ac8881170618a20b4ca2301362fe20a3c103028e057c51641678f1a249459c879306b60ed479f415f800e0bcc6388f37229600544ca83e704d60e3c07489b90f4e056407a848920ad051e0118a3f1fea2b6c7688a370f1a24b456f892516722ed47fe8a17124e2e0c5c789311002259408186bd06d2439486d83db20123134399410380463fd42fa801f0a06051c081415d901621ba0abc487023d051e3048ccf1da204c4610892712c2229451241038c123fd47688a3f146e28e450b8f2d0f1a2cdc59d81c7124e2494102820317062d6440b8b391ede247c3cf8aff0f7e0db41904023800e3fd4545861b153240645148a3d1da217d400f85030262181c493892d124a24c45c1888116ca2b7c59c88010046001c35e8a8b1452406472284a10c362ed459686eb147a17d42818147149e040c58b84870b3e08942b541038d2e244437e83ad05a21eb477c813d020608ca0a3c0071312051c6e988568047001c5458b831c8a128430d8a99176a2cb480f8a9116761efc6b081750046) (ReplayFast.packedGroup 6 0x14ec41f400d800600140bc800c80530124404400d801a000c0148113036100a600680030bea00a40b9816503020ab4019c17b007e252444e83a705be0724064885307b6325480483fb16e21cc40fe4029801a000c014803280ab27c44c789328067167c0a1853b12e60572014c00309ea167c00690e5005228bc51b8a2d07b600cc7968a3921d201265db857322e100ce51680030066285c3488043821a3872019c0050c5e13d42cf853b140206cc2f48439042100a687280030b3e00342fa8043009200a43c68053007e015444e8949150e288c86b82cf006500a6493892d124a2d644408029007e24e456f8b39177a2ad45248a191496387c34887e08093010c001859f06c6047c0a2852f0b3216741308dc9057d010e87280030b3e003435e80430f1a0124029803f113a252402a9009021d01563488a1b12e6018a029ca4904622862024c0050092000a019d0090065012627a86ab0e023e74317806518e2452c03640438006249c5ac8029021a439a006c003009a0012001c005000604940028c67000700340248003008605ec0b9829d039605940c082ad0b1209b402b8bf9037600041c4893f05e6188c5e88c7b0ff624241ea85c120a61b2c1278471071e06642b44043801a40040248003001a0014320805300aa29cc51980cd12ea291450f83b104621a445ae8927125a24942c9857f16b22b7c59c8ab11c3e1f840218a7480ab0014320800d009214dc0294043822e26540b4804280a728bc0a1896d14aa296450d83b104621a44493892512622d745ac8b391002163c2c685f70bfa2ac468587ad12650126006810a80870bcc4ca8017002a06641f483908053050c01f8a40801b00340148004805b0bcc65989d90c620f3c0f983c0805310ec3558e2f1e96102c4cc80e30c6207ca00fc5a500cd00360c180050d5a10ec7108095159a010c71a806709ce08f474c400b8a7a0572002c0051a26002a002c00d000a0a74005817301de05ec0e4826d0052014c156400d8016007c002804901de0594347829d02e605ec02d826d005a00040dd8389038a2ac457e893d126e250c47988831672200407d90090f7a263c261805505c20032016c173053a078c02d802d0559016e0bd81c9074e00a2024c005001607240bd80ef02e60a741368029055a0124029c2f3230202c4638826f0106005410d8b25046d012600281c902f603bc0b9829d04da00a4156800b003e01240f18cb502be0002024c1c902f603bc01482ad00fe05942fa8503038605c4016800103760e240978caf114a064c57e81c503ae252423c80f0805b31c48a5814722f2416400a852b09aa2c0a014c2df007e0f6c44e89490f823b643df89052012132c15381dd03be3b5a005c005039605ec00583a30af205cc07781c9003e140c0098001063a04ec4db8e47128613fc27e880104da3b345d381dd03be0122005c00b030600140bd826d053a03bc00f8029005a25245ac81950f3d00b600f800501de0a740c1800b00520a740e5817302820ab40169071018e078c7e3805a805b19ac34586351ca6016c049402982f609b40e581730392140c0b2868f005a252c4a4895111062d644008e8b11ea34ac3cf80290cea191c4368829060e0c3c60e82e310e900b60e5841502ca0224347861b0d1605ec13681730a0605040df8ab1127a23cc01681bb071245744c78afd15f60f74583878b0ca6217c0ef81d704b100b60b981cb02820ab40f180530b8217140b581170ad60afc2d2835f1572019c8418ea905b20f54016877280a705cc0bd8ab1128620044a088eb127a23cc0e58141055a10540f1826d0f820acc03b83d510d60bcc3be817103b2066c60e805303be12f43298c150bfd06fe0a082ad02f607240df80008017060c002817b04da072c00581cf1292076a0e7cb59039e44940dd41db800a072c0c1800b053a05cc077817b02820ab48928001196a078c83880c78d421f043de83d50e463bec8bb821708aa086c063414182f600fc1ed8d49113a20ac11d400b800a05ec136829d02e603bc00f850302ca002c1b48141000206ec1c481db156232bc4ad8afd15f624f449b81d7189e2ce459683211a1505060bd826d02e608144a48b5917f215cc2bc8140840b0a740bd8089082a081465a8ab1195e078c49e894303be313c4008b2d0e2221ac1698c1d1db2066c1ea817105e63d92102c29d02f607240dfc1bf0b8217140b581170ad60afc2d2835f090a019c841826f1d5106fe37b86f90dd610540448f550f7a01dc248878b0e460d6c01481bf1286138c4008b4680533a2c47a8d2b08c1002e0b9817b055a002c3768028832b44940004007800e06520ffc0070a8507de00385b8810f001c0434057800e015a0f7c0070a3d0066003801883b7001c13441c5800e07120ecc007181d073e0038328838f001c85941c1800e0c420dcc007205906d60038f068353001c80f41a1800e426a0cec007209106660038d44830f001c4c44185800e2a420c1c007030d05ee003818282eb001c51e415d800e284a0a1c00714bd039e0038a8a819b001c53c40c3800e2a6205ec0070b7d026e00383d080e7001c390406f800e2a0a02ec007145101660038a4e805f342c65889491d4e3432014c61b05be00fc1d3891b11f625246578bb518362cb41c181d71631002e003861b02e6060c0e482ad05be)))) (q (q (ReplayFast.packedGroup 6 0x249456f8b39165a0224049800a8113030c02c878d124a2ce41c1892d15be249c40b821f010e040a040c0891da2024c04085168127000c0108fce8113087c036800305320a24040408780060d4c17589b90f0e3a3c70d827d01fa16ec05b81590135020600183a10f1a2d74493857316b2148428e8d5d085a386c304406d949225a4528811b148d011617e8002807b160c2c2835b1022217486640278b3e09d40cf81aa800b0f8c716400380060014335812d004e05cc1b7833f06821c8c39a873d222e078c049817100020a747e883e91dd60ab2013c003000a35b409b803c800b000c0028191004e1f741a183411fb205c2013c003000a06441f8833f03c60d0406b8170800b000c002802702f605cc14e826d02de0d04036811302e1009e002800302a60d0c0434005800a05cc0018027068205c2013c33d01f225cc55184db004e16f4040817f031604540228d70804f25cc07c833d0bb20cfc4f0804503c500161f88003800a009c3168fdb0005009e0018005074606440138013027600040dd81650c4605ec136869d1d9a393c0c0407789ea0ac40508b20804f000c68980050006009c3168fda804f009c0f7802700ee1a02042c57914a9020e3558e2f087638840b1846f09e207fa03bc027000a000c00983a300320c4c493878d034e1a2c7178f4b18ea058c3c286310c660f3c4ef81ff066a08fc0f940278006064400983a3000a00643be8027030a039c02c805d0736188c16f86910462053457184f7017238bc0a140278efa000c009801903220e8c0028313124e014c3c6868b004e2c7c86f40278d161a4450f8b1f004d00ce0a185370199009e1d385790a6e03445ae400d84ae0dec2aa86d08007003400180270bbe2aba007c3e9001d009e3218004801b00340028027006605ec0b9829d04da2cbc036c165039205ec0dd80010712188c558893f126e242459c90530e4e1b2c58b8d0b131e0aac23d85450ea60374481406586c21ef2027c623124e24945ac881716721e7436585451a1500ce0018c71006500fe29d804e806b1bac794403380662a340618a3f076200340018005009a29842bf853b16ba025450a4033804e0da40068003000a0134019896502ea28dc517857f09ee00d450b869104622d747948927124a0ecc1da88cb10f62ce470f8e59162e059c3c584a1093620d475f8518806b000c002804d006628bc87b8363000500ce0018005009a1aac27a8027001a00cc5808035046e00ec236844b088e00fc00a404f8d2227fa01fcaad158100d602680350166050a01ac035043e00fc2bf853b141e0ec43b38725127a24dc4048883189e2ce41ee83df009d00fe02683b1140a00d452d819312da087c1b4803f053e2aec4418c4f1cda013c4a4895116b221ec4008d2917f22ac487685831346245431288330e2221cc09185cd183a157c082869a809f396468587530b8221442958441035a2dea01fc6ab09ea00548bc88e3089613a4032842f0eb20c6c27040358d5613d431787010106452c7ce86e10eea005426a823d08d900ce0018005009a1aac013800d0066039c52c857f09ee1d9c49b887705e603e46c6801507ce14c419d8973088e0b1410a82b70b820bd42ac8acd0232033a019c00500060d8c013803300ba1a4417980f91b1a00541f3833b12e6080416285c10bf606e2019c005000600341b18101009a009c2fa8033006a1e343488767126e2ce417980f91b1a00541f3833b12e60b142e085fb164d00d62bf892716b22fe2019c96d14360ec4348823116ba249c49289310b06220459c88011c3e2c5c09e8166804f000c6388027055a0014001817302ca0a742fa804d00660602013c003000a01340368573001a009c54680c3147e29447d88a61074e362c34e81d10c46020c54940278006001402686ab00da0034013818702ea039c02c814305be13dc0d0839b010a0fec1fc853b031e0b2c0ae80350d22017462880450896111c17b801503ee058c0e6820903d2091a01ac4f705be1e345718927124a03046b98dbf1672189c3f687fe804f000c002804d00da15cc0068027146e28bc8728b5d0d22285c29d83631401009e002804d0bea01dc16f803f074e32046c58de7129224f449b894103a2009c445808311aa173c02785cd006a296454390d70d3a43a4364814e806b00fc4a49133006a1d4a027c1010a76013a01ac8a3105a0e9c16f80350a7e02ac34e8627040d020e35584be80ef00140268077207901565ac8b39100201546ae406d8006001402684f5001a020c51f8175145a28bc872857f07b63a040368f3281070014001804d001a020c0d88005009a40f416f808921ca00fc58089270f1a013c2bf869d0cda43a2027c03f113a0b7c4b68a0507b6013a041c005000601340068083151a030c5288a610afe387404ac69106c628aa041c00500060134006807705be0224872803f0106252430c862f0d3a366c87c408985be013435584f501ce06840a1839b09ee02145ab83fb0596063c30785c11b120614380914b05e9021644f889b16ea219c59c878d0cda3252041c003001a001403b803f129237a435584f50c1e068c566821d03da33e40334077800a013402c8a49148243942bf8b5d0d220d8c50c406d8b8245c2006c003010a0032031cb59102e1e743658573024d016e2cf853b12e62852024ca590b3e) (q (ReplayFast.packedGroup 6 0x23c00182eb000a021c304806b04260d3c5068a1514061c94775406b8486000a02dc53b028500f62c2858306b601b401e40598afe0212029c48312e500ae0018f4d15d2019a014c003045e0bac27a869f005200ec0518ead052200ac7a6851b1c7a3d843c3867b0ee900ae00182eb09ea1a7c0158639043203b40be89d50c1e1a1461a40298006319c175869f01e600a2002cff5000900a606f83550cfe24d2005c11d0b020e7c779400580520014005802903dd00160108004805300dc002400b80520014010802900161aac040868080a33fc400140379f46000a014c00300161bec35581bd000500862ee87dd00ed002e00280131a26000c00283a300163b44760868d01a9002e304878d1e52249c2bc8b5901ee2912002c0050186068400580290186039c01080358d5a0142014c0050186068400580030186039c047802180ba08c44928b39131e01e40c240058052002c0028a8d14a20084530857f1c3a1a2c348805114550086001808f14561a4470e8579009a29ea002c0030052002c0028a4900f6013452c857f1c3a1a2c29d8051037a2832002c0290016008401a8037000a1e34118868b00a2404450d857f21d1014600182eb03ea0d4c7958ca10216058406d8f1300e232b44ee8c710087363403a40378006002c01a8a41006e07d465086ad01b640ea01ac003004200a4005808f006a19e40028231009a287a002c3db124e2494498804316b22ce44008d5d16ce39644c78005226627c42518d86806b00a44b491011496014c50c892d009e1a4456f86f50de63fbc0b34021800600a400586410d7a18bc3808bbf006a00dc028878d04621a2c50d86630a7600844ff405187b60e84493893100862d644008eed1aba2d9c4b68050806f00a44b48a4100a628642bf84f7124e24945ba869116ba3ca44658b3907660ed472c8b171c3e059c3448757094220e404f8122806b36e40054029806a00dc014805b14c101261ec8b6c805300dc01a8049006e17d4005807900b21a4400180790b3e13d407a83cf00d62864512901107420f6c0144059801619043c6892d124a2b7c59c88d500b2188c60d898f176a0aba02cd0971496260402c4037806a400403d8035001601e4046868b0d22125c01b8003037a27fc50d8a1f0b12336201bc00303ea3cac65086fb036a19a40ce816101ca02f401b408d801601e401a878d124a2ce446a85c1029101ee52490d700f629ca01ac00b006a0226345808080f318bc03c40818b2a000a01ac035001501e664d8002806b000c21d8e211c5e02044ed8573006901b6173878e80b31e3470e8927124a24c40218b59167220046ae898f00a327c4251893280870f6c626402b8c0a000a005c04300de039c346861b0016050c0618059030e00ac3c68927125a24945c18adf167244cc5da81a1192a06a40288f6f084a015427b80050c42102443e40558226022408f859d15710146022806f01ce1a343c68925167232540d4898f0c3624b456f8bb5226624c4400892711962e0c0a1818713e2023427b80050f26188443e878b1046242c17387ed0dfa1094028849f0195010e001802b0016010c53e8a85148e25e484e8a5700aa3b442bb8e3e80ab1e3470e8927124a24c4626859100a9010e015800b00da2a345308a510d1a010a036c02b001601b44be8a4921ae296403c8ed10a76090203cc3a10f1a38744938925126231342c88b59167220041d48d49192a402458783f880db00ac2fa868d0f1a249c5c18ec5179201e4094806d0c1204a42fa868d0f1a249c762806d011b1bac044cc71028a03d48a5844b088e42f407e40798c361a343c6892d15be249459c8ffd124e2e0c5ac813517923b14015800b1482059c089903a80db1a343c689271706186c5ac8135124a3ca43cf8f6f0756270c212835b0a160232015c00b0066002c0448ed10262249c5c18b59179200ac0368079000624b456f8497025202d434040898016042a03cca51038e3872036d00d20e500ae53985650739002e005806d1da200ac037805d00b201e400180e70c36030c0c382390f1a249c496892515be2ce45968bb5000a1d4c6a48c950b821c8c0d4852b0a5e2ae422086730406202c43e82e706a2100c07e863d1bfe025a015c00300da3b443c6892717062f245ac800b047231c403c8089151a29445428a2b0c362e3c70e8d5d01ee15cc2c285830dd6452c290851d0a5a108472281d5101621f4173802b0806036404b84371e6e098c24486e48113002c03c806d1da21e344938b83179224c4400892516722d6404483a1012a3872044ced1124e2e0c5e48925167224b456f8a491432291c7628ffd171e059a03cc48701121482036c00b00da039c061800300de1a343c6892d15be186c4928b39176a01648998931100208e403f821f21a60e640d0809b20120fe4139807880ff000c0f881e71e9a0bc2036c003001601b403f823918e20d4c050868b012e13d479b81f11932005483b81e501b10286022821f0f1a249c4928b8316b221e45e480a1151a2a1430d813507422d9c2b985850b06147421086510bd60b9431081af0a960dea050c9311002249459c892716b20e845b380959aba0f6c1fc83fb0b0a160c4f884610ffd01b610f806c80ff01fc00540898b3e31c482a856a810316845bb400b8102039c061806f019a186c346878d125a) (ReplayFast.packedGroup 6 0x1ae42b9827503821c1c16c8c38805b008c15680550035002e002800f0006060414e82ad07b60e8430d869d0afe13dc77682e705ca0704740893d12861cbc39885cf119a200400587530f16011c4258011084a012c28c8069020e09ea015c3630045009e01380228053065c799402780ba01da011c003001e0014156801b053a0f6c1d0816501de186c0e58057010e078c347809d09de024c0b882272056066c1a5889f113a3ccc4798b59093e206200dc003000a0a7400083891dd500560018005053a06ec1c48c78801f000c0e4400582f6000e7fa8015000a000c020802b007e0252002c00f0142001200ac00f0112000a007c00f000601843468094801f000c768868b00560014033800f002a1f7427a8b7919b601d42f081a50c2a0fbc88a8390801f006c001800f1da10056001802b0519003e001868b000a019c02e800f010201ec6a98015030613ac79a84df0ee212cc039401b8006014476840038036001400c802b0046057402d8003009a009c011c0290046000c0158035220500a601180030056001401691028047000c34c80230a06000c03c80c100060014012878d124e2d64465857f09ee211c625853b005628340148a0e804b019c65989d90c620f3c2f280b7014202b40358024802f1c0431789630156045c07f8033002e0f1415f84a900e900a63928028805b017c35680b5096a2b34036807c8047006c3c6892d15be000c002802314b229846cd9027167619bc2e0844101a5008e01180028053249459c892d15be387c3f0804e804700ac047803b000a00b40268082803701e4001c0030056057402d801b005200c200dc003003600ac0028023011607ba011c02b000605741a780228063000c013401b8036000c01580b303dd009e01581ee8037007c0024003803600ac04b80270c1200ac01891031e5215cc00d800500ce000c2904031845e006a013c0050062006e029801b00b2023200dc08d004e333c304807f0056440c061801a811b009c304807f011a00ac340811f0ae6440c4dd40c1805641a2046c027199e182403f802b2206055c01580c30271009e046802700b301fc015910300b22d744dd82850262249c5c18bc9124a2ce44968adf076a018404a80c120d102560158b0080c300ac394405980b2447a013c005022e031c013806104ca0252063c02b011a1a02060cb1715d902ce04c802b01473a3c059408d80fe001400f802b00ce3a3c07489b903e6021605b812b0165007e033816b022e01d45c08095002e099400f407f80fe001402e8d5300ce003c015867d0d0101fe02980a300a2333c060801b00ba01fa00dcccf00562a1453f901b010a006a03fc02b000a019c0618dbd042601fc04688fb1292306c653898e81873ca43c68573124e17e428e40c1800a02c6033805d001e354c1e285f280f73d3403d40a38c120146002801d80ce01740288cb301d218ec058833501460e02001c01d000502f61458002816b062400140b381d6000a058c27d000502b60e98002800f001c00140ab977e000a051ce1b000502862b38002811f023c001409f81b2000a04dc8030005026611c8002812f02b40014095a28a000a046c36b00050206461800280fb12b400140759e16000a022c045107501be02282e880db0384001406b862a000a034c04503c1019e176800280c30ef4001405f83ea000a02ec353000500ae01580538026006400240338006060c176862f022e258c03a8111078a1b7415f402b805600cc002404194361a4452c40338006026467c818c8057017c0298033000a00ac001800500ce014c037804100da017473489251672030c0668b5307aa200a029c05300bf0014021c00306aa0bb445b8da501f2003c02140599da215fc2c1896d1436295c0408a59013a13bc0b3402b80063f3c4fb8297077e00aa029c041000a014c54285d7124e2d64800805f00cd014e020805900a5017e00180df0a422a742b98437136e3c2c0ff84ad00c2056c67281fa80b3000c002806900b21a7c03e805e80b301640018355000a0bb46d28ce707aa18248488bd113761c94046406980060d547c5800480a70104029405f83f20fa42b0405380060d54002806705da0b346d2805f00a64112033c00301be3c5c29185a50b4210b403384ad03d617942f3404180060014176877d00d20102028c00303ce0be2010c0210d010016002806b22060cf4028809180060bac63a89df13f23ecc351833480d700dc028cff500a101060018c510d720102028c00500d601440389102811b0d345114081869a286a038c003058621c2028c00300d60014028834f0aee0572028c003010201ac1758005067a15dc04686ad00a23cac0fa8ca112fe01c41e7819d036a05841078d4f00ce09fc22e824c811b000c002806b0aee01fc0468003000a01ac2bb8dbd00fe020404880051b7a087c1a78a03141628141ed83a10c3615fc40487a10d3a3a04397893d05ca17042e78c4f196e2b9a048c003000a15dc03f80030aee31c40a280550cfa110410989fb1f6502363468085869e282a040c06b000a0cf403b407f869e283203dc0030c0a08e410581e7012e0b64122407780060bac638823900fe0c6404d82d9048a082c048406d869a0172035c06b00d901d6355813e80db000c0028177220501ae002806d069e042c001815d05d601aa036c10b0006))) (q (ReplayFast.packedGroup 5 0xc0028015002e06042bf84f700220da40048641053a059400581bb00020e2431180651e822f4412485cf0b9a24f449f83d507ba2334484809b0ea61a2436686cb02e222ac0db847308f601bc05f84290a31005e002800300120a7400a801700020e2463d804d0395005e6dc8008802b002400880170049004600182ad0036002e03c80098006002c1b4816501de0a740088171003e008c0f180150302003c002861b0d1e13dc2bf801d02660d2c277809d0052009c230835b0a5a1e2c41988b50f26173c4a5894910ce2d6443d8e370072029c0228009197e11fa014c00f000a027430d83df02aa1e2c3a9893d128611844598c4f10ce0ed40cb80c51036029c0548044803b3964397894b1292313c43d814b0cdd0056002800301de0a740b2802303c613bc04e868f003e0074008800b0132000c002800f06d20594077861b053a028c0dd8001071200542c2858300520d6c2e7885d005d00560018005037603bc14e8165136e005449e85c11cc500a6002800f0b0a160c230835b0f1621742e6802e80470074011800a804f00141da8028804701746388d530cf9007e0028003003a17d4005806702ca03bc30d829d0b3e03fc01181bb00020e241ea83df07ba018c47d89491a1617442638bb516f61a3c10081e300ba0cca00ec003000a03bc0e5801d0af20a742e2801500ae002c008806701d226e4747809f010900760028003002205c400e81e3069603bc14e816509de027434781cb00160da400f8003000a003c0b280ef0c360a740dd80010712009c1ef81930b962f440a8802f0b1a0482013c003000a0a741c4800103760594077861b004e26dc00a893d127e172447989090f16316c365888d1905009e002800f0b1e1634312846110ca1e2c2e4802e803b000c00281cb001603bc14e80270af2171400a801d00ad007e00f8056804f02c400540118016010c0084023800600140b2859f01fe06ec0008389131e018c4a44011800a000c0e580ef0efa024c0c080570b12384c00a400b80060014007802702e203bc14e81650016078c04e868f00460ab400d83db0742186c0088181026600ac2bf8eed03823a044a1872f0b9e2004454402b800600b2008c003000a003c0b8834b01de0a74277868f0d7a0ab41ed83a10c36055c01581c11d022d9c799872f0b82173c49e8943032e14ac3c588f3189e2004008844107f2193c11086728057003c002834b09de02741ed83a10c3615cc2c285830a3a0d6c29684210f26252c4a4894f12a223cc43c88011c8a01240ea88a9101602bc01e402780e2008a005c00300560ab400d816501de087c01381710016008c00184f5023e) (q (ReplayFast.packedGroup 3 0x1c0b88003000a003c0e5819b001602f400483a30af2059400981bb0c46000400c808f055a078c3d183a1127e24dc4a18909111621dc400872715a225dc491816d0ea60b440088781001a202a008c00f0006004400a847b122a047440d837b01760f9200ac55d06e61b42008c00305ce0b941b8804708f61572005c009006e00240108003000a003c004801300320ab41d0850300020e8c0b281bb039615e43ce893f12121c9c4a18801126e21dc445893d105e23cc077800b03c6024c3478eb502e2316c0ea834b033625dc491842102da1d4c114882d1156202c29189f50172157405281088017002402e80908013) (ReplayFast.packedGroup 0 0x3fd40048d130012000401b80208003000c004800b0746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451234 : (runProg 6 (evenMask 217) (s2451234,get4 s2451234 0) p2451234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h64 h91 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2451234 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z4016,Z898,Z898⟩,(R (R u32 Z1613 32) u64 64),Z2463⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,(R Z2641 u123 123)⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,Z1274,(R Z2086 u43 43),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2336,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3408,Z35,Z35⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3619,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R u6 Z1924 6),(R u120 Z2680 120)⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,(R Z1321 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2804⟩,⟨⟨Z772,Z3948,Z772,Z772⟩,(R u32 Z1485 32),Z2360,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1746,Z2541⟩,⟨⟨Z431,Z3690,Z431,Z431⟩,(R u71 Z1152 71),(R u7 Z1971 7),Z2704⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1387 32),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z826 65),Z3974,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,(R u100 Z1832 100),(R Z2588 u122 122)⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,(R u57 Z1225 57),Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2304,(R u120 Z2892 120)⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,Z1549,Z2416,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4024,Z925,Z925⟩,(R u1 Z1649 1),Z2471⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z548,Z3806,Z548,Z548⟩,(R Z1292 u58 58),(R u44 Z2121 44),Z2784⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2341,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4046,Z963,Z963⟩,(R Z1715 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R u120 Z2684 120)⟩,⟨⟨Z610,Z3860,Z610,Z610⟩,(R u91 Z1353 91),(R u107 Z2214 107),Z2819⟩,⟨⟨(R Z790 u96 96),Z3958,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1490,Z2365,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3483,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R u100 Z1775 100),Z2557⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,Z1158,(R u7 Z1977 7),Z2713⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,Z2281,Z2844⟩,⟨⟨(R u65 Z834 65),Z3978,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,Z2390,Z3246⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3534,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4135,Z1043,Z1043⟩,(R (R u100 Z1847 100) u108 108),(R Z2593 u122 122)⟩,⟨⟨Z473,Z3759,Z473,Z473⟩,(R Z1237 u27 27),(R u100 Z2042 100),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R Z2323 u105 105) u125 125),(R u120 Z2899 120)⟩,⟨⟨Z875,Z4002,Z875,Z875⟩,(R u91 Z1572 91),(R u107 Z2421 107),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4029,Z931,Z931⟩,(R u1 Z1659 1),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3595,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1904 u69 69),Z2656⟩,⟨⟨(R Z575 u108 108),Z3817,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1303,(R u44 Z2128 44),Z2788⟩,⟨⟨(R u32 Z742 32),Z3940,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1477 u125 125),Z2346,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z976,Z4054,Z976,Z976⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z402 65),Z3644,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2688⟩,⟨⟨Z619,Z3864,Z619,Z619⟩,(R u91 Z1365 91),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2824⟩,⟨⟨(R u1 Z802 1),Z3964,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1494 32),Z2369,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3501,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z4089,Z1013,Z1013⟩,(R u107 Z1783 107),(R Z2565 u58 58)⟩,⟨⟨Z450,Z3725,Z450,Z450⟩,(R u32 Z1174 32),(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,Z2289,Z2849⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,(R Z1531 u96 96),(R Z2404 u43 43),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3548,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4140,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3776,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1252 121),(R u120 (R u100 Z2049 100) 120),Z2760⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,(R (R Z2328 u105 105) u125 125),(R u120 Z2906 120)⟩,⟨⟨Z882,Z4006,Z882,Z882⟩,(R u91 Z1578 91),(R u107 Z2427 107),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z4034,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4167,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1914 6),(R u100 Z2676 100)⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R Z1317 u122 122),(R Z2142 u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u32 Z755 32),Z3944,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,Z2356,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z4058,Z985,Z985⟩,(R u100 Z1731 100),(R u121 Z2529 121)⟩,⟨⟨Z421,Z3665,Z421,Z421⟩,(R u71 Z1144 71),Z1958,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u44 Z2236 44),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z811 1),Z3968,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2377,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3512,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1826 100),Z2573⟩,⟨⟨Z457,Z3737,Z457,Z457⟩,(R u120 Z1202 120),(R u71 Z2000 71),Z2733⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1409 91),(R Z2299 u61 61),(R u120 Z2887 120)⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,(R u32 Z1537 32),Z2412,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3557,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1866,Z2624⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3784,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z2771⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),Z2332,(R u120 Z2910 120)⟩,⟨⟨Z892,Z4012,Z892,Z892⟩,(R (R u32 Z1609 32) u64 64),Z2439,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z4018,Z902,Z902⟩,Z1640,Z2464⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨Z538,Z3801,Z538,Z538⟩,Z1275,Z2117,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2337,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z4042,Z953,Z953⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z377 1),Z3620,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R u100 Z2681 100)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1349 91),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2806⟩,⟨⟨Z778,Z3951,Z778,Z778⟩,Z1486,Z2361,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3469,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z997,Z4081,Z997,Z997⟩,Z1758,Z2548⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,(R u71 Z1153 71),(R u7 Z1973 7),Z2706⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1388 32),Z2276,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z828 65),Z3975,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2384,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,(R u100 Z1835 100),(R Z2589 u122 122)⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,(R u57 Z1226 57),Z2011,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2306,(R u120 Z2893 120)⟩,⟨⟨Z868,Z3999,Z868,Z868⟩,Z1550,Z2418,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z926 91),Z4025,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1650 1),Z2475⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨Z555,Z3810,Z555,Z555⟩,(R Z1293 u58 58),Z2122,Z2785⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2342,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3418,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4047,Z964,Z964⟩,(R Z1716 u36 36),(R u57 Z2506 57)⟩,⟨⟨Z391,Z3635,Z391,Z391⟩,(R u7 Z1124 7),(R u70 Z1941 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,(R u91 Z1354 91),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2820⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,Z1491,Z2366,Z3200⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3491,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,(R u107 (R u100 Z1777 100) 107),Z2560⟩,⟨⟨Z442,Z3708,Z442,Z442⟩,Z1163,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1392 32),Z2283,Z2845⟩,⟨⟨(R u65 Z835 65),Z3979,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1528 u96 96),Z2392,Z3247⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4137,Z1045,Z1045⟩,(R (R u100 Z1849 100) u108 108),Z2594⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R u121 (R u91 Z1246 91) 121),(R u120 (R u100 Z2043 100) 120),Z2753⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1429,(R (R Z2325 u105 105) u125 125),(R u120 Z2900 120)⟩,⟨⟨Z876,Z4003,Z876,Z876⟩,(R u91 Z1573 91),Z2422,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z933 91),Z4030,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1661,Z2485⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,Z2662⟩,⟨⟨(R Z577 u108 108),Z3823,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,(R u44 Z2130 44),(R u120 Z2790 120)⟩,⟨⟨(R u32 Z745 32),Z3941,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),Z2348,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z4055,Z977,Z977⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R (R u91 Z1370 91) u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z804 1),Z3965,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1496 32),Z2371,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1017,Z4114,Z1017,Z1017⟩,Z1784,(R Z2566 u58 58)⟩,⟨⟨Z451,Z3727,Z451,Z451⟩,(R Z1186 u56 56),(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨Z656,Z3897,Z656,Z656⟩,(R u91 Z1403 91),Z2291,Z2850⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,(R Z1533 u96 96),(R u107 Z2409 107),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4141,Z1057,Z1057⟩,Z1860,(R Z2618 u59 59)⟩,⟨⟨(R u107 Z504 107),Z3778,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 (R u91 Z1255 91) 121),(R u120 Z2051 120),Z2761⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,Z2329,(R u120 Z2907 120)⟩,⟨⟨Z884,Z4009,Z884,Z884⟩,(R u91 Z1579 91),Z2432,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z4037,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨Z368,Z3614,Z368,Z368⟩,(R u70 Z1103 70),(R u6 Z1915 6),Z2677⟩,⟨⟨Z584,Z3833,Z584,Z584⟩,(R Z1318 u122 122),Z2161,(R u120 Z2794 120)⟩,⟨⟨(R u32 Z758 32),Z3945,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),Z2357,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3452,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4060,Z986,Z986⟩,(R u100 Z1733 100),(R u121 Z2531 121)⟩,⟨⟨Z422,Z3668,Z422,Z422⟩,(R u71 Z1146 71),(R u7 Z1962 7),(R u100 Z2693 100)⟩,⟨⟨(R Z630 u69 69),Z3875,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u44 Z2239 44),(R u120 Z2836 120)⟩,⟨⟨Z814,Z3969,Z814,Z814⟩,Z1506,Z2379,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3515,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1828 100),Z2577⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,(R Z1210 u96 96),(R u71 Z2002 71),Z2738⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1410 91),(R Z2300 u61 61),(R u120 Z2888 120)⟩,⟨⟨Z858,Z3993,Z858,Z858⟩,(R u32 Z1538 32),(R u107 Z2413 107),Z3296⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3559,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4146,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1869,Z2632⟩,⟨⟨(R u107 Z513 107),Z3786,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1261 121),(R u57 Z2074 57),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),Z2333,(R u120 Z2911 120)⟩,⟨⟨Z894,Z4013,Z894,Z894⟩,(R (R u32 Z1610 32) u64 64),(R u44 Z2442 44),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4021,Z905,Z905⟩,(R u1 Z1644 1),Z2469⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3803,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1277,(R u44 Z2118 44),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2339,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z4043,Z958,Z958⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z379 1),Z3629,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2682⟩,⟨⟨(R Z602 u5 5),Z3858,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1350 91),(R (R Z2168 u105 105) u122 122),Z2817⟩,⟨⟨(R Z786 u96 96),Z3952,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3470,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z999,Z4082,Z999,Z999⟩,(R (R Z1768 u36 36) u43 43),Z2553⟩,⟨⟨Z434,Z3697,Z434,Z434⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z2707⟩,⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2278,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2385,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4133,Z1039,Z1039⟩,(R u100 Z1837 100),(R Z2591 u122 122)⟩,⟨⟨Z469,Z3757,Z469,Z469⟩,(R u57 Z1234 57),(R (R Z2034 u36 36) u56 56),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2311,(R u120 Z2896 120)⟩,⟨⟨Z872,Z4000,Z872,Z872⟩,(R Z1560 u27 27),(R u107 Z2419 107),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4026,Z928,Z928⟩,(R u1 Z1653 1),(R Z2482 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4157,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1902 u69 69),Z2649⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,(R Z1294 u58 58),Z2124,Z2786⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,Z1468,Z2343,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z4049,Z973,Z973⟩,(R u100 Z1721 100),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R u70 Z1944 70),(R u120 Z2686 120)⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,(R u91 Z1356 91),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2821⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1492 32),Z2367,Z3204⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3495,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,(R u100 Z1778 100),(R Z2562 u58 58)⟩,⟨⟨Z443,Z3710,Z443,Z443⟩,Z1164,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1393 32),Z2285,Z2846⟩,⟨⟨(R u65 Z837 65),Z3980,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1529 u96 96),Z2396,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4138,Z1048,Z1048⟩,(R (R u100 Z1850 100) u108 108),Z2595⟩,⟨⟨(R Z496 u43 43),Z3763,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1249 121),(R u120 Z2045 120),Z2758⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R Z2326 u125 125),(R u120 Z2902 120)⟩,⟨⟨Z878,Z4004,Z878,Z878⟩,Z1575,Z2424,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),Z4031,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1670 65),(R Z2486 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3603,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4165,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1909 6),(R u120 Z2674 120)⟩,⟨⟨(R Z578 u108 108),Z3824,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1307,(R u44 Z2132 44),(R u120 Z2791 120)⟩,⟨⟨(R u32 Z749 32),Z3942,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1479 u125 125),Z2351,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4056,Z978,Z978⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1139 71),(R u70 Z1951 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,(R (R u91 Z1371 91) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z806 1),Z3966,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1497 32),Z2372,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3509,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,(R u107 Z1786 107),(R Z2567 u58 58)⟩,⟨⟨Z453,Z3733,Z453,Z453⟩,(R u120 Z1193 120),(R u71 Z1997 71),Z2729⟩,⟨⟨(R u70 Z661 70),Z3898,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),Z2294,Z2858⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,Z1534,Z2410,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3553,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4142,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1863,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z506 91),Z3780,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u120 (R u100 Z2054 100) 120),Z2762⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),Z2330,(R u120 Z2908 120)⟩,⟨⟨Z886,Z4010,Z886,Z886⟩,(R Z1584 u96 96),Z2435,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4039,Z947,Z947⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z370 1),Z3615,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R u6 Z1921 6),(R u120 Z2678 120)⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R Z1319 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2796⟩,⟨⟨Z761,Z3946,Z761,Z761⟩,(R u32 Z1483 32),Z2358,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3456,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z4061,Z989,Z989⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z2700⟩,⟨⟨(R Z631 u69 69),Z3876,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u44 Z2242 44),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z821 65),Z3970,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2380,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3517,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,(R u100 Z1829 100),Z2583⟩,⟨⟨Z460,Z3741,Z460,Z460⟩,Z1216,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1411 91),(R Z2301 u61 61),(R u120 Z2890 120)⟩,⟨⟨Z860,Z3994,Z860,Z860⟩,(R u32 Z1543 32),(R u107 Z2414 107),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3560,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4147,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1874 u5 5),Z2633⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3787,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1269,(R u57 Z2081 57),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),Z2334,(R u57 Z2926 57)⟩,⟨⟨Z895,Z4014,Z895,Z895⟩,(R (R u32 Z1611 32) u64 64),(R u44 Z2448 44),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u27 27),Z4023,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1647 1),Z2470⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4153,Z1079,Z1079⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u44 Z543 44),Z3805,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1291 u58 58),(R u44 Z2119 44),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z729 71),Z3934,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2340,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z962,Z4045,Z962,Z962⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3632,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨(R Z606 u5 5),Z3859,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1351 91),(R (R Z2169 u108 108) u122 122),Z2818⟩,⟨⟨(R Z789 u96 96),Z3957,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1488,Z2363,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,(R u107 (R u100 Z1774 100) 107),Z2554⟩,⟨⟨Z437,Z3701,Z437,Z437⟩,(R u71 Z1156 71),(R u7 Z1976 7),Z2710⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,Z2280,Z2843⟩,⟨⟨(R u65 Z832 65),Z3977,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2386,Z3245⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3531,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4134,Z1041,Z1041⟩,(R (R u100 Z1846 100) u108 108),(R Z2592 u122 122)⟩,⟨⟨Z472,Z3758,Z472,Z472⟩,(R u57 Z1235 57),(R u100 Z2038 100),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,(R Z1427 u96 96),Z2317,(R u120 Z2897 120)⟩,⟨⟨Z873,Z4001,Z873,Z873⟩,(R u91 Z1571 91),(R u107 Z2420 107),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z929 91),Z4027,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1655 1),(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4159,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1903 u69 69),Z2651⟩,⟨⟨Z564,Z3816,Z564,Z564⟩,(R Z1295 u58 58),Z2126,Z2787⟩,⟨⟨Z739,Z3938,Z739,Z739⟩,(R Z1476 u125 125),Z2345,Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z975,Z4052,Z975,Z975⟩,(R u100 Z1722 100),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R u70 Z1946 70),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,(R u91 Z1360 91),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2823⟩,⟨⟨(R u1 Z798 1),Z3963,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1493 32),Z2368,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,(R u107 (R u100 Z1780 100) 107),(R Z2563 u58 58)⟩,⟨⟨Z448,Z3713,Z448,Z448⟩,(R u32 Z1168 32),(R u71 Z1991 71),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1394 32),Z2287,Z2847⟩,⟨⟨Z840,Z3981,Z840,Z840⟩,(R Z1530 u96 96),Z2398,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4139,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R u100 Z1851 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3775,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u121 Z1251 121),(R u100 Z2048 100),Z2759⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,(R (R Z2327 u105 105) u125 125),(R u120 Z2903 120)⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,Z1576,(R u107 Z2425 107),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4032,Z937,Z937⟩,(R u65 Z1673 65),(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4166,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨(R Z579 u108 108),Z3825,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1312,Z2135,(R u120 Z2792 120)⟩,⟨⟨(R u32 Z751 32),Z3943,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1480 u125 125),Z2355,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4057,Z980,Z980⟩,(R u100 Z1730 100),(R u121 Z2528 121)⟩,⟨⟨(R Z417 u105 105),Z3663,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1142 71),Z1952,(R u120 Z2691 120)⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u44 Z2235 44),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z809 1),Z3967,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,Z2374,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3510,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,(R u107 Z1789 107),Z2570⟩,⟨⟨Z454,Z3735,Z454,Z454⟩,(R u120 Z1196 120),(R u71 Z1999 71),Z2732⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),(R Z2297 u61 61),(R u120 Z2886 120)⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,(R u32 Z1536 32),Z2411,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3555,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4144,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1864,Z2623⟩,⟨⟨(R u107 Z507 107),Z3783,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2070 57),Z2770⟩,⟨⟨Z709,Z3924,Z709,Z709⟩,(R Z1451 u61 61),Z2331,(R u120 Z2909 120)⟩,⟨⟨Z889,Z4011,Z889,Z889⟩,(R u32 Z1601 32),(R u44 Z2436 44),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4040,Z951,Z951⟩,(R Z1687 u105 105),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3616,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R u6 Z1923 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,(R Z1320 u122 122),(R (R Z2165 u105 105) u108 108),Z2797⟩,⟨⟨Z769,Z3947,Z769,Z769⟩,(R u32 Z1484 32),Z2359,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3458,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z991,Z4062,Z991,Z991⟩,Z1744,Z2537⟩,⟨⟨Z425,Z3689,Z425,Z425⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z2703⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,(R u32 Z1386 32),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z824 65),Z3973,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2381,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,(R u100 Z1831 100),Z2586⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2745⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R Z2302 u61 61),(R u120 Z2891 120)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,(R u32 Z1544 32),(R u107 Z2415 107),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1875 u5 5),Z2639⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3789,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1272,(R u57 Z2083 57),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2335,(R u57 Z2927 57)⟩,⟨⟨Z896,Z4015,Z896,Z896⟩,(R (R u32 Z1612 32) u64 64),(R Z2459 u64 64),Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451234 ok2451234)
