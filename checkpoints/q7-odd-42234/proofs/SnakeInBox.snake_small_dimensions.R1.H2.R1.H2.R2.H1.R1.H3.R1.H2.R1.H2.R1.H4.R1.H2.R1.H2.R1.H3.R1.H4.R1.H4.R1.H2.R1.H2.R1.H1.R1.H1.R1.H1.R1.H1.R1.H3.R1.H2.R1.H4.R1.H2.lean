import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044871) (lf 155653) (lf 155653)) (lf 1053937981860438178) (lf 15369576645) (lf 1941613)) (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 1269787) (lf 15436054630) (lf 1269787) (lf 1269787)) (lf 12953526425) (lf 16711884953) (lf 3260685)) (node (lf 88255274378863047984037892) (lf 11732417495893935505438) (lf 128108474425509) (lf 57349))) (node (node (node (lf 1089541) (lf 12885426193) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 118211393151171) (lf 131957302001836)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 1466515) (lf 16174948559) (lf 136904768684216)) (node (lf 4228128799) (lf 1531963) (lf 12913148743045081579550) (lf 3244315)) (node (lf 56627600613411) (lf 140200551866543) (lf 60480052314150) (lf 12885426181))) (node (node (node (lf 1630343) (lf 16643981329) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 43985364615176) (lf 132507192058063)) (node (node (lf 12147925139) (lf 13422510152) (lf 12147925139) (lf 12147925139)) (lf 828761849185206420) (lf 51682885648454) (lf 69827176415294)) (node (lf 1318945) (lf 1548349) (lf 14966988961) (lf 3162419)) (node (lf 26940786663461) (lf 106115691323553) (lf 128108608659657) (lf 16643981317))) (node (node (node (lf 1417361) (lf 136349643374616) (lf 1417361) (lf 1417361)) (lf 62125695672361) (lf 5167996997) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 15301640282) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 16711885015) (lf 1157564758855909568)) (node (lf 11208532131) (lf 95509714830349899919622172) (lf 15369789603) (lf 3342667)) (node (lf 8560081976655523119240) (lf 13356277955) (lf 132506789159081) (lf 12482723847)))) (node (node (node (node (lf 548899) (lf 1015815) (lf 548899) (lf 548899)) (lf 3288703013) (lf 56629748359235) (lf 68727060930637)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 14966972619) (lf 811091)) (node (node (lf 50031738707987) (lf 1917052) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 549490837693284378) (lf 3211535)) (node (lf 99517413499043) (lf 12953575611) (lf 130307497435301) (lf 139269))) (node (node (node (lf 565253) (lf 14362001425) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 7896134315035445444742) (lf 62129856897071)) (node (node (lf 3422773267) (lf 12483264570) (lf 3422773267) (lf 3422773267)) (lf 33538661834789) (lf 5839151171) (lf 8389615675)) (node (lf 6375596055) (lf 4501284810151336230954) (lf 17114587343) (lf 3277089)) (node (lf 10847144907794593103878) (lf 9371810785588751483038) (lf 131407277777063) (lf 14362001413))) (node (node (node (lf 110512261243017) (lf 17046683665) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 7969930299079227113608) (lf 140203773485287)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 12416606359) (lf 423386199232135190) (lf 1153061708313116862)) (node (lf 10625612834976808796176) (lf 33539064504365) (lf 1712289) (lf 3309885)) (node (lf 216195324652584968) (lf 9445602264933595545760) (lf 132506789404841) (lf 17046683653))) (node (node (node (lf 385041) (lf 102265856147496) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 7315497029) (lf 508967238280806448)) (node (node (lf 18143619751945) (lf 16643981402) (lf 18143619751945) (lf 18143619751945)) (lf 31339638497305) (lf 14564384921) (lf 3219847)) (node (lf 11476983971) (lf 106115557138605) (lf 15772442819) (lf 3318163)) (node (lf 1400875) (lf 15235342531) (lf 8855486620552901755048) (lf 13422362631)))) (node (node (node (node (lf 1597573) (lf 10200743953) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 56630687883331) (lf 13429734148748914294828)) (node (node (lf 663569) (lf 136351522422836) (lf 663569) (lf 663569)) (lf 3959840787) (lf 16040845519) (lf 1859763)) (node (node (lf 12483543195) (lf 139654083887216) (lf 12483543195) (lf 12483543195)) (lf 101716973658265) (lf 1826911) (lf 3326223)) (node (lf 125906229469349) (lf 12953575599) (lf 1062975421309026468) (lf 10200743941))) (node (node (node (lf 1613957) (lf 15301640209) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 801725406134829203) (lf 12885639232) (lf 801725406134829203) (lf 801725406134829203)) (lf 270246767524986916) (lf 1777861) (lf 8389607532)) (node (lf 12819112095) (lf 105016045559963) (lf 1144036915261587614) (lf 3227943)) (node (lf 127005338443943) (lf 292768064666533936) (lf 131407143297191) (lf 15301640197))) (node (node (node (lf 237585) (lf 102264782405656) (lf 237585) (lf 237585)) (lf 16040452263) (lf 1663051) (lf 140203773485231)) (node (node (lf 10268893331) (lf 14362034262) (lf 10268893331) (lf 10268893331)) (lf 12819259559) (lf 122060287959238) (lf 141304358969537)) (node (lf 864779649745617040) (lf 68723570860061) (lf 6913040483) (lf 3277119)) (node (lf 101716168335525) (lf 1597507) (lf 136905372803301) (lf 1105937))) (node (node (node (lf 647215) (lf 125355600674856) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 6376005711) (lf 132507192074449)) (node (node (lf 252219172996694024) (lf 15705342052) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524816023593) (lf 1777865) (lf 3293443)) (node (lf 1351717) (lf 1564735) (lf 59930162520101) (lf 3342701)) (node (lf 102815948431523) (lf 55530236715075) (lf 131407546245323) (lf 737287)))) (node (node (node (node (lf 1335443) (lf 12080021521) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 127007083520195) (lf 132507057873069)) (node (node (lf 1712273) (lf 109963645616186) (lf 1712273) (lf 1712273)) (lf 12148170915) (lf 12396576851988690042896) (lf 141303956054201)) (node (lf 4093911069) (lf 136902151184553) (lf 69825364451407) (lf 3227927)) (node (lf 8412526037914533249156) (lf 140200686117023) (lf 61029808136231) (lf 12080021509))) (node (node (node (lf 581639) (lf 1916945) (lf 581639) (lf 581639)) (lf 4228243495) (lf 43985364631620) (lf 140203907735787)) (node (node (lf 10182728842672787832836) (lf 131954281152576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103916265447589) (lf 52232641470535) (lf 2089087)) (node (lf 14966579355) (lf 855787295844221082) (lf 1826977) (lf 3309867)) (node (lf 15503515811) (lf 106115691421881) (lf 1071984270166769830) (lf 1916933))) (node (node (node (lf 368669) (lf 125354526933016) (lf 368669) (lf 368669)) (lf 35737416622121) (lf 1486237360290619458) (lf 9372026984762097385646)) (node (node (lf 10671546515) (lf 131955757547606) (lf 10671546515) (lf 10671546515)) (lf 104465954128022) (lf 999917878962077846) (lf 17249018097)) (node (lf 6644080675) (lf 68723839311917) (lf 6913024035) (lf 3227973)) (node (lf 128104447402121) (lf 6644342851) (lf 136904835899561) (lf 11274616839))) (node (node (node (lf 1695889) (lf 136350717116456) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 7969822190145161576596) (lf 139653278580836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 14564270233) (lf 3227913)) (node (lf 29140078370853) (lf 69823350956079) (lf 55531914428452) (lf 3342703)) (node (lf 129204361715875) (lf 11953940561512599404548) (lf 1071986469458690218) (lf 15435874311))))) (node (node (node (node (node (lf 286725) (lf 16107233392) (lf 286725) (lf 286725)) (lf 1417261) (lf 1026930679425286276) (lf 68727060930661)) (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 14966989007) (lf 1007715)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (lf 16711688377) (lf 136903761928345) (lf 3293453)) (node (lf 88255274414894044026257412) (lf 11732696719620923932702) (lf 130307766132933) (lf 1105925))) (node (node (node (lf 73733) (lf 12886089792) (lf 73733) (lf 73733)) (lf 12684992677) (lf 127007486173379) (lf 1957999)) (node (node (lf 1812127763) (lf 15704997946) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 16174948553) (lf 1153058409375531192)) (node (lf 6375612447) (lf 34638710399019) (lf 14967038159) (lf 3277083)) (node (lf 56628003282983) (lf 140200551866527) (lf 128108608643271) (lf 12885991488))) (node (node (node (lf 40134926082057) (lf 16644186232) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 128106595147973) (lf 132507192058031)) (node (node (lf 12147957909) (lf 125357748158536) (lf 12147957909) (lf 12147957909)) (lf 846776247694688404) (lf 51682885648406) (lf 140754603065566)) (node (lf 35736342749209) (lf 35738222026805) (lf 17248805025) (lf 3277107)) (node (lf 22542605918217) (lf 141300197728441) (lf 128108608659625) (lf 16644087928))) (node (node (node (lf 1417349) (lf 10201563160) (lf 1417349) (lf 1417349)) (lf 62126769446957) (lf 7315497035) (lf 62129856716849)) (node (node (lf 1253401) (lf 15435874394) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 14564384921) (lf 3162371)) (node (lf 11476967587) (lf 106115557187765) (lf 15772475619) (lf 3178833)) (node (lf 8560118005452542083208) (lf 13624713411) (lf 136904835670185) (lf 12483354682)))) (node (node (node (node (lf 9518817198302440767492) (lf 1106044) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 47834058006599) (lf 68727060930605)) (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 3557187619) (lf 16040714443) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 17047568510) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 549490837693218842) (lf 3244303)) (node (lf 125906229436579) (lf 106115691405487) (lf 1062977070778040516) (lf 1187845))) (node (node (node (lf 1122437) (lf 14362484822) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 8486430125394151096454) (lf 69826572574799)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 5839151123) (lf 8523833435)) (node (lf 6375858207) (lf 4501284810151336230938) (lf 17114587295) (lf 3178789)) (node (lf 11342766243) (lf 1581121) (lf 128108608413863) (lf 14362386518))) (node (node (node (lf 6198790635083801870468) (lf 17046839422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 8560262138234951729288) (lf 131407411994831)) (node (node (lf 47830836387863) (lf 136352864600136) (lf 47830836387863) (lf 47830836387863)) (lf 12819308711) (lf 122610110881943) (lf 140203706269886)) (node (lf 10805829785) (lf 33539064504349) (lf 2105505) (lf 3162431)) (node (lf 252224121671548936) (lf 9445602264933595480224) (lf 136904835915977) (lf 17046741118))) (node (node (node (lf 647185) (lf 105564391079976) (lf 647185) (lf 647185)) (lf 91882494649641645491191824) (lf 486432745389113412) (lf 62129789599792)) (node (node (lf 2066179465188917542920) (lf 1015898) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 66524279119913) (lf 136903762043081) (lf 3227907)) (node (lf 12013854883) (lf 105565801365676) (lf 15772442787) (lf 3342687)) (node (lf 1342097980676988962) (lf 15235375299) (lf 9150634525732254580904) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 10201735192) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 56630687948871) (lf 13429788193594314162220)) (node (node (lf 1187977) (lf 12080611380) (lf 1187977) (lf 1187977)) (lf 11289668610479358230546) (lf 1712209) (lf 1851570)) (node (node (lf 1946378261) (lf 16644014200) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 52232909938767) (lf 3195157)) (node (lf 125906229502117) (lf 12953575583) (lf 1062977070777794724) (lf 10201636888))) (node (node (node (lf 73735) (lf 15302008932) (lf 73735) (lf 73735)) (lf 3154468903) (lf 40136939708425) (lf 13503521126143398363182)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 270246767524986900) (lf 1613973) (lf 68727664902204)) (node (lf 14966595743) (lf 103916399583387) (lf 1827033) (lf 3309863)) (node (lf 15503532199) (lf 292768064666533920) (lf 1071984270166999238) (lf 15301910628))) (node (node (node (lf 368657) (lf 105563317338136) (lf 368657) (lf 368657)) (lf 16040583343) (lf 50033081278531) (lf 140203773452495)) (node (node (lf 10671562903) (lf 125358687682646) (lf 10671562903) (lf 10671562903)) (lf 12819259543) (lf 999917878962077846) (lf 17249067249)) (node (lf 1335331) (lf 35738221977645) (lf 6778806339) (lf 3309887)) (node (lf 128104447402149) (lf 4765294659) (lf 132506789388489) (lf 1187975))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 7449747535) (lf 132507192074417)) (node (node (lf 252219172996677640) (lf 131956697071716) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524816023577) (lf 2040025) (lf 3326211)) (node (lf 29139809902627) (lf 35738356244527) (lf 59930162274341) (lf 3162479)) (node (lf 129204227498147) (lf 55530505150531) (lf 131407546245291) (lf 1106010)))) (node (node (node (node (lf 1597587) (lf 12080783412) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 118211393167559) (lf 130307900350637)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 12396716465226540220432) (lf 140754200363224)) (node (lf 4093878293) (lf 136902151184537) (lf 69825364451359) (lf 3277079)) (node (lf 8412526040113556504708) (lf 12819325103) (lf 60480052543558) (lf 12080685108))) (node (node (node (lf 1122439) (lf 1917073) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 360328107062231048) (lf 132507192090831)) (node (node (lf 10182836931262867980292) (lf 136352327729216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6936804533563976614036) (lf 52232641470487) (lf 69826438225983)) (node (lf 12819095703) (lf 855787295844155546) (lf 14967054545) (lf 3178801)) (node (lf 15503581351) (lf 141300197744829) (lf 1071983720075411622) (lf 1917061))) (node (node (node (lf 630813) (lf 126454038577176) (lf 630813) (lf 630813)) (lf 62125695688745) (lf 129206509461699) (lf 9372022478413690945710)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (lf 101167016493206) (lf 122060220711062) (lf 141303956250817)) (node (lf 3422871587) (lf 68723839311901) (lf 15504023779) (lf 3342661)) (node (lf 128105521160357) (lf 5033746499) (lf 128108474212521) (lf 11275395112))) (node (node (node (lf 1302663) (lf 11275305000) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 7969822186296669536392) (lf 15705358438) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 16711884953) (lf 3178765)) (node (lf 55528357437477) (lf 69823350956063) (lf 59380406452260) (lf 3252619)) (node (lf 129205167055019) (lf 13490495683) (lf 1071986469458493610) (lf 15436144742))))) (node (node (node (node (node (lf 286739) (lf 16643981319) (lf 286739) (lf 286739)) (lf 3288703019) (lf 1630279) (lf 62129722662989)) (node (node (lf 1695919) (lf 117659824472116) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 16040730831) (lf 1007699)) (node (node (lf 50029859659795) (lf 16108044400) (lf 50029859659795) (lf 50029859659795)) (lf 12416524441) (lf 52232909905947) (lf 3326221)) (node (lf 99517145063587) (lf 11732696719620923834398) (lf 130307766132901) (lf 1089543))) (node (node (node (lf 172037) (lf 13422362641) (lf 172037) (lf 172037)) (lf 15906218149) (lf 127008023044291) (lf 69826572574823)) (node (node (lf 3422740499) (lf 131953878499386) (lf 3422740499) (lf 3422740499)) (lf 12550824083) (lf 1080978823360086160) (lf 8523849851)) (node (lf 6375596059) (lf 34638710399003) (lf 17114587351) (lf 3178785)) (node (lf 56628003266595) (lf 17114325167) (lf 128108608643239) (lf 13422362629))) (node (node (node (lf 79790579942186610048679940) (lf 1015825) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 114912455614601) (lf 140203907735759)) (node (node (lf 810731505810817156) (lf 126457259802696) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163456660) (lf 47834259308566) (lf 140754603065534)) (node (lf 35736342732825) (lf 35738222026781) (lf 2105561) (lf 3178813)) (node (lf 2066251531580122365960) (lf 7121298999747529801888) (lf 136905372803303) (lf 1015813))) (node (node (node (lf 11543904388) (lf 139648178307096) (lf 11543904388) (lf 11543904388)) (lf 62126769446953) (lf 5436448837) (lf 62129789829200)) (node (node (lf 13745439023113) (lf 1917018) (lf 13745439023113) (lf 13745439023113)) (lf 35737953542169) (lf 14564384969) (lf 3187075)) (node (lf 12013838499) (lf 106115557187757) (lf 15504007363) (lf 3211601)) (node (lf 8560118009301034123400) (lf 15235326147) (lf 9150666052579048063176) (lf 12885426183)))) (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 56630151028807) (lf 68726792429645)) (node (node (lf 270353) (lf 15704948788) (lf 270353) (lf 270353)) (lf 3557187603) (lf 14966972615) (lf 679987)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 549489187821797402) (lf 3260687)) (node (lf 99517413531813) (lf 106115691405471) (lf 1062977070778040484) (lf 1089553))) (node (node (node (lf 1220741) (lf 737297) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 33538930286629) (lf 6107586627) (lf 8523833403)) (node (lf 3468267126628559306774) (lf 4501275802401721630746) (lf 140202699579599) (lf 3227941)) (node (lf 127004935774371) (lf 35738356260897) (lf 131407143526567) (lf 737285))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 8560262142083443769480) (lf 131407411994799)) (node (node (lf 10256524826167014998022) (lf 13422788680) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819308695) (lf 119311441649815) (lf 141304358969585)) (node (lf 12953329823) (lf 68723570860085) (lf 1153043564894748832) (lf 3211583)) (node (lf 252227970163589128) (lf 9445602264933327044768) (lf 136904835915945) (lf 139271))) (node (node (node (lf 253959) (lf 117659019165736) (lf 253959) (lf 253959)) (lf 91882494649641645356941328) (lf 1695823) (lf 62129655382064)) (node (node (lf 252219172996694036) (lf 17046683738) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279119897) (lf 119311441666201) (lf 3252619)) (node (lf 15235080355) (lf 103916332548268) (lf 8634112179769926238370) (lf 3178861)) (node (lf 1342104577746755618) (lf 1017924579749298371) (lf 9150666052579047833768) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 11274616849) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 113812943986883) (lf 13429788191944442740780)) (node (node (lf 1319057) (lf 139650057355316) (lf 1319057) (lf 1319057)) (lf 1482931) (lf 62127843434569) (lf 2039929)) (node (node (lf 4093878299) (lf 139654620758136) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 69825364451415) (lf 3227925)) (node (lf 6641602578041397330052) (lf 17114341567) (lf 1892455) (lf 11274616837))) (node (node (node (lf 188423) (lf 15435874321) (lf 188423) (lf 188423)) (lf 4228243499) (lf 44535120453641) (lf 13503584177088541343790)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 252230719546621972) (lf 14497120404) (lf 8389607484)) (node (lf 10671579287) (lf 7010609527555859234970) (lf 1827025) (lf 3162411)) (node (lf 11745419427) (lf 292768064398032928) (lf 1071984270166999206) (lf 15435874309))) (node (node (node (lf 630801) (lf 117657945423896) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 1486230763086635074) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 12819161239) (lf 122060287959190) (lf 141304358904001)) (node (lf 2617548835) (lf 35738221977629) (lf 6778806307) (lf 3350935)) (node (lf 128104984289447) (lf 5033730115) (lf 132506789388457) (lf 10200743943))) (node (node (node (lf 1302673) (lf 15704850472) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 5302214727) (lf 132506789224625)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 1777817) (lf 3350935)) (node (lf 55528088969251) (lf 35738356244511) (lf 59380406698052) (lf 3285391)) (node (lf 129205167038635) (lf 55530505183301) (lf 131407411962027) (lf 15301640199)))) (node (node (node (node (lf 1597603) (lf 12482723857) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 127007486189767) (lf 132507057823917)) (node (node (lf 1543675923) (lf 12482986042) (lf 1543675923) (lf 1543675923)) (lf 1532083) (lf 14027448521) (lf 140754200363192)) (node (lf 1302559) (lf 136901614182553) (lf 69825364418639) (lf 3162395)) (node (lf 8412526040113757855876) (lf 12819325087) (lf 60480052543526) (lf 12482723845))) (node (node (node (lf 1237127) (lf 16107044881) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 40136872591368) (lf 132507192090799)) (node (node (lf 99516071190675) (lf 12885917760) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 47834326425623) (lf 69827176546398)) (node (lf 14966579351) (lf 846779546229620890) (lf 17248805081) (lf 3211569)) (node (lf 8486285992611741450374) (lf 106115691389089) (lf 132506789404901) (lf 16107044869))) (node (node (node (lf 630829) (lf 15704719384) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 13826089154) (lf 1974385)) (node (node (lf 14429642899) (lf 14362312790) (lf 14429642899) (lf 14429642899)) (lf 104465954029718) (lf 1777879) (lf 17249018049)) (node (lf 6644097059) (lf 68723570810925) (lf 15772459235) (lf 3162443)) (node (lf 6789194545579406164104) (lf 6644359235) (lf 136905372803273) (lf 12080021511))) (node (node (node (lf 1433735) (lf 139649252048936) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622837) (lf 16711885001) (lf 3195149)) (node (lf 55528894308389) (lf 69823216705583) (lf 130307766132963) (lf 3187075)) (node (lf 129205167022243) (lf 125907571876035) (lf 1062978719843958954) (lf 1916935))))) (node (node (node (node (node (lf 548883) (lf 16644104312) (lf 548883) (lf 548883)) (lf 3020251173) (lf 47833655337027) (lf 62129722662957)) (node (node (lf 927837191354318982) (lf 12080332852) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 13893198023) (lf 1007667)) (node (node (lf 50031738740763) (lf 16644915320) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 549490837693284426) (lf 3162383)) (node (lf 125905424130211) (lf 11732696719070832476190) (lf 128108474179749) (lf 1106053))) (node (node (node (lf 303109) (lf 13422960712) (lf 303109) (lf 303109)) (lf 15906349229) (lf 127008023109831) (lf 62129856897103)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 6107619411) (lf 8389615707)) (node (lf 4228112407) (lf 34638576115739) (lf 14967038111) (lf 3211553)) (node (lf 10846892702916925472774) (lf 17114325151) (lf 131407277777095) (lf 13422862408))) (node (node (node (lf 79791760533807327459983364) (lf 1187964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 8560262142083443769540) (lf 140203907735727)) (node (node (lf 1237015) (lf 15705112648) (lf 1237015) (lf 1237015)) (lf 12819308723) (lf 51682885550102) (lf 140754602934462)) (node (lf 10625473221738958618640) (lf 68723839311931) (lf 2105553) (lf 3277117)) (node (lf 252227970163589156) (lf 9445602264933595545776) (lf 132506789404873) (lf 1089660))) (node (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 91880723694654925561987088) (lf 7315529805) (lf 62129789829168)) (node (node (lf 31337759301641) (lf 16107044954) (lf 31337759301641) (lf 31337759301641)) (lf 66524816023605) (lf 16711885015) (lf 3195139)) (node (lf 15235063971) (lf 103916399665325) (lf 15504007331) (lf 3342673)) (node (lf 8560118009301034107016) (lf 13624729795) (lf 9150666052579048063144) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 56630687899719) (lf 68726792429613)) (node (node (lf 401425) (lf 131953475846196) (lf 401425) (lf 401425)) (lf 3959840803) (lf 16040714439) (lf 67076786634802)) (node (node (lf 10604470418) (lf 16107143280) (lf 10604470418) (lf 10604470418)) (lf 136902151184565) (lf 4501428942383386017818) (lf 3293455)) (node (lf 125905692598437) (lf 140200686117051) (lf 1044961022799544484) (lf 1187973))) (node (node (node (lf 1351813) (lf 1187930) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 1646665) (lf 69826438291535)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 6107586579) (lf 8255135803)) (node (lf 10805829783) (lf 4501284809600976371738) (lf 140202699579551) (lf 3309861)) (node (lf 11745435815) (lf 35738221944865) (lf 127008828350631) (lf 1089626))) (node (node (node (lf 7379454313395251101828) (lf 98966247473176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 8560262142083443753096) (lf 140203773485263)) (node (node (lf 10256777031044682629126) (lf 139651399532616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416508055) (lf 122609976533143) (lf 17249067257)) (node (lf 12953329817) (lf 68723570860077) (lf 1859683) (lf 3244351)) (node (lf 252227970163572744) (lf 9445602263833815416992) (lf 128108608430249) (lf 1187847))) (node (node (node (lf 647199) (lf 11275026472) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 5436465223) (lf 141303419363561)) (node (node (lf 252215324504653832) (lf 126459138850916) (lf 252215324504653832) (lf 252215324504653832)) (lf 35737953443865) (lf 136903762043033) (lf 3260675)) (node (lf 8338730055520019054755) (lf 105565801316524) (lf 1876069) (lf 3309933)) (node (lf 102816082665643) (lf 1613893) (lf 9150666052578913616040) (lf 14362402902)))) (node (node (node (node (lf 1597575) (lf 11275477032) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 118210990497987) (lf 132507057873125)) (node (node (lf 1450129) (lf 105565599039546) (lf 1450129) (lf 1450129)) (lf 12550840499) (lf 62127843418185) (lf 141303956185273)) (node (node (lf 2214830101) (lf 17046683772) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 52232909938719) (lf 3162391)) (node (lf 8412490009117514285188) (lf 140200686117039) (lf 61029808365607) (lf 11275378728))) (node (node (node (lf 319495) (lf 15436226662) (lf 319495) (lf 319495)) (lf 7449468971) (lf 44535120437257) (lf 132507192090855)) (node (node (lf 29139004497941) (lf 15705047104) (lf 29139004497941) (lf 29139004497941)) (lf 270246767524872212) (lf 1761367) (lf 8389492796)) (node (lf 12819095707) (lf 855787295844221098) (lf 2105567) (lf 3195179)) (node (lf 127005338427555) (lf 292766964886405152) (lf 1044962122311188646) (lf 15436128358))) (node (node (node (lf 237573) (lf 10201284632) (lf 237573) (lf 237573)) (lf 1450033) (lf 1486237360290627659) (lf 8855513644349823500462)) (node (node (lf 14429659287) (lf 15705227350) (lf 14429659287) (lf 14429659287)) (lf 104465954128038) (lf 118761685827734) (lf 17249067201)) (node (lf 2885984291) (lf 68723839311925) (lf 6913024067) (lf 3195205)) (node (lf 128105521160359) (lf 5570601027) (lf 136904835899593) (lf 10201653272))) (node (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 7449731147) (lf 9445818464107210014928)) (node (node (lf 101715094462613) (lf 15301836900) (lf 101715094462613) (lf 101715094462613)) (lf 12953526453) (lf 16711885001) (lf 3178761)) (node (lf 55528894275619) (lf 69823350956091) (lf 59380406698020) (lf 3309935)) (node (lf 102816082649251) (lf 11953832472922519257092) (lf 1071986469458690250) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 12483436602) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 127008023060679) (lf 131957302050988)) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 1466531) (lf 132505178595529) (lf 140754200232120)) (node (lf 2214846487) (lf 9150449853405299277976) (lf 69825364418591) (lf 3195163)) (node (lf 1368103) (lf 17114325179) (lf 56631426072614) (lf 12483338298))) (node (node (node (lf 1368199) (lf 16107315312) (lf 1368199) (lf 1368199)) (lf 4058562945784431853606) (lf 43985364631560) (lf 140203907735783)) (node (node (lf 10268876947) (lf 139650862661696) (lf 10268876947) (lf 10268876947)) (lf 846777897163571348) (lf 52232641372183) (lf 69827176546366)) (node (lf 14966841503) (lf 855786745484361882) (lf 17248805073) (lf 3309873)) (node (lf 1384489) (lf 141300197744825) (lf 136904835916005) (lf 16107217008))) (node (node (node (lf 9887797121271134814212) (lf 131951596797976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416605737) (lf 15705161931) (lf 62129856946257)) (node (node (lf 14429708439) (lf 139652339056726) (lf 14429708439) (lf 14429708439)) (lf 104465551376534) (lf 14564384969) (lf 17248952513)) (node (lf 3615787041520735256611) (lf 68723570810909) (lf 15369789635) (lf 3195211)) (node (lf 8560118009301034123428) (lf 3615931174303144902723) (lf 136905372803241) (lf 12080701492))) (node (node (node (lf 1695879) (lf 102266661453876) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 14027448523) (lf 9445818464106941382832)) (node (node (lf 7969822190145161560200) (lf 136354877866086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526441) (lf 14564270233) (lf 3244301)) (node (lf 55528894341157) (lf 69823216705567) (lf 128108474425541) (lf 3219847)) (node (lf 837765199746654370) (lf 15369543875) (lf 1071985919098699946) (lf 1917063))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfc4d6c1b303c926ae32181b70b69269e17f82d6933b156c2c7499b85d2265e02180f2932704bc09d83ca931f0e54363498d89fe15324c3c41d0b6525fe27184d692f306ac16d496b852a0b024b2c54301f91e56184869e8ea30c5434f44bb8ac616ca1d7c19f05b50eb627786a0838b0c244a94001818e0ebc3e0800105ea0bb417987950f321e844dd89a312d6262c4d181b306e2264a000c0c7004e00940008687131e274c4b2405780e60e0438687750ea1000600080cb018e12ec3d080570f920e544d18799004e009401182b5050e0b6416f82ff033e272202bc7a1004e009401180f300ae0eb43cc40578f42015c3c4802700461e0414a89a305ee0dc416d86c10d7e067c28e81490e4a1b94383897f00e61ed411881b3038912ee06384bb0f92009c012898712ca25e43cc4987873e1e744de87c4930b103c2cd44bb804e009425d8979856e0d5c3e244bb80021e6414a80c712f225941b886c109761a3c2a7869292cb0a544b249798f320a5434589850f621ee408fc55d0d2500063d48001018e261a000c0c7075e1f043d48001023e1e841768027004a0eb64bc82b50f3a0a1c4e8838905fe0b7c3ca819f1335047e1768027004a008c15b80f3075a2632000c3af0f82047c3d080c70f32268c1ca87c9052a0bdc16d837100020bd43ca81b313271ed435f8a0d0c4a1ec43de87b90ddb06442ea855d0c2e1632000c11f0f42031c3cc89a3072a1f241b880570f12009401180010f021b040798129019e052438b877d0e49047e3d480c7023e26843e4411f875e1f041798799052a1ea40638025004600043c080f3023e033c38c86ed0e1625fc4c987b488e711c42394993934e13741b884d505be148c4d5497f852a264c1b8896585be0b640cf899c8ed70c2c4cb471184e60f1237ac76b0b5f01cc37a8710875f16bc1d7897f135a1e644e282e105ca0ba44b287a0938b26b43cc868712ed26b64bf89c692cb1e544b2869c875f031c1d782e1138a272c4df895f13fa0dc417789ad0f29272e3cc82e513f91e964bc879c875f031c4e584f313da1e944f48799004e008c34f83070f2a073c0138025075e0ada4e5c6dd0f421f144e78799004e008c4df895f06e2067c4e5497d8d2217e22d7c0c70f5216bc4cf897c93df1ed450687b08b5f1ea406385af13de139c170869e93df139c4fe878b0f060b9417787990f2a26fc4af81af09ae1354246813f010d16be3d484e70b5d26a61c483c88f4b25d43d045af818e1ea42d784d7080a00a4011843d13f61e924d2c3e1085516be3d484e713fa27bc4d4812706e21ea4063878900021e041bb83790f3a033c14e871905be1bb43858073134a283c3da84d70b5e1a4a4d4c9a913dd284617e86a093531ea406389a912a1283e31786bc93571e2c3c181bb1356021a506c029004e2602505c4010b1528261ca89a2940f103c502c625140715442cd49b98aa2167a4b2c029004626e43da85e312c928062a886250b3927461c489d093ff06cc2da4941853a25024fec6dd0f4127ee01380230d3e1a6c18383030bba1e543d087bd13f309940e749f7891e19fa4fac41f0b6527ce0d9898a93e3093c04349ef8d9e1f224f6c025004603ca4f5c5c50d3527a617e869e88e711cc35e430f861e1a7a4f3c6250d7d27962ee869a93c7107c26c471d8efa1c724f0c5e31311277e360847d0d7d277614b83388e3f1dfc38f49db8c06255a4ecc4c108f61af24ebc62b0d79275613f83cc93a71f1435486a50f3a0e7c3e4499d85f226720e2c1c50f29274614e82d8939f009c01289c0939b18b435f49cb935a27260e58794935b1b3c3e481b3135a1ed24e3c2fd138b13cc34f49c3894219f24e0c357056d26fe14a82fd05b126f61a386b493771eb435387c49373173418c869c936f144435e49b58c7e1b124d9c42509b526c636e869a935f138434f499f89ce267a4d6c6d90d7e18943de49ab8a4e13524d4c5110d81269e36084dd134b144426a49a3852a0bdc16c49a189ba267e29284d4933b1e544cdc0270046072a4c9c7890f021b0435f847d132526660c882bc931b137426a85110a4a26324cbc27f079d26561a18328932718c4039499189ce256a4c7c2b50f31263636087c893170a5417c82da93130c4c350498789ba1354292897c930b00a40138578930710342cd49818aa215e24bfc6cf12fb1f2435287c48e631dec398497b86061a724bcc28912ef009c01282b492eb0c0c34f4961883e25824b9c5d312e31004227496f8b7e1a6a4b6c4f70d3525ae1ca87c892d3104c260847d0b35259e20f85b692cb1e94207843c92c7129c28984130981258626f84d692bf0a5417e82da92bb17144adc6d90d352566144834d0561255e2a8857692ab1b3c4a9c5010d3d254627084d4929f16344a6c61d00c925262478948929707f42ff494984a6021a4a3c5610d2525161d1852f0d95250e05982b492830e7c19c493f873e1b2a49ec5630d2524ee31c86c49273167449bc19f05bd24d615182a5003d24ce2fc822700c924c61cf8336925f0a7419b46fd80be051c37e877f0e4d1c2638486e980be1ba437e46e38dc6002a496c00b00be1b8c3be86fa92570a5c1b1833892531a4448d49278c0624961ab86b29247107c2684921801601cc373877f0e11247e3848072923b035c26b491b836616da48cc1910b1d) (q (ReplayFast.packedGroup 6 0x6620cac02f03292a662ec86a0952f0a745304a95809203f2549c4270b752a4633c84850d012a3e024844c951b012407f4a8b833e10142db45f38be61632544c13906712a1e30c80648e0f1c1c039421b84360802536c40f14d92a1629286c6950710fc22083d307f12a061af86b48e07017c3b4870294ff145453ec4a7098129ee35286b28dcf1b9c005497d92fa0cda3acc77b0eb11d5e3bf875682d705ac0b4833694f319243654a778c461b2a53ac1fd066d29ce20b84d094db29b42cd4a718bb21a72537c45b07d929b634484c494d709fc2f086df094619fa4ccc2ff053a0d8c4cc4a6992660cda531c6010cd929860d982d694bb06e416f4a47881e131a520c51f0d81285e2b38a16945b10a4240848f0cf527c61ce894887871a1c15843bb87860eec16b49e5827e0ea24b8c39301a60b6249ac8a3068e22da491c03f13e1212e1cf87ce9087191c1d086c4907f177c183869c9077191c41bc3a50d8920ce0168031096920ae27589e4904f04ec26d48238aa223ea383c77d0e0d1dce3be8772903f0a2415848178d9a1a6a3e9c2650cd91f3e14e82de8f1712fc21f46fb8da21a7a2fac6db13d514ce36d830e89a71a944e5447589be248a044c6a50d6101e61c483ca80ef0a74349407582fa0ad2030c533013211d404a854d105e211c3538061106601d44158a4f107e1b4c42586b10d6a18041a08a2c80eb14cc23a80611066211c04c80950a9a20bc35387cf01121e2c527883f0dbe1b4c411884b13961ac435a89bd1036183c306834106b6207c02f883b052e1bec3be80750e0e1afc360847d0a3601cc3188a4680c311d42998099012a211c2a685f508ea20bc42386a714ba14cc04c80950a9a025c03b878f00f21ae45318061106e1f4c40d89cb0d621ad4411860106821b7c41f86590c4a1afc41d83710aba17dc1e2845d00360f8c1f384b509a603dc06247d38a66018442186b9013202542a688470fa601e426884d5018e24d441186e11482205c21585d312e1205e1f483e1082e12d441380b30186204c35880ef0c02010c40b858a926b24d41f48a26926b1e3c3e980790856100425a80c1003e0bdc14a818b066b289415e40618d72026404a854d108e134426a8425066a206c03085bd14d10cd626884250f1e1f4c525881f126a2982030c55b108e026404b807700c21e3c3e98a6b0dbe208c4de86b10d6a207c3008341052e047c33d858d0c46062c35f801f04020dc4057833494d71ae4534c6e10f1e1f4c17b80dd052a007c0dc818b05ae0eec15e4a63813202542a686dd14c6208a533c6230d7d29961b882d694c726f440f829d14c3047c41d4a5f8b7e16d252ec533013211d404a854d108e29742fac84b0dae17d441189bd103d29764178a5d068224ac4234a5d9056211c41786a714ae28b251bc4a713a528b628a84a7145901d61b8807506ee207c14e8339021e02bc26a4a2d8d5628b428486c1050e04041b88327146d25c604c809312e110de21b81ce94a7174c505447588ea1374415475d86ee1afa23ac47509e6210a385c40f140512c6385807288eb20bc23a85151096151429984b109e2211c3538099012e1d74529867d14af1804358475d907e20ec35886010c0620cc2ae858b0b221d743614a2b881e13123aec83f10761a5432485ed03b628aa23ac82f094e1304044878b108e1a9c35886b50a0e14242318115042611d41ed805f0df61df43ae845494a301cc38687750e36033240bc5d5102d29261ed8454944f0a5434945f5873e289c299807700ea0184365829d066e0ce408780190bea1a4a513c341108e20bc495c6a70d6917d62fa82008d6f031c2634533908e294452480750fa61adc4118a570a66282407080af012e02541ca82f712560f1440f8341144d14ce52b86b71046025404980c3061a14cc07f4a5790361adc4118a51108e292c40f838f012e025429b882f07961a9c5124a4b8d52292a35bc8470d6e20fc4de881f14ae1ac44e58603103620cc41d8a5b852e047a52cc2970d25295e42386a7105d26f635489bc8d6f14dc5288a571046211c52986b7068e207c52ac39f0d891ade04c809714aa1ada52bc39514a61b1252ac6010cfa294e31c883a94a3292403c80750a61293e30186b0949b030c07f4a49949220fc292884710961a942888099012e1af435886230c0214dc33e4a498a4a211c42586a50a22292414a829d1036207c525c34d0d6929263528a490d7928ae04b80950d6a1ac41a08603079e20cc41d88230aba272c51586929493189441d8a47927a20da522c30901f9252e2b5894a948702cc51e4a41812a024c17082f3102628fe06b84e301f925fe06b897e947b0fbc25a4a3b82fa255a51cc5f5067d1d462778750946f0ce440f4a35883e172c275844c9467189435e4a3182fa0ac2517c0d7060203f2516c6ab0a0e1a3c35e84510a9e188c2fb883a94570a5440d4a298ab61a4a513c6a90d6928961a086b4944705f415b4a2184ca073250fc2650ccd287618389ac94370c1c16d4a19837216ea50bc1b90b6d15b62b68692942b0bf414a82bc9427188c2ce4a0d87ea15d24fec145016e03b2373c77f0dcd1c26384807293f702dc15949ed85ce0a241a182b08dcb1bec02f46e38dca1b8a4e9c40f0981273e1ca83cc93970d5c35a49c980e618cc38787690eed27163be875c9377) (ReplayFast.packedGroup 6 0x67c2028b8513ea23725c2c2eb05121304263868907ba05cc0af832305612e0e0be8605056a15dc05a8b2a9703166c34484c096ff0d4435a4b7d869e2dee30586b296f308c411d81cc96ef07340e5820904d52dd63bc863296e715640d0859c968b17045a24b6d880e2db21c2c0730ea60e125b8cb63123d250e20084df161a12d40b8894296df100425a4b6d895213025b5c42909692da6047866a8edf1dbc3084b678b7e1a823f3c5030fcd291606b84ef14892d9618486a096c70ba44fd8add0dd12b4e1bb834315a52d864c088f696bf185c2c54b5d853e2d6e2b5869296b3010c4cd80f1016a033a4a3c29f128d2d5e1f7840516ab010c21e4b5380862d1a5a8c1bb0b750f7606486e709521a3c1ee84c0897723bc25d88f0969f02b406249f58b8227d25a6c405169710fc41249fb85120d2c4fd4acb8c5a2b2a5a4c37f06fa247a5a3c47308f610fa3ebc60f0fad206e40d8013002e00543be4b458ab6282a5a1c22f03992d06093812101e108d611a81ea967f00543af4b3d802a1e3a561cac30171081e0ab820703d5029e26384c1014e0332011c27d0d0100060128023000203ba59dc4010b252ce606b80fa966f11044124b3582e624b24ecc51d13b12cce28e8a0e9663158c2dd4b2f911e18944454b2d8b8e27d2595c5550aa61b9a594c25707992c9e2ae858c89db035c276841f09ad2c960dc842716212c8e019803703952c86045808f039d2c7e118823b038d2c761ec868e89d713ac5604b1b8c4a22d258cc5d70d352c5e2ae87ba962b140c5604b1383e617e2099c13307952c4600b8013007d2c3e02181cc95c7163c2c5816115c52c1e2ad8617160d2c362ae861b0b212c2e02184409613156c583c5bd0b192bde0be8551147618c457b4b0582fa207a581c17d0af52c0631b85b295ff0bac56ec28915b92aee2778aba95fb22cc2df88b495f712bc3754af986ee1b0257bc579123e11a43744af58c26017c3b84af389c21a6a578c8350ff21c22521c57914860ad2577c4e315db035c26a4aeb895a1a3a574c1a303422482573c27d092619f2572c58f0b162b8e112819495c309941d84adf81ae0b6256ec34915b705e41584ad9839e07340aa81a895af12bc256810712412b56132866a933b0fbc0b8899c95a7099417183b095a3123c14043ed87fe0fb2567c4a70d1d2b362ad858a9597096c3354ac986fe0df43844ac78d3e0c0c1848852958b04244964ac38e2a1bfa560c5cb0d3520be4178017002600543a54abf8c92239255ec2890d1d2aee18d869e95731ab435788ec956f15443474ab5956a0bc41738866956b21ac17588808fc70d0c3f14ab38a5a14bc00b4ab183fa29a2557c2f50086073a556c24d04a205ba0dbc1b70b752aae2e385b295531aa44514aa7808200f426b4aa5891a0a0a551c6a711c9203e4078904954300bc01682c0953f15ac54ec2990d252a6e35486a5115529762b48692946304f40704a2d87f61122049c5650b6500ee049803a901f180c478480b85361a4a403c0dd05b1200e35386a911391ffe3548a4b0d62180c44447fb807a00fc16e47f7808200fc2dd47db82c61f6a3f9c17d12b11fbe16082bf0446065a3f5c4f70fcf172c35047e385120b8c51847df89ee175c35047db842e06523ebc17b12ad007e3df801e8fa31eac3f147c38f461f7a3d7c7c70fb51e3e3e187d68f0f1f2c3e847838f761e0a3bfc7a70efd1df63cd877c8ef71e4c3bd47758f6e1dd23b4c7b30ed11d7e3cb875e8eab1e7c3aa474b8f5e1d2a043c78f010d1d0e3c687428e8300843a0403b805600ea025c02b00950136015804c808f022c023404581160112023c033008d01160198044810f1e1c0434017802e021a00ac015010d004e0098086803f200c00f47e38fde007a3efc7e7003d1f6e405801e8faf201c00f47d1901e007a3c1c7ff003d1dfe3f5801e8efb1f7c00f477b8fae007a3bac7fb003d1da63fb801e8ebf1f6c00f47558fc6007a3a5c7f3003d1d0e3e8801e80fb01f400f407b80f6007a020c041003d00fe01f801e8e831e0c00f407f80fe007a01ec03d003d017e3aa805e80171d5400540738ed201ca378c7690de11c063ba87008de71dd437946ef8eea1bba375c77b0dd51cb63bd872c8e331dec38c47158ef61c5237cc77b0df11cde3bf875e8e6b1dfc39b47138efe1c4a382c77d0e091c5e3be874a8e1f1df439a470d8efa1c5a149c74305251c163a0829280e71c3c03947018e1a01ca02fc70500bd1bfe37f805e8de71c0402f400b8de6002a378c6f100151bbe377800a8dd71bac00549fd808228b24f8c2e513f926ae02089f0934b0a7c52e4971860225c2252c567135509ae047826a84d3023c134426d811e09b20a4c08d0291051e04681468173009405c40bb804a02ea133c08f04cd060e01381828303009c0c040cf806a033a066c0350199069e01b81a6835300dc0d443f780520fda1fcc02907f112660488498808f008c02340458046011224dc091093510b6352892488571a9435f442980822692141c04108590a060208428809f0104215403b8076013a04cc0990949031601680c4812f025c1414151812e0a0204ac09502a1012e01d804a809b00ec026494980822522070c03d01c10a1604b8284833b00bc0ce41bd807e06f2201c0310805066e017819a832f00bc0cb4199805e))) (q (q (ReplayFast.packedGroup 6 0xe8419f4bf9927a1e0a5fbc35707612cd60bc8b3497eb147420584c097e717343504bf18d82277c2904bef8bbe2f1a5f6c00d001e00443d74beb8c1a1ac25f4c09f02152f9e1ae8b7a97cb0c5c3e34be3806200ac25184e5089d1d1e1b086f30e8d1f1e016802b0f8d0ee616083b905852f86512833897bf136c26f804e97bb0d8c19b4bdb848e025a5ecc3950d892f5e1da81190761275e28e89d697ab19540434bd3869a1aca5e8c1af07220b725e7c17f06a60ac25e6c1fb0bf11d76356875c965b18dc5964bb18022003c00682950efa1ebc5258bb09797053c1e74bc7805600bc5e34bc982fa15da5e3c27f03cd0c3e36e830e978b154c2aa86e29787018c015802f03c6079c121828497830c7434f4bbf84ca071a5dec17d13b52eee18385e8977309945dbc6250ccd2ce6016802b16712ed600f84310ee92ece2a8857497630a743aa4baf8b3e032c5744bad862a2eae06182be975310442098920974f088c1b74ba589461132141c3e105052e8e19c8219067d2e860c8858c973f0d6c0a283b6973b15dc5cdc68b05612d8e30d80649603158c5804b5986ba183c3594b498aaa0a2c34744318aa21894218859a8ec70bf416b44318d4a189435e8479086200e435f8b49025615443018b690cca1c1c3b1857508f2119424c44318c4a15443018665086215d25a4c23914012d1e36b8a84966f15942b38782960b04ac48f4ae78952101c2624add83660c1c0f14a6f816a0a341594a2f8bb60124225497385d21fca423c015002e00f23e3c14f01fd1de628c8a0e8e370bac58246338c6e16d223dc4d7091a10a20afca4b06ee05740af86d9171a22f20afc15d0cba057c4898aff05d613d423d88628a1702440458b3688f727ec3e2884510120ddc1be837f09e2137446688dd008611ec207840b096201cc398873f04d62b6223dc6ad087e10f42398adc88ef145446943dd829e0c0407f415f82be244a0b9c0ab0189057e0ae815f05d605cc58288f7108a202428882eb06ee0df41bf8289056602cc47585190a2a1c0446e871b0e522bbc25a8863080227ec51788cc82e70bac1bb837d06fe0dc4356828906820d2c1a4880908ee05cc0be82b5164218cc05a828911d614645a48b2b148505ce1a0880905d61974422884711ee18cc071804b08f623340218a6f0e0201cc394873f029209ac07982af155d057e422815d02be0ddc1b8815d0642142c45e86df02e6218c0a78301079a087c1b6417385d62c1447b88470f8a20241bb837d06fe1ab414480e3009611ec466804313f60ac435e8b4702e61c0438d872911d605241ee8b588a170ddc1b8850b0c6722f443186df16c5142e07182eb160a0ddc356828905661af405986230f8e211c45e88f700961b7c23d84b5119a0fbc0218441129a2b9c03244af84fa19f223dc4a312e50f7635684a7098613041ee847b1691057e144880902be11de1758976864b053c1e4432391ba27d4431415f8d5a1af4191832506fa0dfc32e828911d611dc5a485af0ef2142434484af095a1b9c0b9815f15d218ca23bc6ad0d7a0c9423b850a840f081c1944b998d5a1b020acc15903012e5e3128b68972b180c336476f8e061dba0aeca4b02ba21ea569c25d07612b1e1748ac68887110c37ac3e10805148637a852082bb05744878ad311792e4e1f38487050105765c7815c97231b744ba4b8f8dba2e3627989749287139c46b415d82ba21ea3c5c5270a462c420aec78b128605725c5c033006e1fd40be81ca96d302445b44b858d5a0df44e64b83964205f44184b63829e0c041e44a2f82922d624fac14f145d250e4a1878b970e243c3c588bc9287250c4fa4b29807200d42624add88ca2b2251fc1cf039608b413549f5885e28fc356890f1012211448982eb0d821af41b8837f06fa188c312862b121212c448f89010df21cc42b189f510c6011c0a7830116522b6251fcb8502ba1b823c5c3771705057601d83ab1226243c466815d0f16218c0a78b8911ba28be2748a2e8f170bac56e87c5108a2024356804313f61e2c46e8a6f147e1afc3168b6296e31ca40a44b638086144426e84d109aa1014063843f01e2125c0918b7094df11cc23c843e8f1727ec0218add0d5a147c28e8a3f0d7e18b4380891f0e522d8c0a484970f1603c251fc6bb1592125c33284bd88d22c2a0aec8cd121e244c3e2884510120eac01d86ad0d821af41bf837d0c4618943158701123e1c6c394815d10c6053c18084bd147e237225ec863120221141be880906fe1c0438d89090ac600ec05384050b7616cc0dd81b90bde211c3e384f501fe03f405f80d30f5e2c441ff8a6e82bb0bac144804313f62d8c0a4849701e22d6421f83dd097a05cc347815d03952e164a18b84970f0bac17188ba97070d0c57049438d5a244c48789430d7e18945c38900928714444a1886309fe2e2457688dc92872bfc17588470f8a1f1c4228809051227ec5c58b4915922e0c47b8b8911ba24244a18064971714644754b878a222e1c5c4c51511d52e1e23a88dc970b1ab43608377117a1ab435e862306fa0dfc1b8842f051220244228913121e0bac312862b121224045a484b10ac61be439889f510c6011c0a784ff06022b6412b83c506822c1415988f70166170407c85b50b6603440dc84190f5d27d617587c5108a20241448b63170623dc2e085b50b66) (ReplayFast.packedGroup 6 0x9c2bd48138ae22e6a3bdc813002a005c009877a8f17098c384400d801a1e2a423c00d108d24ae0068b629067003459247fb801a2c423fbc00d156101f6006807c80f7003403d403d801a00f23e5c00d0ff501fe006807e807f003401f47c7801a2a9a020c00d00811efe00687f68f7700344a647b7801a29a23d9c00d150d1eae006894e80cb003403247a3801a24ca3cfc6ab0a2a1af23cdc6230b751e5e10b81fe8f1f00343c7479388e22c123c7c6230c4a1fdc3ba445788ae0f7a3c6c1a3163e16723c2c2ff07122a5a3bec17705160ad2368c3950c430bfc16e45e58bba25b20eac5df12b505ee2b1864d179903fe357851515f10086251867a802304d4070400f8b9227fa006c011001e003401087b717622fe2017c35302fe0ada016c19f018e0b7a010c0210f460044007800d0e9600b43be8c010f5d00b6008800f001a2ec4016802f05860d0449587ae810f097c0bd81c68063180c50f402b86b61ad2010cb170f6615442ca802b01fe2ec4008800f001a0c0c17b830105fe1df43bd875f179200843e880870f9607543a580310eaa0e242f2810f067228943d745e59762003c04080df181500c63e587790022003c006875f0efa057c018847f8a361b0215dc0df05bd021e1ca8b170f660044007800d0f5e180c3df87830daa24ea010c011001e003401582f70efa0bfc180877b010e1f2c3a580210d4e2fb2010c395162e1ecc2a884a716921a3c14682bb0986032c01042bb872a144436b86c6804316545d8878d0f0a003c01084c30982031c5d482df045606f2043cb170f660044007800d00560bdc3be83010ef61e343c28021010e075436086bd047a1d2c2538b391692130406580c917510756008800f001a04be35287ae810f0044007800d0a2a1d2a031c35f016e0ada018c6b90022003c006878f162e1ecc3af877d0f1a1e14010815f13f62bfc57b86be80571b445d881d50f960e5416c82d700561b5c36286c7027a2f52015cb170f660044006800f17621b440ea87cb072a29843ba812f0062007c2a882d7033e0b644dc840500561672018c5e1178d00ae3118b17035e018c018802b0022003c006865d0c421e0c365813d010e11fc296844909f228c20eacb170f662fb409786d10022003c00682bb03aa17842e78bb485770044007800d162e1ecc15d801f17da138e3528a4e88671d6c1fb42bb8022003c006875f17da04bc36880ff162e1ecc5d882bb0b8e1dd42a88aa10efa1fcc5e487550c020e2416b81bd04a2090c36f84a30cf90aee09786d1183a04bc36880ff162e1ecc5d88011001e003421987550712274416b819f05761df40be81c704ae2f8c36f80e1029a0f3215dcbb1005a00bc1b182ba88672fb458b87b301fe1fcc550879a83ab2c5c3d9802b0022003c006802f03c62f1c0d9819f003e28043ba412f825e1374419412f8da204bc27a87c6825f0044007800d0f261eac2198b170da22ec427187bb01c228c416a8135025e07543d785e50f961a945f045e58d8e1b2c36a85a90bc90756007800d00222a843be86d101fe2c5c3d980630f3e1ebc1b687f3078a07543cb4b39894e303a3ddc011001e00343688bb105b20dc41ca87cb0f4f2e343a54793971e1b42271cbb1001a0b5c16d839301c110ce3d386d1162e1ecc5d8802b0022003c006802f08661e5c0f181af03662f1c0cf8775003e28044dc855117861f2c207859d05b21f4431180df010e14b43654433976200b40178c1f0f4e308c07f8b170f661b44008800f001a05f46128c2907ea10cc2bb868316722d643d74433962e1ecc0be86010f760034008800f162e1ecc3d38bb109c61dd43c982d7033e26e421981ca8f270e441c980870c761b7c60344e38f4e004431b8563160216d40cf81c70396095c02189fd09c61e4a59ccb170f661e343c28011001e008400686890d1615542a882b1056a1edc3c1811b16021b9420286e3016a02743c984c50fa2138e2718b3898532c5c3d9817d0022003c0068b030af22604300854f0f6e1e0c31b8b010b6a10140cf8439038e309e24982570cf5308e58b87b30022003c006801f1846180c3d74c2587e2154c2bc4c238022003c0068b170f662a843be817d0aee1a0c3d7800f001a004400f8b17149e1eca23fc063001e0214241847f0d9617ec1cf81fe9843095c1d843af818e0eba607c5150985301e250867697df11cc24d4be58dee01125c6c6ab0a2a1b02368c00f001a0044550877d0f461ebc600874a81ff0044007800d05c203fc3c78aa10efa1b4417387a28da30034008800f01fe1e3c1708aa10efa0bac3cb82ed0f2613d45f240ff85c20044007800d15421df407f877b05d20b943cb87c318422fbc3ba801f171a2c5c3d98011001e003436887af08621f2a07fc02d0056071427d854b01fd2f560078bd5181d2a865d88aa0978700ac01781e3033e2c5c3d98011001e003400f8bc31402301a610c02b005e2b762e68adc983f0b043cd4c1d89fe1f1a60dc12102461b0260cc245050919be365866f0d8d305e1808c1581ae2742609c0950a99304612781bc981f09440de4c0d8d521aca605c1bd05bd302636a8bd8962f2ec458b8692980f0e543e54c05847230120adc15b02aa0ac2602c22d07612b6e1a98ada980708241d84c018d4e272a5ffc1fb067d2ff623c859a97ab194c5ea4bfb83f6)) (q (ReplayFast.packedGroup 6 0x1a4414f8d1b0b75345e0dd82df1a2e133c0db4d2b8542004c0dd8c9e9a530a7c03d4d2781ae13a426c8a850d860e9c4a44d2581ae0c0416e4c9589be3252691c1af05bd031606284b49a4306bc16e49298b9e10644944d1f860a347a660c6531981347e1d38d1d81a60b7268dc4250081346606f8ce89a2f0aec16f8c9f19d233d4689803c85770e9c15d491b8ab6246a68ac0df07260b7a67dc42707260e4467d4d13884a16ea688c3890671343e0d982ff0b9234366388c0e9a17091433e47878026005c3c34d098726248c14a82f70722211c16d4cfb802a33ea683c64d0c96211a682c6410c86211a681c72d0dfd340629780df0b62136a67fc63f0daa1b2267ec29505f2298267dc425084e004c02047d1802e004c00a87d099f306ec41984da964f1804593428583ca078c10e828499ef0a5417c8c7c99eb159c2b2803c99e70bd402181ca99e3087404b4cef89020a02676c18b058133ae1d282d699d3194c32a884699cf090c04b4ce586022742671c8430d8a19144234ce183660b6a66fc36906bd337618483070095336e2f184f719b30c1c3504cd785f20a540304cd590ba0bcc45b4cd3830e163a5c2c18505792b462da8ad10b6d2ac63578b8519a62ac45bec62b0a321af2558c37f16fa1abc5584cd3970a2df435786c113be146c558c70715613346345832890db0ec4132886c999f19543624ccd82c20b7a665c39b002933261b2835e998f0e2416b4c03881e145446049c98d7e277c4e44bd584262f5257dc20f180501860308afa962f018458b4b0580c22c12006c061001924ae030892a9067018441947f780c21fda00ac0610029004e0308012802f018400b47bb80c21eea4d5c06113551ede03087b68f6701843d947ab80c21eaa025c06100950136030804c929301844a447a380c21e8a662c17f12ae084c1584cc38b8e1904660c41d0b7132fe4758b8d122d32f603087fb0026005c00a80410b7132ee111819a997301840ee8967009932de14e89a10a4a137406e80df0d9613442478847049a043c19f4cb5860a2b7a659c2e514dd32c63698a84995f08941614b3d80c2005c59e4cad8d8a31b416f4ba180c2064457d8ba0995702642a6482b8db220aa588c061162132a6111836a994f089c11282c48e271c4c3934b3f80c2005c59f4c7180c20b6c2db8c710b692a2609f8a88994b328c48b86a711d9328e35286ab11d5328603080150026005c3aa406580c210042c5858f044a0192243c48707ce11724b3c5cf12cd327e06e82de955b061c5564c9d8502326e00d80e0993319543654c97848a19ea64ac41b09a1324e24b83f5087132460a7854c97d31434283812517d1323e32286c2991b1784340427184e219f206dc0db00f5322e218888e991308540a8454180c215043d9867c934f06bc4d340a98152042a643c1ad03c5321627384d09907088c19b44c98a3e1b0409384c899032294301889e98ff01843638c710d85211e0308013108d31f60d782d698ef0e9463b4c7b8a5a31e632786c298ef19443624c7580c2005400b80130f5d31ce30085f7101d31c609d894898df01240f34c6d84a21fea635c0df09a91fee03087fa956701842978ab3002a004c01f803d05bd0d761ab835c82bf0a9c0af4c69837e0572403c2a1100d0d7e030806486bb0d7c1ae415f837e057a0aec6b902b92ea601c8ba895d300dc5744af18f6a2bc256dc2e315b52df63548b7c950f190c543479381221e4a3bcc6ab0ef106de2b381b6964b15ac5924c678c922cc25e8c2ff17a124c614e893087db157c1f64c35890e30d23cbc1630f2d2cde2b18b368897112c240844e98cb018400a8013002e1dd2631c061002a004c00b87c2930f261c3df4011815e00423dfc0610026005c00a87be9247018449147fb802a1fea630c29505ee0e5416b4c5f86e21afa62ec2a30d25316e05a82b4986727346194c59853a0e7c16b4c57852a035c17d82da98ab00640624bd38d522f4a188c0c306220b02629c2f90579314627d8c4f863a1a82626c29d023d312e0b18196989307f42fc4c4783560b5a622c2fd0d3905562aa81550aed310e318842b047230ea620c01b018930fe1068213076d30f61058268987715442ce4763852a1d8a61cc161032d30de30386e4986b0f9c0274c338c5a19aa57cc51115f130c627a8a4c985f129c28a89d2985b0bac0e64c2b8d8230a609384c298470dc42154c1f8d4a1b023c5c25d0f152dee1ac8b7a983b032c28f84c2981f0bfc53049f980860bbc4fc4bf98d520d1c359447d86b20ec2238c47108fa19925f6c6ad15f1246e2e1891a97c7166c2d08559034d2f861f4804e97ab08341d84bcd85be075c16c43c386be0f0c35a453d8a7a19f21f2c3e508051bbe3778292978f0bd402180ee80eb0bac03a4bc38af21a2c15a4283889a0a0c2274bb587ce17da5d8c2f7057d2ebe13f867896c70b6c60882d8964b07f42fe4afb95f60af258bc297057a2c461b38064960b0a642b082bd0b1a2bee113806495ef07ec19b82530bf1273611789cc931317344c44ab18d621ad430483510dc92a9e5c084c1098e18bc34484a909562eba256c4ad15f50a3e147868e954313742684a878b9229a60d885b4941b1834506435d869a0d741c087170dc928c61cc86c6929f19544a6c3970d8924ee35f89df183608c448f49338052) (ReplayFast.packedGroup 6 0x23404783b6834b18a40d2859c9ce718a4602859c9ce3189c48f42c985921a4a737c19118a52c160c58b04988b1b646224b658a022d92736c64f116d39ae367869a9cd30a244464e679bfe280a732cdb71221398e0ae88889bff243c3128916953b23cc31288f8940f243c47b88cd122e281c46e45818ac22a722bec5810afa37fa730cdab0fdd397e10e821f0585373e6e788aa9c8b004c7224dcf9b9e229240fc2e9103d366e14a8d091b35397617e8a9f052a059c3498b630ad236aa72dc1911b0d39661d286ca9caf037c4234e559112154444546578106020432b4e538dae28c2728c6d7131d393e0c78b0c9c871b1c1298e429c9b180c5fc42198f4608641b54c819afe1ac435a8c810c060d1c45c4e4b861635f26a9c647072e1b223cbc55d1aa617e43cb85909c8f0a747234e49906a389c4124e47873e338c6564e45802a005c3b44e43874e31d2720cdf7008609a2606cd81181919be1cf866e981318e460447c38eaa26f43e14e3f8c5230ec11686669c7b21fc17688509c771ab455e4e398446087c0ee4d3d8ad607f469e4e3783fa05ba6c4c2e7109d29ce5398d889c6b236421888dc9c67067c61d4e3185460cf2099c13f0265150613b863d0a8138be664838b079538b6185818d03b938ae17f8c47100e1f2a623c29f188d38a643f8bed1101389e048808b1052103c21f4e258c461d72711cc3b1c4308e435f42298c3208a21b3c367031a0a5c15e4e1f8c1e0d3c53d4e1d91462fe445b4e1b831a314a3b5c6df0ed52f2e18b8bca9a7b0a8c69e422986ce09ec0fa818d04511fde2b582a30fed386631784130b35385e046808f07692cfe0098b3e88df11bc2cd4e158c7a09dc1c58541079508be58f842b045e08e40e34e138c1e0d6453d4e11834618c461d4e0f83ea0d7a706c60d0111382e01c80370b3d11f612f847c9897085c6254e098dbe26360a7898c9347031c4d14e07818e03c233ac6df05ee19d42508cdf1a120f1a702c2f105e621326decdbd10fd380e1a68a7a9c03034401e4dff852a1644160855f0ac225aa2c2c58500c137f62ab859a9bf7157451344658b5e1d9c2324df7825237da6fcc2eb05ea213a5a1c1a3168537de09180f088cb10f421f8465093537d6451834d111937ce6bc86be9a230a746884df1919a103c46e4def8c8a19f26f6c6450d91332e1ce8cca967b004c59e4c83990606526f0c38b1bc137ae383873b04d537a6257835e877b12841de4de791760d5c4484de58682372a6e1cdc3114d378e6bc890a92e721dc48788f3114a223c4b9885e9a8f351c6d14de184ee0f2a6d9c87111862c2c42c41ef86ca07bc6d94ddf8906124433e4ddd8d220b7a53ac2a314e937561518dd49b23191c36a8d909bb7158c03b4a198ace28626ecc48d092216ea6ebc1db18b1364e6c9887a9bab07f419f4dd3852e0d8c6a24dd198861c220fbc1f70029373e218889e9b9b06ec16b496b9b562d8a37dc3030df5059e14a82fd12d61a4c0b387ee9b972a6c35a4dc985fe0f1a6e3ca9b0d6a3604455887f09a6225a6e2c6b51b0221fc4e588969b5b36046d6887e9b8726f445d4dc181a6211a56ccad90086051a6dfc6ad17da2c6c35e4dbd8eba220207bc2d701ee0b7a6ddc48d009d36e6176885c9b6f22940ae888e815f02bc01e4db591420ddc45a4db384de08a26d8c89505ce22fa58dcb1b1171314e14a8c52865b19ac1068664846b0cb411a832a9b5f1a0c4c24dad86ae225a3e5c2ff0f95355e6ab88709b5702ac01e4d29854234a26d4c60317a5358e0d782d705be0c146b14da7831a0af26d2c4311171368e6bc86bc9b43135c05587c69a5f0b7c16b8d2f0079367e26b869301ba15ac01e4d9d91ba24044e988cc9b370b6416b803d036a211a6ccc64304ee35426cbc89f06ee22ca6cac8a906ee22f26c9c17d1125364613b867c84ab09d40d782549b1f07d42fe4d8d8d260a9415187c69af70a5c6bd4d8b8276211a6c4c29905361f1a6c3c2f912d50efe12986c2877b0ef41df854c9b0b0bec4b54d6b852a35aa6c1c13b026e01ec15080b09b030d341a388809aff227c4de88b29afb337c15f4d0b84a6342a49ac9350d6935ee58882c29abb23d448a89131aba23fa6bcc8fb0c4a24126a5c2951a9535c66b888a89aef228431288a49aeb229c48a815d112135ce45489171ae30574449479191360574442400180021e426b7c28906860caa6b6c4dd1ad135ae17b87ee9ad31354268884701ba10840204d67860e1a7a29ec53b0a7935961f082809ac702bc0704d61833208a26afc80f0d653576218890c9ab71f8c43d4d5991660d5c4444d5784ca22ca0fbc1f702dd355640789089a8f35046a34d5384a6092c2fc4d479a8e245a6a8c6df0cf9353e5fc88be9a9b0a7c6a5818906bd352e66f8d4985ee0af26a3c6a5121135161868baa970b0c4c5c24d438b42231c20788d69047208c4784d418d4a242a69fc5670d2534f60d5816e8f1f159c62e47758f1e189459b87749a770b8416d4d39827604d419f4c918dbe32423c3c0150f0d34de1398d3587220f324c6c4a3131934ce0c682c4870b04ac23883848ea71d4c1c34ac58ab6170c2da410382062b12698c2f115c134be068831e8c2b017c3b886149a5b0e9c29586ca9a57156c2e08064951304e414e833f151208641004d178a5e14b469581bb1a2e)))) (q (q (ReplayFast.packedGroup 6 0x1fec178874318c508d663a884b0e95040e08182348e97005c00980150eaa211c52587c31412206a3a1c2e11c8d0106417804118c606fc63a8c0113151d0625385150a0e292426046d186e20ddc3e787548b2f144474e404180821f4426e80410f8e1f421bac4a30bc21132020c8470ff6010436887868083005400b80130e96005400b8013171a0dc43e5401f993e1f440208787171e318c00a8013002e1da400f88470ff61dd43ae8755053a0b7c1b887a6808313cc3678017002a004c0208d670ebd010664f87d1105e129c3678b8f18c6005400980170ed2007c3a18741108e1fec0208c651096257c3aa881b0d5e0a2417187e31c8a2c640e2877f0ef6010c51083750d1d041e35781071cf10dd617183430aae165c7928a6f15d204b6083814306ea145c065812c9e4b103c2898b809e471aac763c5151465010600b80409c8f0e5416e4c9f89ce1f1e00b8013002a1f1a3b4cb8f108e1fec4af881b002a005c0098c630db213cc41f869b167e17443b48c9f0f0e134c63a4c9f802e00540098e470fc61d525d0c4a30891278e27289e2955b0a545d04329899e04f476342c785960b1c1b889ed06860a240b88329056607a40598d830ace05ba01fc91b084a06cc2e1855b1d8a3bfc64f803f053e26945568e569e1b0ffc73b8590981330244724581901616043e383ff1e193c866618846988b17146224f1f8a4e25426ddcba306de0ce223dcda706bd0316270847b12a102ae25a80c50156006c4a88dbb09ad30de3028c36881b102420689208d3b173434e4f1d83ca078c13c819a9e37156c4ff891b1e330e4c4a44e4b852a392a78bc4150891392e0618e4a9a67337c699835e9e2b3a1446f4f13830a06ac0f14c5b85da0a3462d4f118dba3c3e49288be890b1214248854c848305441208245066d31fe18e8bf2933f267c63f8c849e1b15744958f0b9d1e16424c5c8470ff6262a3dfca79074a1efa784c86b05ea214a783c18b0b190efe1df8a849e0b156c2de85b29d3b004c74e47bf94f219242b183a70f7d3c0e45b82e711193c062b387ee842f085c1004eff83662b120d6c567035a3b1277ec20f0aed1eae3d58efb831e0d7a4c5c81b13162cfa77cc6291875010600980150081294601a8a509def0f1c6648cdf044e0db277ac54f144d3b662e78ed89de703c44084cc1836633020dac3a5036a0a7c16f4b8390322e0c40a4e598ca23962778c87b0c0621da657ce77195d3bbe47b8a031201334e2ed8cd29dcf0e9469146578cae3b9a54ac31715293bb62e781de9dd70e5c32886c89dd305c44ac4ee7826e1b2a772c19316193b8e2ae858e9c0f101421a8e0683cf09ec0f382250cf53b8647b8893179221ea76fc3a712453b766b7892517a6225a6b7c8a91ade22f276dc55b07fe317434982a5007d06c60d88ac49db306c42dc4b3781822cda69fc29f1a7d3b5e45e887b11ee22a43f188929dab0b8c4264ed38aba019264cc61b0b19278627b89e094d30c4c1b347838c9a29a2020c7fb0082319c3c147e7862a1f9a1d0c3a119313b460dd85b88b6f17142db4ecf810201ec1528e8c894b129400a4ecd891a12442d94e8d9d1a0cfa29dc53b0a7e1a6a765c249049a16d2764c1f50c3217e24bdcec7124625242da45b78db625ea01fc03f008216da74ec017002a3a72763c5b718da16ca762c5b5091e16da761c3a30742212a760ccc90791178e76088470bc53b061838c7c9d7f1ecc2fd4ebd84820cda75dceab10c53ae6098854c9b4b369445a4eb783f61eda75ac011067d3ace0a88215043e0cda758c6d9107d3abe112819a9c5f227c45088ab114a10c4454426f84de38ba756c501178217a434d45e3853a0c1c2f1892305b13a1674288d49d57216c42f843110b13a0674088b49d53306c1d9458f8b1e08942c54a07940e2402753c31d15313a961c786c69d470e7c3634ea19222180c47c4c8b911622544498c8b11111c263dc87fd10721c2274fc7b10fea20c43844e9d808200f426d4e9781ae0c2474b8ade9d3709d40d781e498bb158462e4b5b85462d6a1d6c31507593a664af8923137d29c61838a709c0f381c26d4c7d853a0e6c63e497981ae25e274bc92305b53a5601e803f05b539f636d8e7c9d27157414b818b1c6d3a460c987aa9d1f064c1af484b8ff6211c4254e8d97460802745c30715313a2614e82d69bfb10446fe4c4f87de10f250dc3a30d8d178e14e8a1a8a07140c2f18c4e9d0f1b0435e83710c461fda742ce3511a53a0e3d98d509d0336944594b5f8aba2d7a73fcdfb1cb934861828d20963313f458c46cd874a1b3273ec5dd12f51b3636686470d891dfe0098017002a1dfa73dc21f0cf931be13c818f18dd2a3e27f84a3151d39e61ba8d6e9a77211c69d457d8afe15f268bc3a51a2d2a2609f8a889bc719746f14c9f8542327a554c6490d9e1b0c2b185290d8a04fc49185bb0f7e092c24385fe9277023c49d4935955224d269dc7fb1a75057e35c815e8afb156c2be4d9b85ee366a6f5c08f1bd5358e0408d629a2f195468b4a8981022a22559c52d156506962ac81a48a83150c2a041f7854607da65bc39f196d394e2958e529c5b09e47164de38b2a378a5c2c299170934de17f8d369a4f14946934aad8ac22ab2419c1bb1065354e36a8d5299db0a6467643e387c6117273bc22706bd31be18b8c6e9ceb) (q (ReplayFast.packedGroup 6 0xd7c29b853904dd16962d286929a5f0304697446f8aa211ba6cfc0c11b3d195e09c8656967b0a6c730437d8d5a0df24bcc29f12f124a60868ece85330a647974787853a2cf2150c2950f0d043e49480c1853e043a03dc0c100f50436086807a81bb037403d40bf817e01ea05ec0bd00f502b6056807a821f0a8403d409b813601ea00dc01b021d006600c810e81c300640704f35921e21ec45e89f911993cc66ff852514ed3c4649f88a8931f1b5c63b898e9e1f13cc7454c0198023c7a6dfc88702ba22726bbc6bd1b7e35da631cf311bf6225448b8ca50c0213cc63189751e1d318e3008917112a3294788431b8bae13dc631831a9e67274c4604f318d9e3cb6796859798ee0e9c2cb4f2f831605ba796c6cf1e571b1c3628651193d202e4058a5d00f53ca6487891711ba3c9e4808f2311d53c96473886f10ae22c44fc88c099830f3c66083c8930f1e0c4c34807900e311c03d4f1f8636225267cc11f054b0a8c15249878026192c4c3424385ae090c4c74cc1848a33c2545c6dd15751f9e48786a711cd1f3e0e284fb0f9e2bac46c47cf971e1f9c48884b7038a239c28a88b912220c243e78a8b19812fce0618d8495d714dc576495598b20e7c36786c70d8a14ac2948c6c8fcf0c244aa47cf8f9e244427788d919f2223c3f383150a022fcc01d8aeb11ce3a5e0638b3899f3071436e8cf911e6346e2df8b6499f3243c45c8c650f9e24441538db706ae15bc53d8ddb101d31fe28089e88f9f2aa4482454b8a962932277c30909de2bb448e842718fe04fc3e786911d2d31fe4038c7e8f9f13bc48e842715da04fc74b8949053e0a843e7497b92f63b1476682d519f131fe68d84cf1349066e6328edb09ee013427085cd0335319627d8c7e83370c1c0d98add135a319410e819a9ddb13f44ae4edb860e2fca76ac1b30b713af621280929d770e8c0094eaf9546242274ec083029a149c6554e959d0222f273cc0950909391e6e18131826232aa722cebb10c92ede3058bb69c6338c44298ed5109d38c671882e905ca21aa718c88105de219a6e1c0951955323e2968c8e9b371b3c3634d978c9e19440094d478e16238a671c13d19c534d627389749a53237c25388ec9a3b129c4724d0591620ddc44e40b1816201ea06cc399079500f606c803c99eb228c35788e499df0c4c15f495f91aa1454471447788ee23822d3c5ef0bd2169c4af88f68b4f1b3c29286c30b4e13624afc85911e623e447888b305de09944a88f1f09ae12342d5801312be18040bd889f1b2e0d1c1d8495f9166257c216888899cf053c36f83ce907720ec4c74cd390ce2ad417082ed19a61b7c36b887d02ba21a4677884d029e33241e2c29d078a339c10a833699cf0a7475e809699a721340a7886719a633bc1e683c919de087c5ed8ce719ea1b1443e4cf599de0574744886899df0e541c4887d02ba21a2669c84d029e291427a835f04fa0f3c1e68e770726004c2508ddf0a99291613b8d34931f263c7298a449983244445288e701fe2362522c52900251d462778751148a035c2a184d485370a6414d807a993f14a42958012854b0a9403d49f7850233bc4fb4c79891a0b1e09e801283cf0b8416340d1836617245308ce1027631c46828cf50ace16e406e80d118f233bc02681e70336078a63cc1b30b9216e4661801304ea3a6c77684451d5e19ea63ac3051a39319600e856715a1207e279895a869b1f0c485431b91560c6c3008bd3122d0c6e48b855d0b1a05c4745887d11560d34432831b117e0b8c4ac434d91560d342ae858d02e23a2c40f887c98030a9c47c83071801318e1538c018aba2d6c08f8ae5054a0ffc03d4bff9db62b9205dc0f101e6027405d46658c7618f4009446f8c4e11bc33243f38dce0fcc3744a938c962a4a5d2c297127a397259fc2ff13a12cf61cd8bfe95d713ec18a80c301f50c6e27d831b0d412b0e041808507512aae46488cd118610c4462452f8a5e004a545c6d91a8e0a7452e8ca50d823a1c1b88e9501a20b62524c1fd1c610df6318837d0d7d121e24385fa93ab155c575498b8802334a223c41907f6111a425cdc31225211e2b28425105f1344291832989ae0ca4268445f8912117a413ce8f0b19065e11281968be3158c24385f090371ac448b47fb8c96193400947e3871a004a3e8c51511b91f3e68d85bb12461f2e09f882688f70a5403f407d9a1233f203dc07b00f901fe1858cdf08f501f603f807d002517c62f885b28f8f33241c683ca8f8706cc2e486328c87190c32080128f5f107455547a78d4a247c5f586e88c67158c319478785f62b7a3bfc9a10a4a037c609477b8da61494364437589fe01241ba477582ee00143be82b102362b0a3b4c6af11611d2e1d283a71982004a01fceff007e06cc48d894902760b6c2128d288e8f1af411e86c08da30c5c4ea4597802614a463c43eb94422a2c21e43bf874e004a11ac5fb0f4619f41f584a108b904be13282ef038d005e29283be802b0ad4158811b04261d1a009c017002a004c42387fb046a1e1c3a58c630da2005c0098015046a1e1c09780170026005411a87870d82165c3d387d08ebf010c232474b8026005c00a874b0f5d1d56345828b051a1bac57484b10c6216723a5c0170026005442387fb1b36206c3a58a4b0ea91d2e1c487ce8e8713c45d2404180822cfc00f8b3d108e) (ReplayFast.packedGroup 6 0x8ac06384a501ae0b842e285c910ba241c43a8043178e10fc0788b4108ce11cc3a545b98d4a09d400684250182109c2028021101e16e4419801305be0b5c11580c7094a035c17085c50b922174483887500862f1c21f89df0d8203c42338df70e97045c4a945b98d4a1b0428885b884eb00342138275002604fc2dcc0df01f109d60068cfb073624d2006c601101e06b400682750a7b286406e82d50aca16ea13ac7cb09b6135c291853d048a004a006c1ad001a136c13a849f8a46149c009400d835a286406f80dd0aca16ec5a8800d1ad90b2e2e48ed484eb06ec6ee8b50835b0b2c0d688d7084a030413a42cb901e190c0d688d70a4e037c26d4275901e18fc4858643035a235c06f86230b62308c16f41ad901e18fc48586230f3e239207cc4dd09a9024e4078641010a242c049800f0b66108c49a80c101f103d653f88e4812722dc483809304ae021434882cb0d2206b406380f4835b06cc4f982df111a0dc45fb4093901e190402082f305ce06b4007885d111a159470089f28043203c30088c70b8e008413a88d70126020c04286411eba1ebc24f867b180e1b4c4858691059724d407cceb306e2317a049c8c7012603e442e880f0b8e128c27f844681f3203c20c85c70042038c3a54093901e231c2e380f90126190c76880128127024c44682cb0042010443a88f10fe6228a165c80f0b8e285c1ce89288127203c2e38a1701260bdc165892912690b2e1b8839d074e0b2c67a890b14ce16e2049c0c1012609d446b82d906e20e9c62f890a8e87190c49185b881f303044638093004221d440785c70c021d0c2518b15120e03e417d8301111a31fc4d282df037616c4009867b02a2085410f8c97021a0cea64bc8b706ae23c438d88a298ff203c25185c70c02325c1ce8c7e992f190c64b801298ff33d40f388b681f3030427f809305b20b6c7b681b912463b7c0a5839d1a8203e405e8dc4962b1b6458a4743918e203c25180210182024c13a88d70b8e180440b87430cee19ec36f86d31216317c1b889a505b20b7c18f81bb00f6397c0a84c5f971a23923a1c093101e188c31f85b11216350462f82de812709d446b8093080a031c68e84c48127008404980d30096203c2e387428127203c2e38a170042190c0498e010e97012c3a14275901e171c20f8a1712c2037c63f4021901e008431f8d410c02111417f88b705f2079e4e5888c804318044078021088a0bfc45b82f9111a0c1c483810f0366171c00785670aca00f416f874b073a35040f388a2804306cc66185c70026190c13a8020888b06cc661810f0b8e2984670813b0026190c1228e9b1db2111433d4c398daa37ba32dc6791522196a603c6df0c86301c61c4399873233fa63fc6431d7a037261cc643002609dc33c44a5884a109c06f84a501b9282621280c092a723c4307870881eb2ce447240419ece31fc4a9829505c225c46aa8dd30daa0e5450482d71ed60da461c80f5148a01043228f5e81eb282407a8d849ed70f241e380f504fa3daa6e9c90905c23d9c63f8953052a2eac6e98de49edf23c430788391ba223ea615c51f1855254e7b38c7f1aaa21d444682eb120e1b6c17089529edb0e441c980129a1334241504f6b98720b1263fc8751ece22dc17882e3120e31fc4464f698db2071263fcd550db231fa7b3c87510ba0bbc45b885d10ea0bd47b2cb8f120d3d8e36f8cdf078e3d8613e835e9ebf327c3644f5d8b8e127c33b4f5b9eb604d400c4f5b815e04d400d49cf8dae273a7acc4dd084e134206cc14d01b12ff6507862f17f93d5e63882d69eab306c0a449838c5e260a7a9c30119cd3d4628d837b0d81388e3188e229e9f154434789db1e9b0aa43594f45829e1b7c3684b19824e1b0240bc4f312b905be0b788170b7e2c6443f8b8f112e13cc73588ab09a622a240bc89f171e225c58c887f02de22a47a284d3114a22ac2e284f3102d3d2e27989b09e8b3d144544f4782860ed25d6c29517e62eb469fc22306bd34d614a8d3f0d26159403d40e18276038258cc16f11462bae14a893c933b2a7c03d43eb85de010c2ad83eb133a27e2505c6d90bc91b3636e8d3482df1b34451892b0aba05bc2c3c5d7141505be2c3889b02de1b3445084f312b6229436788ab1e4622722c3c16f09e62bac2c386cd114613cc055855d07fe3cfa2c3c6cd114615740b786cf115613cc4ad88a5114222747918581113505be0b788ab1e5a228a0b7c6cd09e61a6c44e8b19038a1a7c4f488a112b62294451855d1e46226c05583ff0b0e03141af8b05059e07cc060816e92b717444ad4b0581ba0312556caad1cb62c14650c55f00f51b363668b8f112d1b367a586cf1e8e1b3464f86c719421b0a7a3cf4b0d9e13cc44f8f4713d221fa496c551141a30943eb806314de24b27a5cb8f09e638bc45586d9112e22a44f484d310fd1e5636c87949d5b1b3c7564f498182047a7a3c8a9114a3d167a089269e87053c18083cc9e83200c4544f3f81821a4a79ec1b3021e0b7a79dcc5715de06bc0064f378c623cda6e8ce0d1ba1181e303835302fe2e72520c37b14813ce63168f3786f21afa650c3a70c8a3282797c511099e1e6c35e4f2b8b863c6c60745978b2e3caa767cc9f0d8d2f862b285671b55168e2d18be081330264240852309a13986202845f8a2213421f6c4dd084a0fb422f84d084df))) (q (q (ReplayFast.packedGroup 6 0xc6450f86090c16040a18cc6291ce104c636283a709e61b3c18c863f0caa194c3688c9f0026020c0984319874e13cc3678e6b0dfa1b1c12983190c8a19c475c801286331b3c279869f1cd61b141d38ead0bd20c6472380831cf11bf636784f30d3e39ac36283a7193e191c5dd46c5874e203c64f86510d8a1d3c44646c5874e203c64f86510dfa235c15383a7101e327c32886551d5e14ac362816e901f366c1cf86cf09e62b0437e8f2d02de3abc4f488d70d8b39a436247ff84a6362a37ec6cf0a4a267a1d3c74f074d1b1641187fe874f1bf436286cf09e63cb475788231cd61a7c4ba81c5060e0e9c1d286c90a4a235c3ffcd1d0d1d0e9e64f8f5f074e004c60984a1093a17a237ec6cf1e5a14ac734816e8d871b0c41b8c9e8d8b2aa475786c509e61b3c4ae8975111a24244828927116d1b163678f2d11e114ae367839f12aa3a8c3628a85061214ac37e474f8d9e271a37ecc9f0a52093414e8eb519591b463678ccf1d9d16e63ff888e894b36dc0b786b91ae6398c3018b8f18190e662e689fe8503057444041e78aca037206ccebb0d8d005e5a784b4801b005c46381e709e20034485880f0da6128c07180d9094a23941cc8281126a1dfc46b89630986254c1158c9f1d45130e25385170196130a0f3c85d01b222dc75781e701b23abc35a893506820a5c16444a581b222dc757802a801b036445b8399001a208c3528bfd11ca3d4401585b881f7012478984a309fe2a3c22783e1017a380407d41438a463252062c52718d5005e00b8d411216036445b80c506f61b4436040c58732036445b80171a82242c79b800d1046260c252401782860034062890701b222dc1cc88230502203c75788e50da6005c46b840f0d1e389c4c28969047628ac4e986fd0c46029428b86c912a629441b8835b028a0bcc1d94017901e1b4c6588017191e0efa0a1c1430e9d08ee2cf823b0b351e561bd8ea88e9f347446b41438d0a036445b86b50682084c1ad834706ae228c446829d0592217465b814312150b2617d8baa82870e6400680c5120e208c06c88b705e6260c70587b90502203c32e883911e21ba46e88e230e7a0dec0a186c11c820ed2062c83b0e9e235c2178795001a203c36c83e5018a0b2434f483b8e9e250a3cac80f0f2a20ec3a788d7085e0034055483b901e1b644f447cb89c20c2417e80aa8e9f1d3c446880f0f5f1b644e3474f8e9e3ac4407474f873221d4020874f006e06843d7885d11e2036445b835707321ee40be883912591ebe7b4880e8e9f00341cc840f1046167a299c5330155036606c8f648e9702fc07d452f8a5a14ba37ec511073214944728a3711ad036640780d90b6f1b7c41d43358dbe09fc2db40d9901e1b7c1d58399001a208c300890b1a82036443a8e0b17fa0cd446384a306be12bc31186bd0d7e167436881a30b7201445bf80568da3146c47245b9801a208c1cc8e0b0f723dba19ac00d101e1a5421785eb1ec23504006882312160e645fe880f0dbe0a0430086790cb6188c11582530d7a1afc09589531502223412cc2f71ec5036640786df0c0209fc12c814d066a16dc06c88c68b6f128c64640d986e2203c13f8d4112160364300842f009a1afc3118d5109420d7c0098923071638b46fa86b488fb0bfc63e4399801a23ea19ac80f04fe350436f86b50682372212cc80f04fe1b7c12c82ff079909661b8880f04fe350448586010d7e188c6a881ad89423db206cc80f0dbe053c27a81ad131a0d7c648827d09423abc06c82591eda1b4212cc00d0d2a203c30085eb0d6a19e432d834104a60f2a06cc80f0dbe06b475784f5192212841af827d1aa6004c51280d8835b053c40786df0d2a00343008259193e09dc1cb86d103590966300880f001a1b7c28886951216350412c86bd0c4637a436f84a30bd609d67b0867884b3180440786df029e09fc3688ddf1ed906b66c88647094617ac33c40f58026128461c40938da6210c64f86c2804314ac1cc400d801a235c13a890b1a8216dc48380211a3a30aa010c2590c02203c010842f035a0034049847d10ea0eac46b82751216350414080f5111a0cd42dc8a8112a516e6205851d13be029c0af83810e321d3a19ac28100862a044a9840b08e610fa07ac601101e008421781ad001a024c23e887504ea242c02088d704b20eac6a082810cba0bdc07a895300b216e442e8043066a05c455781cb006e37aa2dcc093052a1804407800d04ea242c46b8d4112e2301c33a85b90a221b04472837113462ce22dcc80f09ea324212cc00d04ea242c6a08258866b0a5419a45b7812616dc407447d8b92003c13f82cb0aca27f212cc8d70e8e14544724093801a235c13a890b1a82008414088b7012621d40208a410b7201a412c8379076a00ac215847d047607343dc80430df916e607a8a41094b0a04015895281eb102c07a42818c1a23c2049c275001a235c0d68021085e203c30085c9001e0b2c348856513fa0a040498c45060e034213ac275072a0e7c49a4275901e1b4c4da400d835a003421280c104ea129448586cb1a2e2aca252c00d084a030413a84a501be0b7c0d988750b5626942dc8405035a008406080df05be067c16c82e1101e18043a5885d054222340af892911451d2e02181cd184e10fa252c5b90d4a09d400684250182109c2028021101e20cc00982df05ae) (ReplayFast.packedGroup 6 0x16a40dc81bb017a004c22d85f692db10144af4965880a1704412895f8116024421f4267939a099a4aec2951761256e2b18b2c906f05342a486651aa11d3e4558a4b1129176635a86b106b6183438140318062336c01884f319b2256c36e88bf122e20dc3a78911006217642e688f9012a240c3018d2912ba225441b89110c06242c01886b31c9a0d044558b85052e297403d8cee92b713cc4ad869e92bb3d3c48b495b860e00c24aac8330b69254e2508c90929f339c73b8a909287149436b8eeb1285252636b864917b1250e36b8c7b1ca6004a496c6d3124318e436147f38baa2eba108c1030fe505661088d0302b11fce41387f311f220dc6d48910906f3ac401846fd8dfa1a3a413c4f30fe63a2c08180308fe72e3c3f984f309a622e45e9860311663a2c0ae47f389a62e3c3f9881f11651fce2698b8f0db213cc758886b158e1fca40fc4f312b5203e08188488f732e5441e46fb85d60bb440a881104fe0e547a141598ae2056232cc40109e212d21ebc3d7163917d614a8c5718222b7a160c18d052a0b0452e807a8ba30a546a445338b16163c30f428f8aaa0a3a240cdcd1b820b6223bc119023603ca18dc0bf09690c3e00e856b0ea10a6678a847712be145421888ea83f30a9434941d9890217e20b2c4e10bea14ca018c03112221b6427989e90636233c43e803112221b6444a8165038a21920b2c911102e240c40f85d111f205f448b88490f9220341748b8f117e0d5c158828b125904de05583ef130100c6279865d121600c447c8917026e1b7445f8299112a0d5c43e82e303b209942ae830f18c607e43ed816102ca196478f83b10d2e299232cc165164a17e42458659174e2bda187c89511f216fc6008b6683f3076400e890b006223e42ae81f903fa1d420fcc03111f2242c2ae81370b1a1a5c0ec801d0dba0a7c3a881f902d20b5c16d813b07510a660ec81370dba22fc485803111f2157418d88cf10fa0c3c0c5858d0d2e33b4061835f10ca07cc02182ef0532067c51041d9826e242c01888f90aba0764187882706be1a5c0c982c50b220ffc03d430f921600c463188f883b304dc36e88bf112a245c65289ca826f242c01888f9122e157418d88cf10fa13cc4b7890318c604dc46f840f172207144f48e3110ca2254021807702de313c7748590826f00c447c890b063613cc34f896f0f960ffc5ae8b048063245c018816f0c062e3c6a740318cba32942b7890b061e158c018890b026e13cc2b781d911290c3e18d865d120617a437d87b9112900c6311865d10fa3294279880f112a0c3c01888be901f13cc2b781d9972207622c3c14d0f8d0c6e18d89030b0e203c36c86dd0f72225447c8917117e24444858ba50c062fe40b7480f89fa203c4f48894826f0a5c40587f7106e04dc00c483b852e15ac588807b058520de14b880b03fa1e8c524480f8636240c2c3896d0bba1ee643e891111f22ef448b458792161574631858686370c6c776890b0ac613f42e589170f7226c40ec807715351ee627e85cb0f710c6e27e85cb06361ee6508889486370c6c48547518bf217f4245845c8e9f040c65246d1866e0e741cd80128a630214040853086270c4c54c40cb8196032449046cf8da21b3a1cccadd073206cc18389ad0d220b5c10e8c188deb01ec15f46d1920a1bd43688b648dfb129c46b46fb89e6284237ac6d109e61a8417e86d109e61a847a588b710ba223448483571af21b443118eaf085a357c300855b168a297c2c688c703a205c44fc88748de313cc18746d18da216fc0818d5512120224485457f8afe12d2368cd790d9f040c48541679a6a059a366cdff12011b162df8acc8ce318dc2fc434d869a24422f1c5cf135916ae06b80c515de2f442918012812f0e54180814f1e860f2410f809717b620da2d3c6d7129e3b3a1d7cb4f1b750b1674782c1075e0b121ecc40707b22b9c072843c8b47173c4ff452b8d562df2277c40f115912067658c890cf50ebe3488f0d05350eb65e383af19e50e9e2b08ca0863b0ffc2c840d9993e036204ac13109ce0c5404a853712a232140b986f50969076648b88bf11f2249c4884095812a321429385230026139c26b8af30d3e0c540988103060e0b3c2f48ca503b212d41f28b510c9a3cbc48541d9988231546d0409589ce1a7c579831502621b3418380c50bd2025421384250b5632ac00980c1099e0b7c1cd816f1dae07644b9860317a616e218ac4e713d20c5429b8c84862b139c50884e70262013434b84430a6e12d41af80c5062a34d42f44315852a369c71c81af035635b20ecc5a710e104c609884e703b23a9c01d875083b304c41d6831509de17a44bc8f3a8263120409884e7018a2bbc29185e282630e9c0818b650902173409888f71202399c202897e826305bc1d38b65151612042e6831d09ce2f0406280d712fe2bbc0988c350a4607642d182dd129231cc606448196ca0e9c27785e8874f2d942738ea70076071434b80d70263259426a41038d9e071427986fb0d9e3cb40818525026213cc73585d70d9e256c0628c851b861204609410391ae040c75784f30d9e1a7c47284a705fa14ac4468abd02dd040e48486cf09e604c434f8e6b0bb225bc4ad81030a5605ba081c68b1d5e0b8417e8d8111f6155c2ac87fd10721ee4472890510ea22dc42e888d14de041c37386f10e72)) (q (ReplayFast.packedGroup 6 0x2074525884482cb05944088295011e205417c818d0116023407980b3057e06341a081ff0b110b1e17c85db155902460488b68831b063440882ed05e620640ff8820855f190403e41ff811e11ec40a418d811e20540b2881905ce20840a7818d107a2da4311809110921b5c1ca8d371ebd0246311808f102a022c0488625107220d40d985630b7627fc20285cf169507260878f2a831b0b840b2881905ce2084047881500d601a4033805500a2014c13f86df1e8a339c37d837107123db41a08849103a253c35682890baa172474f8af1105a154471d832b0a0a1b020b2c08f102a03e614a80eb862202be0c6835e811f0594420808f05e2208417a8811029e0bac40c82e101d620f436f80af06c626a2057c1651082023c17a881105e22084422814f01d620f436f82e103921ae440e86ad015e0dc46f283c881d719c40e440af8392019c034805300d6014402a81ff15e219a405781651082023c17a881105e220840e481ff0dbe39243608511131902be0b28841011e0bd440882f110420bac40c82e103921ae4033806900a601ac028805503fe2bc41508d09182a0dc440e8ab90d821afc2888625107a13a44a9408f811e022c0468845039a067c07c8623107203ac4108e75076a17cc1a0834706e2206440e829513ba1fdc16f80af0ad22962075c0eb0392019c034805300d6014402a81ff15e220a4047808b039a03e42cc8a7f105903ae07c88390c46023c04582c7108a07340cf81bf01d60bdc40c8b831496185c2ae881d053a0e243fb87b70bee345416f80dd03f6116c00940eb855e2044047808b108a07340cf8b2102e20234244881d1496206414a82d705b6031c07580b30771122614e8cc6855f023c0458845039a067c04682af076a208418084891052315c60a8819097f292c40e448983920b1c42281ff0d4a0abc3608511011a023c1da8821096e166a157c06700d2014c035805100aa07fc578808f0116072442281cd01f216640cf83710d7612fc244882110520c0435b82dc81f307fc047808b03920b1c42281cd033e1a9421586bd0a2203e425b82af102212fc410859b8dbe263472444bf86e20ddc2f9881d10320a5c17d82d6855f019c034805300d6014402a81ff15e2059442081c9058e211407c8dfd0d4a1af4047808b039a0684590865d0f9a02343c485c101e2027425f86e30b361cac3b685510c22060c15786b28913315c6928633103103e604581c9108a20a435286bd0a220234577881101e2031c07c42c78cea0726422884902ca2104047808b058e206424482f105ea20844088c61033e0724285c17117e5122616388191092023c045808d039a067c14a8c6110420ed41b882d705be0bec1c3c0c71de50b1e163883d10920594420808f01160bac52581cd103a067c1cf829d05be17cc41086d519c63a92163c84902ca21040478091108a0e1c40c850b0be2292c418819f103a20e42ae839f053a19ac33682df0c4618042fc85f7127e07ec24482c6870f212415383871042263c41c438782ca2104422806700d2014c035805100aa07fc578808f0116023404882f116421f4c0e68e75076a180c0d0834703060e1c38b872a8ceb20f4338c1ff00ce01a4029806b00a201545cb8af082cb05944224669972e20f20b2c165107a019c034805300d6014402a81ff15e2023c048866b0c4a203a319c5f31041142e033806900a601ac028805503fe2ef457841658c66208436d81ff1cfa142c72483ef15760592319c63305de3da440846338c6620640ff81bf1cea385c1a0834706e2207414b8a150ec605840de808504921b42319c2e30be70d5c73a41ff80d601a4033805500a2014c0ff87088b83022c04682f501e5162673a882083ff2bac0ff4441861a053c5264225811e02445ca41ff908a023c035806900ce0154028809100a6162441e81ff172a3a7a0ffc1ff0b1220f411284410ac6023c04885c10b1a188c30086688be3023c0458c2c8b83089422085630b1a17c42ff41ff8882158c2e081ff0b69170611284410ac617ca0ffc56308823b2c1128e0f02d232640ff4589844a2064035806900ce01540288053160e3a7c2c4819f02fa023c04581c88b13110431942258ac606fc035806900ce015402880530fb6162474f8199033a058411285c10ce220f22e0c8450882158c04780910c0619d22c4c1bf0fb611042c485c116be20f22e0c819037e1f6c2c481710882158c04780910b8221043628ae30c0219d62da86230cd116262c485630bf217f432583e28b830bac5904441908a1704170805300aa019c034806b00a2110474f81bf0f36210417882f505d62084408881909ea0a544b8814f0ac61ee43008603107a171c36f8675148a00ec648801307ba25cc6ec47b99292212435282950d660d04164479b80a60154033806900d601442208e9f011e02442e287b88b83014c02a806700d201ac02884411d3e023c04581cd033e1e6c2e0883c92cb037c683479b8ac6022c04886370b8e2d342dd45c1811e02445ca88448b0b0fec25a444192ca16f441e85bf1082158c047808b0882206417581cd033e1e6c5b444418b8220942de84410b7e210417a85851021110641e8563011e022c0488b21088205c41f78a630b2116164b285bf10820b841788821052a16144b8897512e635f24bac5630b76341c16d49738ac6) (ReplayFast.packedGroup 6 0x3c028807283170144379416580a21c0a02fc05100bd054602886fe8267014437440f180a21b92070c05115d1036e4398871086221da06ac00f0ddd022e33e8d0b02a101b616d80e105ad01ae2e78563130d00e636a8c8f036d00de7ad84d6806713e46a2829b01861612007c03700660b840078285100a01ac3f281650ff20a5401c87d505ea1f6403e81b3010610744ba87fc807300dc14a806b0fca337c164403780660b84007806b0fca0a1440281650ff21f7417582ed0fb21f542e78049021e07240d98c0f07723c7201ac1710ba100ce00781650ff234ac01a87d9006600dc0e5817117161f740358d4b0fc900d603587e5006600d404587dd1c960c2c3ea80ef016634ca010c1330a99003e007802110021ecc3fe40218fd200e43ee808b0fb2008403687d48117202403587e502ca03543fc406d850a2014404806b0fca053c01b803305d6292c3f081cd04ae0c0467289cf06c6203201cc7e900d61f9423d87d9007600843ea84f5088100860288285100a01ac01b803300da00d43c0803905ea2f1c67981cd087e03c41048497022e0c6a007c0350072008400780db101a202426e808b0fba1a940b287f9149e1fd43fe855b0b01022e40486a503fa13740b287f90cba022c3fa81b10c461af428884d509a210942d880c501ba05943fc855b031607dc2c687e10b8605720d8c08b0fea07f40b287f90cba0c942938013044a06c41f6815d02f61f82192c4dd02ca1fe42688425018a089604587f502ca1fe42ad81fd09ba197400981b102ba36343f040db83fa137432e806b0fca05943fc86d71342149474e8ce90d920e5c009408b901201ac3f281650ff2022c3ec80d594961e143f0400f801e2002045c17d0115003e01a8039001e00863f683990989003e03587e5001e1b7c0b287f909ba00840a6852709aa13441af80d50276109413e83cb0806036c66f8c55096900860fe8021002507f60b287f903cf148c7ac402182ca1fe43f4800f00d61f9460385c90fb200844068d99092614d414288050fea202401b8033007207f404481cb0ae610ea010c06b0fca05943fc80210a4a3d640dbcd530025062e0b8818703161f643ee808b850a06dc402400f82ca1fe42ad85bd0b1612cc0078b0902e2202404587e112b21f74748835e811701ac3f28cc90dbe022a007c06b0fca0a1440282e1058a1f7417582ed0fb2003c3ea41b785d62c8a045c1650ff22c240b885bd0ab6202403587e5180e0d7c0a6827d1d220f3c3e387dd05c225643f0406b8fe2022c03587ec8117022c40681650ff214947ac87bf0ff9022e1428805006600d401c83250fb20bc404587ed09ba08943ea81b70fd22f1c0598a3d087906de26e80c502ca1fe420f847512c2050c28880130fe206ec35586bd0c4616ec0db81e6844b137406287d902ca1fe44bf8225070e035c21288330026156c0608c5705be1f744bd839b0b7a05743f04399894e1fc21c3c03700662e2c0e5850b0fb90c960b287f9064a0e1c3f683990fba27cc67e87f106e214f43558a66864b05943fc832513e61f741ccc4d310110c9614283250fd21ae40b287f9075600cc01c8363087e124c1cc8425084e037c26784cd01ba304c0098567150e1b821b1c03901ae0d8c3f64325864a0e621dcc56718e10e663f6838780720d8e53f87f0864b05943fc85cf0366258420f8967142e079a01fc2ff007d003e0b287f90ab617240d9800f1e3631d4321431b8de62dc218ac3950b4d0a16081880d050a1fb418a85150fe10c5614287ed006a00e4263428582ca1fe418a84eb050a13844f58094862b0a143fa81650ff2040c36c86dd09ce203440088090fca1a94493831b0fba172c18a431b8d4a0a143fa892714221f72142c1650ff2156c2df828506361a640628847105e25ec41980c10b6a0b7c68387fc863705943fc84e712dd0a160b287f909ce2d9a123c52d1bd908962918aee84330c144bc41ff892610fa0fec2f515de1f520c6c4df16dd05960b287dd1dea382a0b2c7fd007200dc4dc87f50aba202452580770fc103ce1ff80c081231e8c0fe8218811f040c018408b8fe201ae2538b2880d315842af831a80cf0a540d98cfd05f227cc6388be1057d01567a088030d5e23aa029cb8911b90146045884109e6022c4208103109201440458841011e20542ef809080a3022c420810310922114033806900a601ac028805501e62bc40478815060e3a2c3518e9f0db210c441e40f3811e205404588410b9a0c1c76d81b30d3a140436e84fd0db2013450e8285048e0e6206cc4a10025024e36980931086191406c408d862e0c92045c08b1042059440c818d0be62112045c1ff031a022c04683871022089407980b30cb10896112882903fe023c1b18814870f089441481ff011e20541958363904a0d8c41a896d12350d8e207895e8657176c637835e844b019c034805300d6014402a81ff011e205417f803f15e2059440c8845044a0cac14e84be8657023c40a818d0116023416c8cb5070d08960ff808f102a0dc41c483951eda2a6c42489e7107a175413f86df1522185c41c41ff82ca2064112838903fd0896029805500ce01a403580511d3e023c40a82ff02ca2064422822506561b7c41e4091812220f2195c05300aa019c034806b00a23a7c0478815044a292c41e881d04fe0c4666483c683ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8a2efcbc910e9172e13f8bca873b2f5457d8956846b063c59d421f8e8e015a108c103006213cc29e82111d2a3a2c0ae816f189a22da108c53d116a087c505881f054e0844006421f8db220fc435881f147622ca108c21102de0a7436c81c509e601dc1af83e50f6607d425a8b4f067e0cf41ce821f0cca08d22e2cc4d120914f608184d3006114ee62688fa89f73d443bc81ca89ef309425f44278ace159405e8f0084c7098c5db414b8296034c07e410b8a2a276409b85090e3e042a1f5c16f02ba00c21c3c88511a6249c45743079a2e14ba15dc2bb060e1b2a15dc6530caa34640098d010576282426d4307877e109c29e84da82c32e3444241379ea21d1c0fb400f87d62404081800f02c2218c48b87c50db2179441f887b026e23746f88053070d04de00786d9107e0c1c47b83eb0bca1ebc6c984f302c204dc48043eb902e003a184c475146a172c29d400f860e0c24007816707d50c262798edb001d022e1fb8578801f0c1c081800f085e0c22007c4fb10f6040c18388f7122e2404708808b0aa21b340b088630f8a280c5b984f711ba38646fe800f167113de0818917060e2aac27b8ca50d9a152e20289b709a1140e24c805f0ecd13ee66d830702060c2604a8f2882c3040c0b08c6518a2177c28183070262281a0b0c1c502c213ec14e830889f7040c36c8d728613152c0e2830916ca13ec2e28aed123a035c56f848d05b6177609f89228b8b040c0458901060e23742e286d90bd1171608189170bba3c8c487416182060c24183829501862fcc3f7816118ae1d8c46e8371197d152e0e2830916ca13ec2e585c50076152c1f5c3070206245c2528ddb12110c1e34d85bf16ca1a6c5c7881f121e16fc45e84fd119a218c1f5869b09e60c1c5b3469b8206175c484881f09e63a2c73f8d728baf0a7408f890887d70fac43d44fd8bae1f7c27e8cdd0dd21a6a378c16103791bbe3c7855b0b7e2ffa375c73503ed10ce17f810f03663432005c68b05160a342bc800b086501a6200806914a51b760b2873e8d2f1c640e6444b86ae0ac434389ca83cb0124182835f08960fec0f181ab1c021d2a0f1c1e3043a079207dc5e101f518f652a8ca4861f059c2f44241989624c2048c56b0121023e081808b806223ac5c788b10116134c443408b81161ebc473408b8cba022c378808e8117022c01886971b7d023e1208857011605bc018869710de22c468282ef011d090632e808b00621a5c5d68dbe811f23ac1a38ae08117329434b808f11c223ac47286dd110e090437788b1124e239c36c89250c020c3c1ce839b0cca004c2508e7b01150c3e37788b1194a23ac04788e10dba221c34b892711ce249430086d9053a090447286f30dd60d7c0fa8ba3046a0c3c7ad863d18151bce10f836e8ddf332412046e39aa212842c38012860709f40fa830f1ac1090637186d90d2e21bc36e888711ca23ac652830311620b8c1ab89250c0209041b8839d0736199400984a1184219f2120c29d0db229d419b833903ea07ec12086eb037a0b7c09a86651386004a375c5c50c6e19e2371c6dd110e23ac652808f11c2239c49388b106070c0c4e88f5b1a211b7617e808f11ca2384475803109e61a7c36c88e70862238c2b18a588db718ac0fb4697811e238408184f300621a5c36c88e711d610c476d88e28d2f13cc6b3408f8db6023c36e88b0811f023c36d86970db2239a34bc6e30d2e189437546e38dc62392375cd1b11c51b8e3ae8c4d02dd1a5e42b8f0f10de1b6c35c804b0dc61ba446080430db2239c4718625194a1afc1b8875d02de0bbc4fc8a2102e2067c7448697143e2c9c47246e98bae13dc2008547089d1b8e2df855b0db61b6478783ab0dd216345a286e28dd318042798b6711d60bf421688868dcf156c03b46e58fb6320a36dc9c70db51b8e0b88f248db729c4081881f006236fc367cc4d11c91b2614b8bdc8d8b073439881a6853f3cd4431406d853e01b235bcc9f0d951a8e14a82c88d3b188c77f469980e61cfc134467582e61352167c0c1059e02c2162c0c305f60b12338c5d50cdb0be455646699d1e352a32cc40509a119064908908877f0e941df463389ba1dfa30ac1ab1c7118461d38f0a8be706442ed8b3a8be3174c59d45d99c5222522e6c4dd11b9170636789068b63021417f8f6d0e2116be0c882f9162d169e00686b08b37317467c89288b1308240e645859e66238a2c0c1cb01e114b64428521910e30bc441450b90e610c443842999e2a145414c88e680a301442ec415980a20562065c0510edd003e007805101951416007805117e10c6600780510631015e007805100ad1406028800f1ba113ae0288c3687e7014400783f289c301443ba44cd80a2003c59a440d801e014420644c7801e01443d344bf80a2003c3aa401580a20052258c00f00a21d7a256c05114a111960288af48883014430a443b801e01443c543ed80a2003c29043cf80a2003c2324385801e01441c243c980a2003c4e443b9801e2f121ccc051001e2ac21cbc00f09590d76028835c870f01440078aa686c7003c49d4325801e1e4a18dc05117510a6e0078b2a850b01440078ac88017003c0054257801e1b9a112c00f00a22b5a104c00f0dd507f600786e283ef003c028891e839b003c02884b0839701440078706836f003c02885ae8363003c028870080e7) (q (ReplayFast.packedGroup 6 0x7e444e430391ce0b3c4738d2b11c2138c47542cf81f623b44758673113a2afc49f40fb81de22c428883a509961cd4476848101f6238c2e384a3011e14c41ae8bed113a0a7427884470606123463c8013134a0b7c16c8f3d02720b3c05fc0bf00f60c7a181c5c71602239207dc481099623ac3aa80ef11621cd447683a50a6223441ae83030a222fb45208a0f113a1d1c472829d01f606fc75985af11c2174c30b84868b5f144426588eb0eaa03bc458873511da0e9450788d114821d1c3d68e130b0b00ac26340fb80e61cfc2c288870902132c43788eb018603bc458873511da197428887ad05f203ec42b8bed113a16bc4708e1304d22e7c2804585899623ac3aa80ef139622c2240c4cb11d61d5406180ef11621cd447683a511a214443d688c114821d1c5b68481110e0d5c3a888e30b0a103c50786890956167c070815b0d891d4639a88ed0a2203bc45884cb11d61d541d288d109022fb444e829d0d7a1d1c520853106ba1d442368013027236ea3a8c5950cba1dd2240c73511da144407788b1099623ac3aa83a511a223045f6889d053a1af43a38a410cba0d743a8859519fa21bc3c5885705f6120423687748f171cd4476851101de22c426588eb0eaa0e9446885950d7a1d1c520865d16a61dd60db8b748ea323045b687ad11c61614523840f141e1a2425580c70b3e067c07082dd05f221ba39ac4cb0c971b4c49088e48997132c4768c9f0a6e192a340c1fb0aba1eda339c0ef0e6a22c2325c8ed18ee2392265c4cb11d514fe44e8ddb11c9132e35280ef1162239c2888bed0d7a22743c788e4890f19e429f867a874b149447680ef093e0d74288863d1a0a132c24383a509af0a74267cf5b067d121e29288ed1946023c47580ef1162221c492860106ba127c288863d1a0a0a741818d2305be0b6418f824909d2135c24388e489970d7424f852511da03bc288863d1a0a0a7429184cb05be092458886d08997149447680ef0a2218f468284cf0996239452c85691b3d0e960fd88e486bb0d741d2851101de22c4476864b17da2272325c39b06b918f665186c086bb0dc464f851106b9151606188ea86bb23b465286c086070d7418188ec86bb188c288819799461af2077c19711da03bc28887750c46329435e4303993e194447240f589561a3a077c0ef1ca223b2077c0f511ce1dd4077830311d6328c04486030c122384472863d0ce61a042a28cc90c9603d447387750c46279c35e86b501ea03bc443812b029e1dd431187ad060230541e2835d11a20cac11c8c030b41192e471864b06020a7424046e99c1e1d422a2c0ef0eea03d447388e50c0618f433988e10aba1dd40778545144a0d7c0fa8d8f0676122c1f180168d0303bc3ba80f511ce328c475808911ca180c470855d0c7a19cc1818a2506be07d46c7833b0ea2122c1f1801b1c9e2c34040814d19e21f1a339c3710f16279c32588e28c7b239c3d686e911390c0e300808911d503d607a88ea827f094c09f8491002503d63aa8a5711d618f4460833509461b7c07788871496227407a835f11da09f41b280890d02174c181800c8c7b18f447588e10eea188c3aa8c0911da1af433988e30c6e2392339c42b025615443858c4317fa0fb231ec8e50dbe1dd407788870c72157433288eb194a0534525889d071a1ad41a083cb14ea19cc13e863d0b191dd63d1879b11ce23ac3aa877501de221c525889d11ca295c707897c8f4f128c36f87b31bd11e8e1a0879b11ce23ac3aa86b48f3723ac0cb88ed11ca03bc3d686e9113a0224300860311c215743c9ce0f0bf11e3e3128ddb11c51e2e1c587e28eeb03bc443877511d51db65af88e48ea7010c20784b10c622d0c35f445b8c1a04ca10ec7b30dc503be475829500fe03ba0cbc98f11c903be17b829510de1d4c66f8bab12ba0af442b804b016605c46a6866906be01ec0cb88e11896087422d80ef11820fec52788e70caa35445d08f191ec503be04788e905ee030c077445b811e23a417b80c309e22304077c8e5008633cc2b4819f01de031c16e8f6d08b617f2061c08f11d21db43c488b10f1621bc17a88570186337c4ae478b8eda1e2423d88b08ed7053c27a8a4d19be1dac019803a8f13023c47482f105e621bc07c88568f0300ec4fa477f8aa22ff4280476d910e023c47482ed10ae0bac43782e711620b843a985ab11a2292c44e8389152e3d1447188e70eda230420788e5131e23b44eb8625146610ac4c285a10a3e156411c86c48edb023c47482e711620b84175886f05da215c525889d07122a5c4718f4511ce1d4c195876d11c2180c156c577055a1aca2d5c4f50b551dd61c48a4b113918f631e82a713960654458827f0dbe37843e38a9100251dbe2ed8ed28edb153c2a888e10bb601923afca4b11d51d5631e88028ea72a8c4c78ca48e97156410447359496393444388e51bf62382151c2a31c6d0b5616a8c708e5715844c54187830e170c643471f82ba219a388c0730ea5039e07383ce8e1315444dc823b0d891c1e1f8857480d313e40344703991e210c009852f14351c067028f088dff198418c8121876204841db463d994a2a8c36986390c791bee0a383b68de70bd458746e994960e64443453d8a7a003a07ac4a309e2364464f835f0a9a09f40a680f48d37174c20084f109460d7c227818f0095195617b84a11eda) (ReplayFast.packedGroup 6 0xbf42be8692850315bc00f816f05023c8c57e8a1082cf01840818031003e05bc04a8167115e0a04003829906e23a5c4df429982062e3401841678532059c0308095003e05bc007810300620ddc1a3800701fe21b214cc06109e6040c018801f1b6e0c3c508416780c213cc17086a10bd2007c0b7810300620a640b38280859f2e34003429980c213cc17086a10bd2040c018801f02de0a640b3871e8533007c0b7800f020600c41bb809505de12945d68855183e07ce28a800680c30b3c27e84f3003e05bc00786a9020600c418487eb1d2a0ddc35f8df30d82188c2888299190a25445398417167a15ac1af818903e601842fc430985fa0b3e27e800f020600c400f816f1b5a36dc18187eb05c20fac43382cf11010c0e00781030422322a10bc217012a37ec00f816f020600c4007815d1b5a219c440888f059f09941bb83b0842f007c0b7800f0d52040c01884e7102e2644415881f0db208444d787cb13d2110c4408af909a1058e0b1821683f30a9451c81f8806f07d419b833b0d220a946c783e7006d007e081801f001d0a8e2b582a285933a1c6d141c5853a29745ad80dc81570cc4058401f803e02ac0e28ddb11e1071627985bf14223b6c37740ab971e084405581c503ab313444641c589e63a2c17e8a110afa01da055cb8f0422007c0188007111222cc47787af11e602ac4388bb91cba0032055c8890f5e23cc477803119b602547918e84803f15bc00380310d560b2405581c5003e205c0b3888f124a376c006401f8592007c018856f0a7a0754645888b141614b20eac2c9015607143d789050ade39720e2c56f09e63b6c0ea81c481570b242b784f30cba02ac76d81c58a7a322c534835e8157180c018865d003e0b242b786950156142c29e8a1f191639742e040ab8ade2e3c0b3865d000e1aac34a83870f3e376c2e0401f859215bc00380310d5601dc0558a4f003d02ae27987af102e1b6450581c507ca02aa00fc4f3018a1f3c04a8cdb0286012c00f8309073614f464587631d32092426b42c9971e00c416786d91b4a2e3c16442cf971e13cc4f4888104220b2614e893d116d09a60b788a6846b00c448a42318bfa17e424586d082470b9c5e740fb82fa2f2403a82b1023613aa07ac56b189103be18d828d01e9033e234846481870d544f88cb3019d02ee2af831c811f0a34104405d8ac606cc5498f6d181e188406080df1a0e344a01cc6d5007214bc323894c80731b545188038805b18946d78230800f023c4438545000e2304472875f113a017447680fb053a32dc49f839f11a2188c32488e3081e29b401685a0811f030c47080bb11ce023c52788ea8187030c471854500ba23b405d88e7000e23044758673113a0a5c07d8cb7127e234431188e5081e16842ae880b033e3a4a061c0bb11ce23ac339889d052e28a205dc54500ba192c476408f811e238447580bb0eaa239a05dc0071182151402e88ed01f6015465b893f059e23443118d46811f015452d8eae80bb1ae4652808f0b2a03bc45880c30176099400388c100ba238479c81230d9e3412091cbd70d82277c1da812303960734392873115b1023e06188e30c4a1af435f80c311c6189405d808f000e23045b980ef11620dec1bc865d037e17b402e88e10f5a2b5450f8495092e0c9430083ed0eae26142078dfd0a9e1a24345825707f21634515809d16aa05c442b82b5058a221a05dc0c300ba2384077886f0176221c33682f90b86238c4f38d0506ce0d7a118c62513ae103c4c285a10ab21b12102c1cb17ca0f3a061c0ef1162239c02e88e1018621bc3388887139623aa061c0ef116223ac0158007118202ec443829500ba03bc45887ad0d6a02241a083590592215c02180c302a2017c3ac876717de2a0a061c467097902ee07788b109a623aa02ec20511d61a9451288eb11c6001c46080ef1162017444e86a5053a1ad421880c3188615444c18e0d1c261a943d6835b06ae14040a88165110e0dec60d87150e7e0b241da885704d2010c05d420580ba14fa0a0c265160605f421b87d280bb001c46080ef11621eb43af88870f12050402e834711d501761bb86ad13be2fb43ae83b30762048c1b182310396141439b87250e76051c11a805d01e22bec5ea820519a215da02ec23100ba0fd413486630cc2324c235840708b108d64ef82650ea60f220a0c0ef11621d7c44382950f120ddc0038345076605040a2885709ea0bec075803b1499001e1818007046a239447088e311ce03bc45880fb11d6180c2188e3f11da11bc339889d127e188c6cb8a1f187604740aa86c486bb24dc61d4235860608d41af861b11c908d61af840109e203bc458808f11d2070443782f1046a0d742c886910ac2157c2bf8dab017e2d8a1aec4f101de22c40b88193110e2dbc47580b3138108d62008ee311c907062ed8234800f001c47085d308021db2003c8eb0eaa1ad407788eb0eaa0c0c471855111ca10bc45887ad06820d1c1ad835906ae227444386b10c021834078805f0eb607042bc83f7000e002438283d683830a74164885701f623ac07780c30aa21d5425184f111621eb40b88c5310de012c1ae844f174219bc20288ed0b3e08ec5fe81c1098e0dec7a3435d87f620ec374430386060d743e188e486bb0c0c47585c709e2128c22380ef1162239431b856306ba18040ec435d97f2))) (q (q (ReplayFast.packedGroup 6 0x744e543678d561d02121c2950485000e00184e081531a1c05441378d5604da1aec30107890d6600e8edc868b1aac27d41e589f2079219fc2e70c0d034606080d0867700746b742d58baa1eaa169c2d305a90ce617a899686670bec2fa43318d563d4204bc6d7012d0c7e01483f2863b009c2664313893e35b2187c391134d0c26186876a860f173c21943058aca344a0acc02702b10c0e14e86d08433086479d42fd8b863c6a177c5630f0504fe182813e859f38f413442bb9b6208d215cccd501290a6666981d085030ff45174255956a22040d782e118b20952129c88104a60a7412ac89714960922129cab511020bb442988b7049622bc0d782e119d636c414082d6821f22041768853156a0b8408782531159043e02484ff0296043a129c2e1156a2204176885304aa36c409f88af0366094c63a828186e20b3a129cab51102094c45b426f8c860932129c2e105da214c09f842f0366094c44b829d152e31f467089751a7626ac5c984231296380212ac1b318b2225c129ca4b1179043e0d98049021d04fe06b813e848f32d42ee824683c724b445b410f821e173c67081e31d363c8209fc1b319c20b7434880c1084a344c09f84da814f103c5c080a70c5e18c434b41e38366043c2f181e318322982125c0d715de25fc24f81af1a42091c12582530d2203041f385fe849b17240d982cb158a27fc1f4869101a10926449819505ce22f2123c0d7060a0b6a05fc55f0ac20372007c00f017d088e007884a8437003c6f34215801e3572108c00f1a5d08060078d7483f3003c5c341f1801e0c7a0ebc00f0dc107460078878837b003c3e041b5801e22ea0cdc00f12190656007891282db003c465416b801e236a0b4c00f1121058e0078860828b003c2f6413d801e23fa09ac00f11e9049600785ee821b003c2f340f7801e17aa054c5070a1a04940544055882201546fe408580f6100c25a40819152356c47b4055847618d201ec29d01ee0eba00dc019073e0a7401e808100aa0b7c0da82490376006c19f403d853a0e7c042803d0219021600c839f053a0b7c04281b303563a3404986570037006c2b64085853a0e7c16f869302da06f42d68c9f127d00661cf829d00aa0b7c00c816b126209240428a290379021602a829d073e0b7c00c816b1262092410d8201042a02140b18941033e06cc5e686570b261adc00986230922123c26d84010329021614e839f05be04f45e687ab0abe166c0098645127e120c33d4019853a0e7c02a82df003205a412483331d1900660498019044e187a00cc055028a006414e839f05be16a40dd86b680330154049829d073e05145e6833f05be195c00c81bd010a094409a414581260a741cf833f00aa0b6416f819f028a3b9c0d982f9167e195c1b786b70026188c248848f09b607040cacd4311f50516049829d073e0cfc02a82df032a051432b8c6d026b04d46564145853a0e7c02a82d9134a156c0a2858c832b0e7c14e8083010a00640de86530ab63b3449f414585721b9209ec1bd0c7e3c142de893f091a2a2465e4055873e0a74267829d073e0154086824d033504d629b893e821b3d6c7464055873e0a7401ec03d1a72006201ec1f106bd006600c833e803b3abc3418007194a015435382110c46365c32483a312020a7449c80070d4e329402a82111b2e19241d1813d11ee00f414e89010d0a031c09a80df0672237400e8a2b07fa233200ec0070d4e329402a82111b2e0e8c0a2813d11ee24ac2c880070d4e329402a82111b2e0e8c0a2813d11ee24ac01e8a27003a088c0ca858b03a6375a01ec0070d4e3294108864900aa365c1d18145027a23dc4958651021a375401e82a505be0b640de81d703a2163201ec055194a08446cb83a3021a375401e410d80aa0a9465282111b2e04d40868ca50422193c02a80070d4e365c1d18145027a23dc4958b2507c633342c841458ad615a408681f8827b091c1378281000e1a9c65282110c92240402a8d97074609540078ca5000e1a9c1a082110c92240448986390fce365c08e864f0c461f143578ca30d0a1a0c09e80d301be390c43188dd1876067c1dd8969117a39cc0e580730e221ccc1d98d31034e051427581548503001c3538ca50422192448080550c460b847198c5884df001c3538ca50422192448080551b2e0e8c19c813504ab188c1ae4247853a015210bc29d073e1a0435b421180aa32940cdc93f0a6e29520b7cc9f14f1059e179886482c307ec1cd825482631b4c32041038ef6091c3238012812b003c483406180ee0a7403080b1021a004c1cd82d905be348c0dd82490da202545ef84d4812b003c009826f16220c7a030c29d02da332c16f4035868200d2007cb8f001d00c618382ba803f1a44213400f80c21ebc030800f102e084400f816f11022fe400f816f020600c40078061102e084444083770db2179440f8eb109e61a7c170800d042e0584003406189e6018474580610262066c27981031312278418980951e2904c600f816f020600c4279806102ce0c4c4c481311d29059e03081670337066c18141679e1e01861408061020600c400f816f02630ddc16740618532007c0b7800f02ce01844138885026238c410b888c85330a640b342819172001c0b384f3020600c414088af09e6003c14c8881042216fc2ad88471e7d0a6627982951422) (ReplayFast.packedGroup 6 0x7455b449b803a388a02fc05f01e21d9c0fe849b07e2102421c449d803a2ff45ac822d08061402116c01d04590f6e00e8b4916b2383428a8a8101e2140428381fd07b613221fbc4a909560fda201c01d15010fde02f80f10eb607f41fb8402892f00746218bfd16b21a3c5a48c2b051a0c6c28084c50e1212b40be82eb00c5125610b82890036227a248c92d11f5036636f827f05fe0f340ef8665035e03646a8448b8f660cd2243c217012624b41d0442d801a10b445b44838dbe09fc17f83cd04dd120613f85c9137511d641b83ca879b05341c983cc88df208c2ef446d9eda0e12235c0a30de2315a22cc7851145114e6dc888c889f130c02b44499bf20a62024c3170091111e11c86f2888b137433a402993aa1d2c34740278a52327c1df8cf6804b00a4012802717861e62103c2890686081c4f644438aca27da219c2e105ce2ad467080d304dd02fe03b80bf09a907e60da82e503f210ca21fc86904962142211c2e704962ad21fec3fd0846193424f442387fa25944f143fd8ac6107c5a8849f08e90ed61da8c3d0765097612e8c0506aa043e087842285c70b8c0be8b4903522efa0adcc2b00ad05560e580fb0d8a05541fe815a87f712e41fd443785161b12219c1d10496058a214c4eb1765108e281866a87db0fb42118504884f23bc25d8b3103660492211cbed1e8110560d98b30801f3154620800e8817235c51b88c6811f0a2c04743df88a60f7a1b9c37315a5101e0d98c66880705dc2bc43fd86aa13aa1fdcb4901dd0ea61ed850685cf01141798d8881ff03fc429411182222e3435589e711a90b6e173804481ff215442880ff10c90b3629588cf11be102c2898a7c822324445c688d881631a1c346850c80c30a5426f8a5d133a367c06e841b00c202c408884d4858729744ce82c283bb0a540c281dc848b0a545308ce1166e173c166406d835601b20eec1ab188e0b6c0ee813b048a0ea21fccf611e850fce0958c2887d706e403643278d1a0c9c28443c187823a0a0efc1dd03be178402643e98d2215ac2b486f487cf183c0bf857680cb1dbc03242818c5a1b6a024c14f09fe01220c3c92d012901260248a8d152a061c6d5841905010f5e304813283830a9c175829880cb0f9c1eb89050382245c0038d2b00ca00740e088dd1d8e24020e0c01d06be295c0e043e78bb610042f989190d220e9c657861e87af085c484801b0743292c451406589be1cac0c685db00ca157c6d584d50a2200746d1872b031a176c032855f1b5600741d089a110350e8630081c106bd0e166e68e5705b10dd636386c30c8a0efa128c0130c862d42027c04f085202ec25a8193188105ce034866909ba135455080c502e609445b5435983661882128c5bd180d078636f827f0b0d030636f85cb0baa09fc3f9804d0cb609440f0400f8182003c4b5413985d2058a088c13902210bbe0b482e103f209340e840df85de037c6aa85251cb1037e1778d5501be34b41ac40df9aaa365c06f89a086b32d7418942ef925a0bba00fc5670aca0a5417d8e0119c2007a177c00d12110b5e177816e850734ac441424f8a4a079c4a283a10025085e10b8889111a24b44478387112501a612787bb00d1093e34d835f0c3a17c210bc88d049e21fc1cf829d042e365c52e859a849f224c1278255937a2202129c4c3109d093e4c7888c846724b444641e5854e0bb41678a4b10c5007e2ad801e819b171c14a81e505b60b5c166855b0aca2f840668b3c83cb159c0dc8f56821f199c233866a819b0be42228ca706bd028e62b824f054101164408ab505da214c0518ab5021e22041768853008a12dc06688ad03c71784094c04909fe128c0f28282819b22041768853008a07e408788b5156a033432e81e3117e04a4342868917fa08ec102822d8a3e2c64523412993a628ac5fa8129045a1a0c10286311c421682116c59f04761b1400284ac819b10144bf837509de22ba022c88105da214c08788b504a622b40228405081e25fc457404591020bb44298ab5008a028e457824b116d01161708881156a07e4176810f116a094c4568045045622e445b83e513a628ac28881291cb200b445f40459172214c1f188af116e0f944e98a2b045a004c0228963116101160948853019a1bdc022843f014626142d086830ab2067c3628d1f04721afc45f422d818e04a423680cd0dee011421f843d07de028c4c28a030b421a0c2ac88b3033e1b1416e822d0472199c35f8601117e193c62c8796814704a428886230c4a18a432f88bf070a12b449f80a306b10336063870d03960334314823b051a028c2d08683033e08cc11c82dd065e1afc44b839f117d094e44082ed10a62ad408782e104aa094c1eb88af07c7127c57743d789fe01240a5801307ce0f9420083e307ae22fa1f1cc9f1cda0f8a1f3c4b7093a1124227848f082a2a942ed83e307cb129c00343e3916a22cc2a883d7117e24fc1f1889687af22d44598a051171095644082ed10a613fc1708ab50092052c087840507ae1124517849d0026095413643d7880222cc1f783d711710f8e3b48abc87af043c45a8bb30c060922136ce95117d099e133826c85830be416040518d4e0142121c2f70485000e145800281531a3405443c58ad220ea1aec38906b90b4e6938632859b0b3416943af803a249a1d2c01d0d690e1e00e8a4e86df)) (q (ReplayFast.packedGroup 6 0x5ec0b7409391e200960498387004901ae2e7806b07460b5a012c0930006045c4848949117a101c0128031028310143248563042e001c46e8b930bfe29f40f4851114f20dc47888125803a0a244ca40258c92009208bc65d042e21ec6c989091292158c32488bd01022efc0cf8c670b6a049420c841d054a3b0c75b816e8127007408b8003042e292c0a08925012624144a488b8812724b404988a282831804006892d0ac619243c988a4822f000c098890e80130d2c38d40038012000c47c8387122d045600e8c32810f007445e88a91b2a081a001c003000d00962b185a28007007400481d90a56000c5258a8117ce030c01280870f62227c078878503fe22ca043c01d004a06fc0048003018607645f38a81149614ac493860312661acc023813306821cf413386670c460a0408e851b0d820dc40438897116e22bc3fb81e7060607ec189408788b2017403ac785113500960018009070e0074004865d004a049400180c303b22f9c54088f10ac6021c03a88d2810f007425385150e8e021a061c01d0c121ac203ac1e709ba01d2001c01d0012009429581d911ee23340018909022a22f419f8f39066207340fb8719022e173446e85630f8a06cc09f80c510c61fec2dd80c3080a324c0994117894e14543cf84c10c46101420a41159212000c068805d11b903ee24f84d081a32e3459c8371018e0d62001c01d004a233447b80090cba14ac0ec8595024a057443d8d931212034414f88bd01c60cfc79c833102822efc0e686050e62000c0d440d18ac60eac02388dd0b9a079c03ac3290ac603143fd8954808f00742538515171a0fcc10f4025801213c401285cf008e0e1c06880fb0ac601d46ac88b30f6200240ec88d3003a14545408be70d66275c1eb813681f70e1c47840d18012011c1c3802511e2158c1834047804a173c27889090ac6011c46e807583ce107c19440478f3e188c2d14025801219740ec815d004a0e1c438801d113e2f9c540852b085e23c435885630f62180430480f102661d9424c8acb039604743fd8792804b0074004852b085e07642ca87c511ee21ec6c980251e72099419881cd039e072c0fb86f90e62011c62d829b01f61a341714025803a23dc00481d910f624246c9865d02ba03447708b03173a1a2434585550aa601d408d835f04060d84012874508c21c745f440d1803a1f142178605002a1a2c346800b0af20f541fe87d10a0d020604088bc810f007461589d91d3d00260038009069a021c00481d901a2045426988b8822b1f0c21640d1810e0764525800901a20e4a089c01d094e14543cf89d918561d1c3ba4087801212ac487400983b20024043811281733564359405980b205e412f8adb056e0edc14681470e2602e2089c01d0d6223da058c36f1165021e47b800d0ac623cc31b8a4b013e227a004c01d03b2002448b86b1122e21f40be8087089622fa043c01d122e21f44858563122218dc30085f708a22fac5ac87c91502059439f817d075628fc0438023119d021e00e8beb16b22a040c5872302a2292c0be8c250086023c0018075072e2fa2004c0090116021a050c6df1c2a127a045c01d0d61021e00481d9121e21ec6c98ee10af6153c344868b121215542a980750c6e2e740458087117a020404fcec906bd021e43d83ab010e0092045c01d08c20fd428388cd0a2a256c46e40878692376c4544025803a046c3e2816501e21ce43a481fd06c2027c0af832f0d7e08dc0f5400983b2022c0438595004a134c00e860f0c1a2a040a8875902ca1cfc399800910d5021e04581d90f8a243c43d8d93117a020419080b1010e0282058c01d00b611a4231857917861a242aa855317d21434390809f0411021e45e887b0c02080c5ea8087033a24241b8819f0546158c31b8b31176a0842050c01d06621f1408a83551026288c15885790142044c08b868d051602c41d9850907aa0de428c8588822b1f1423240b7803a183c540860d02ca1cfc0a887590e660022045c01d075618040ec8595004a02dc540800d0c1e1834525816502a21ccc39f87590012045443b400982fa08bc13581c7035200240018555155e022a08ac6370ac61e4c43440b7804a364c43d890f0c0216541378023119a00ec05b8465041a08f45578322816f007405b82b7056a045408c868d0a120ce428a8322816f02cc05b886309ea0f72011c6df0b8e128c011835e84df007436f887b0c0211a42338463121215e431b86890996141c466803b0a2a2c2c19141d99112224c1c381d883ff3ce419881ca83b3223c0ec87c31119076600e88930d62224c0ff8601001a001c00e8881111e22542ca833103b2220c11e888509ba079c0628013045605ec1e4837710fd076631b85630946171c0ec41ff911e07fc068c0d104dd07fe44a801d112607fc358425184ee004a0ffc88f0dbe219c44985950c0200342b186370996220c01d81ff047a001a0ffc883110a13740f389f5018a09444278013080a010c0ff8d98847b00742538b8d0f3e30ac5fa823d0ee9132e25185c70ced131e00e8794897b250c48444bb8dae165c4844071803a01c44e6810e896f00743bf4481803a3d521c9c785114909be17f826e81a30bfc068426f890201340d9826f072631d2255c7c312110346183856501a107e60fc809487c71b7c0a78a4507c512a600e868e894b) (ReplayFast.packedGroup 6 0x220444b80b7150222dc4578501023a146c3328e8702c20c4a02cc03d0016000c481800302f6222a01ec007007a225404480590012002c3e48551149622ac05488650142237c26e848b0f66233c506806307ce017a031c86501b2018a02fc01d0aa219740a880fb16921a3c146808f00be0fc420483de81f71a3407d40a1803a154413f86df037e129c5a4896909861c2417f840f079a233c3328a6a807b022402c80090016000c4f78007003a154408c8bfd04fe1b7c09180a1150202dc280811d1836146c33286c106e2049c08d803d0f66050e37181fb199225f201ec4dd1e8a1b7c42880ed05fe00f4059880707c212d208dc27f0dbe226c0b0821c81430074091855117fa122c441887f185e02a4442884f0f6602840a18500823300743078efd0d65028600e84dd0d6a0d0408d8119014203b406384d4828709fc36f811d0cca05843714123803a2dfc077c01d1c3e15445fe8e0d0a020a1423f4089800e002c001890311160164004801d14962284054885b15022d643da865d0916231411e88d509ba1ecc07780890c1a15c40788c5b077103be52588a10f6a28340a8801d01521ed4077868f01f70e5c0bb8a4281df1ed40478c2501b305c406c40a98dbe02a2067c4dd053a0c3c07d40a99992172a02cc01d0b4e002a01ec4dd09a2127c2a08d368017007400189010aa2245c44987c5001206fc24d8bfd1212002c45e803d121e1b344f38a010d7a04ac21b8154807b22f444987c50cba00f402c88dd000e007445e855117fa126c44987c50662073403983970e721a3c043828d0e1210340a188cc80b300742a88bfd09362904011403d8aa21f1414581770efa048c15889570af2046c0674023803a154407787088017007448089171212002c26e8023121e1b342a58a048047122c4668007003a1974480855117fa126c01e89570af2309430084690046047428d805902f21b040ed81d306fe122445440238f8a06dc0e68771011e008a01ec01d0cba24042a887c502e205dc02c81b1039a00f4391839700b60fd43478e3b0152118c2ba4059803a09fc36f851b0d82092c17f80d906e23bda01ec01d02fe05dc48085510f8a06dc0e68771072e184c3478707011d002e00e89010aa2245c24d87c511ba002c48786cd140a279c35e812b07f5002e005800680473314309400b91ba14543cf84a70c4629ac6ce4009804601640048003007a002c08bc36f117d002e481887d02fa276c4888a3b0c02292c45589ef0dbe001c00588df09ba00bc07b80c502f1002e00e817d13b615443c68beb16b2129c540868f01e2002c3b989630c6900f600480230006016401e811709a63a0208bc00300120164011803d00d610c443b81171e2a001c00e843110ee15445e48601149638bc5ac89ef150212dc08e851b0592066418981ef06bd045e00e817d1c1a2d644f783c3038501ae1c388fc807b00740018b5913de01ac0bd8117007a21ac2018357098e12da01ec01d09ba383424d865d16b2292c0be8a3b1302112c30083ef112e100c25b8133023a1cf4332826b01ea071c189819f073600f425a4117803a15445fe81170351070e2a8849d07ee125a0d4c4d310d5045e0be844b022e22ba0bdc4d3116901ae00e89ef00d615445fe817b0cca1e9c07b819d8f6605e20bdc01d16b20474540850082f31b7c33286770cf21284128406b875619744f7806a822f001c05bc01d0aa2129c347828d07b501ae43980b70115008e02c80090006322c3cc88951caa222c4338e0d0fae310c0118117110a01ac4408007028f00741a2802b01e1050e26e829d018a050c332801303f6297422e8ebe822f007444a8bfd1886219c3eb8799022e2204520802b0a01045e00e8bfd000e2e341b886df07560fe4129805681d3113c5c64023803a002444a80031caa222c5fe8c4310ce1f5c3cc8c8b00b20c84011806b110236b4263858480d71374062866500061b7c3d380f70f6609d2011c3210012000c44588951caa322c4428dc710ce01ac4c083ef00461482049cc2f000d008e278809300962e84202802280d700745fe8c430fae19740ba806b1106103c4dc822d03860f3a035c01d188638343cc83e50d1e024c4278c1d00d614042b9835114f5024e36f8e0907f214441b88b9880d70074346829118560c6c0db81f714fe1d8422b825680b30024001888d001a11ba017c35f0c3209f400b88370f8e199200bc4a31bd1005670483f906be3db430c827d1bbd002e2a889851bfa002a004c01d000624042a889171b2621ec44987c51dc2260424d8bfd121200244878c690d9a280c4f38a010d7a0f4c09584bf02aa015a004c01d120221ec6c9898108d215445fe849b1126197400488bd002a0cc40034015836e1dc4309835304be30fc017805901d2073a004c89310f624046c9898108d2197400488a907de18043e283ab002a01ac26e8c17018a199407a8313002e1e1a035c01d0d1a24042a88bfd10f626043e288dd00d637c446684c909ed01ae46e87c5085e002c1e9802394fe001a004c7c500122bfc232402189e2171c251802306be089c110867f0c8605340104025894e234a001c02511ee000c10b80931292356408b801d11ee25246ac86490ac624b410b859514961acc44f8c7300d6093c5c98426822f0074459892d11e623dc4388a4b113e1acc698860106e2)))) (q (q (ReplayFast.packedGroup 6 0xd7c0c780c081071b7c0674079809e01e40a686df1ec21f1a03cc04f0dbe07f426e8cc906be1eec13e808300f214e42a48d5102e6123c55040838dbe053c6738de10796004c24f83bc809f0874110804f010e0474003808301961f144498901117a3654144817b13da049419d837d0ef2055c08485888197020c02782551496020e0438007044e089411b404f8442021c003804f111607f40348883185e0894442404f810e001c0fe804f00d2292c48088cd185e23742e680c4809f22a436f808303fa01a411b852709ba0d7c1d287bb04fa0d047a98993009e1362043c21d000e07f411380cb122e224c48088a906fa1de40af88bd010e0cc4375415f9202233461788dd0dbe22a426e835f0f76093c2ea803b10f6057c0588b9913ea188c28884af1542128402740cb844e001c0fe856f0cba06b43cc8895111621fc441808b137a0e943008881069e0d4444680cb0dbe19942348467185e1fcc442886706be2c2c257884f0a6a2bba0d6cdc70dbe07f41af83a50f7609f41a083a10cca20dc6a881ad0795086e2e9821b1215093e10d8908849722544458883185e221211ec90111ba30bc46642379142226c6178898845f23746ca8b8c844f01a40fe422589ba0312110c74f122d087e36f85d504fe0f3410d421d84d2065452581688437185c0bc4211853a083608f8094840f313448541ff8aba0b520fec009030e008e004802303df065410d83a4819f0e240a783011d8100a606783890052108471540238012008c04a416d871224ba011c009004608d40b681ef032a04d40cd860314f60d041c4829d1c1e0cda0f7c009032a04d40b48235004605b40cd8da904d105b6004816d000e165432e811302d505b6004813502d204f40f7816d147607420b6c00902d604f400385150f6605b20f7c009026a04f40b58601000e07bc1c481f18dbe0d7c13e836508e905b6004816b094e0cd44e9816c83df129c2a881691c7609a202eca4b04d1008e0048095001208d401182151bb60174100402383de00240b481f104d2008c2b18637013d008e01181f19c0606520f7c00902d204d40ca8603033607bc2b186371496027c13441ef801205a409a81950c06066c5258023804609a20f5c51b173100a614e8b3f061e395a00ec01d005107a600e832683b700741d441d3803a0ab2085c01d0215073e00e85a6838f007414741c3803a099a0dbc01d17f906a600e8c2a834f007479b4199803a2b3a0c5c01d148105fe00e8d7682fb0074797417b803a27520bbc01d0e8d058600e8c8080570074015415b803a368a0acc01d1abd055600e8be882a700742834143803a2dea098c01d13b1048600e89cc823700741b140fb803a2f9a07ac01d13ad036600e8b3281a7007423940b9803a279a058c01d0d7d02a600e850c807b007428740398c1e116a004c01d000600243d888f7111223bc01c88f317ce001c0618a8102a2062c0998729015222cc6ac89250dfe00f446984a71bfa023c34782b100520564659826502421bea01ec00911ee222401e8a4b196e227a054c03d001223dc4448a4b113e02864c7801a807b00244448003007223bc47988f9007a234c035cf23000d00f600e88ef11e623e454e89e711ee1af4095851117ce137400380c3150214ac74f82390cb2168201cc01d001223dc01e892d001a02e4004803d125a000c4118495007200740038acf11a500f600488f7111202c400e800911ee222452580070072234c25388f90a2a000c47786bd0c5e18c45c6801d11a60eac0ad4039801223c400488f700062224525889f00471ecc26e80c50cca03d4011402f8dbe050a011c6df005e1ecc26e80c5062605e40b080f68017305c4324009803a000c0048007042e002c01c803d13de008c540838701522d6445c8051124a1ccc306815100d6028465b88d880d705f42254023803a000c0048217001600e401e89ef0aa2001c487806b0046149426e89a109a210144848a0304763cc43138371027632dc72c8d6911520cec0a982251579008e00e81bf117a243c19f89ef0aa2001c46e84a7157a1a3c4848b4911520a1c1cf8081193e1adc53b8d970e161674777811d082609740114081873e358c5fd406b921e22f42a8821710f6364c7708081177e35540cf8597073e0a7462c82df03e2034c6cb85370d9500f601c8009042e1b5c01e806b0a4a3a94054ca4b070e2292035c03d00121b5c01c8003042e002c003838711b2129c2cb801d0aa235542bb82170d1e0aa46af403d8012000c10b800b042e1b5c01e8007094a129c25e88dc807b0a244548597003500e60018009042e002c49686d3007200f400680a90e0601aa05bc3bf09420b4a054c92d042e001c00e855112ae1bf400e8f4c80d736b402fc01d0d6500e60048003042e00f401c801d125a00340058551000e255c37e801d125a00347a6403d82620022005c01d1202124447e8927116a1b5c2cb88fa8013000c00481bf001600f464589ef00d60e1c48880891d0201ac02cc007003a15445fe8a4b1c5e2d644f780b7150238d425b811d0a360b2423e8312807b002c0048003007a01644f7805f022e2252050c01d0aa2129c5a4868f011e10444dc823b034d017e02f80068113007424d8e0d0aa204640318c1b06f600ac36e83b480c7007401584b680bf00742a88bfd0936383408c8123028e) (q (ReplayFast.packedGroup 6 0xdb200ec00b000a222c0e082ed10b616ac46a802f07560074190800701ea011a00ec00b00b2222a005c00b042e0054645888d189a002c00e887e805b08b41be802c803b002c0178217112a1e64073400b805e00140e082ed000e0074037800b0142219446f84a7008a23e419588cf1456031c59f400b8212002a037c005003a001c0e0802f005201bc14e8f23023e235a037c02f000a0704003801d0052189400a879f1d09007600e8a4b1156263c451401d800e001417682eb003a01bc04740e3865a070c335408f8382292c0f2832b046d01be525843f1145007635c8015003901162a8860303a500765258dce800b038c002801c807b182c333820b00bd00764468019989a0022002c0e30012001400e80191205007600e8103000a235428a8197000a00bc081801d01c60c84315862d0d72235425383ab002a04440d48056803b238c002c10301c600bc00383ab001215bc19080710806030c07d829d0712006446f87c9026603c40a8874d0e1e2714002887d003a37f45b9820903da00f41c180450a2607dc12d81a3047d01163e48a3712c607dc12d810e807b129c0378517020a115401e401d8c46378c2ae8e0f0f6d001620180fb0186002400c87c902ca1cbc0a88133094e15bc0df81151bfa023c00e80050302011415a8865013a0cac51588ce822b005418c8517146e019446740718806030c07d862501723c8c295819702561ea409980f102ca05443a681f70e3a271439781a5047201c41cb859d03021a2c2ab82b508aa0552084c38f168d040e07180090a76038c60b800900320c842b7802f075603ec01480070806030c103862501721de40cb851b00ae069411c859d0d16155c4bb80f10e2e01c4022884c81c7038c0178217112a1e64079c87f01cf0e6400340e380b2038c01783ab01ce292c07d87a5113622ac07a86250172065c28f8057024208e42d0840f0806043a071c02f01c6292c07d87a5114221a40038403018604cc3a683ab01e601c631280b9032e146c1c08115034601c45a184350b41038e01780590186292c20180e301e722ac073c98f0741038e3d280fb02661cf452581bf001215bc1d586250172070c1d0819706e219ac21f8e2b064a0f440d2804480b3292c450402f802a223c02c81c10012171401740d9829e024e664835c80b3005444788fd01b20bb442f80590656232452588a50032305c049891080b3005444788fd11e624144c780591221036600a888f1496229400480d9122200664c7801881b30054071885f111e292c47e83ab01ce236406c800701d218c43cf40e7802a223c52580291149038e00a888f149622940a7831701c6244436b838f1d81038e00a888f1496002447e80651192229460b809381262362043c51f06fe2e62022c16502a21cbc022404f989a006a022c18118b60822017ca4b114900560278015010e00bc0278087002a0b8416d804508662ad410b829d049a0aec712887e810f005402784830532021c053cdf9027205a2043c04f002a120c36f82e1029e291401084f50076052c321801306be128413e84af1cee339a017c2ef0c6e025200ac04f002a24b4119802f05b60252017c5b7002b00bc0b4804f002a058c17281b505d2074402782e10dbe09fc0b48195149604241344015805e07bc02782e1002a040c043803b0dbe053c52284f50296004c25084850f7637a2043c069002b040c017804f05c213d400a803b01ee02540a5819c802b005404a402f809e0b84043844905ce045c027808705ce1124079802f110a213c44a88931116222472a8c431c3207cc027865d111a122c441840f045a039c5234087805e225407988851116013c32e80e3023a011455a82f1024a021c441840f045a029c28e81a704090496027811d008a0bc455a80e3005e225444980f3110a222c32e888903c6220c207822d014e14746218204823b03cc0178885112a07cc017888b01c622540798885014e220c44680158dbe0052017c04f05da070416d810310b6013c0e082db02060b840178117843e114a084c389062100be02782ed03820b6c08188590aa20bb443182e10dbe070413f83cd03ca074c1c4885d0c02199401741038dbe09fc7a285cb029e3db425084f5090a39dc6a840a7845a029a079c04f01e605a40fc804f05c20f8c0b4816305d207440ca804f05c20f8c0148a4b059d03ce02782e101e60f8c22481031116042410f888c821322544498799009e0b841f18449000e222401482cf01df03bc1a88dca8207013c07982e107c6112401481e481e7108c78140c1882e106c7b68e2a809f013c4968909090e013a03cc2250205013e0fe804f0ab60b542de855b128e1a4c0798ae4809f001c03c804f044e0424060824a821308f448b40c18182045a067c11311a903061b7809f916a22bc61788ac810f174c094404f844a013c04381fd013e2232043c079009e07f4043809f1211021e04f836f116d020e29a853704e101e6027800703fa197436f80c1120601e446f8083023a078443e8069119e103c4b180cb019e2192041c8df094e240c10d88cf12c6274c28b890311be233c207865d0106021c432887d019712c402181a316f21682060c04f000e089c03c80cb03fa03041c6861703e1032e003822700f2013c0fe809f018323ec46b85150815027e2ae8665013d021e0ff8cc90f76) (ReplayFast.packedGroup 6 0x228c00bc7b30cca05e400b80f6801f003c4808917000623dc2a881b711520df400e81bf18a60d0400a88bd1b2a0dac26380b90762080c34c401d815e000a009c7a1116a048c459400f801e001c00a89ef002600664de88be802b11ec0014013937a000c009812308f622ca009c00308f622d2007c003037e38bc450879d1156227c32e808908f6225a004c003052a2d7452e807b1ad500161538003802a000c002819502d206d40cd801d001e00160048005042e076400c88670026002410b8895002a223c0018881112617646de8dad0d7634c200cc009042e00140ec80030012085c44a80051dfe188c3738dbc80130064484801900060b6c00480051a5600a40118917117a156c324814116a22cc42d9816f05a21692014c005004600c448b40238bae000c45e8005002a22a46b8869d0eb900661b7800305b6292c44b800900271b9c002c005002600540cd8195000606d410b8019009e00761d7813480330014009819500ba085a009c0130006001410b82db0012001c00a804f003a0064480890f115223741a18289094e0acc48484a90aba24ac5cd810706e605c42c883ef080223346f88a2b087a258c04e80e5095900760028003042e0b6c004804f00260064454834305120acc05984dd096a0ffc7a489088033001410b836f0027000c002821705b6002445e8a4b009e225a002c005002a0854007c169032a292c1088268800b001400182bb112a245c4858a4b003222aa002c015000600141248901121e002405c85d71b29001600a80051916223c445888d0006220405c8377189a21fa002c36f002a000c007815d000a0b6c004856f116a22e40388006801f001400182db00120054032836f0006027c003400580060b6c004801503ae137406280050026003c04c801c800b1374062800305b6002400a81d700ca0264002801d982614441b78b1b032d003e001800f0319004e00a8aef0a22004c3668196802700540018197074a2c6c1ab8b2e800b00540018aef12fe1444246817f053a091a001c013062a000c009800502d2065401180a7003a0742011c0150006053c01180930401008e0018195002605a400ec78500b9004e0018013131e0252002c003012a263c00280230dce004e0018015042a0844002c21d0007000c18a80048007001400e8893122e000c17081c10026237406880068007001400a801d005235cc2eb80028053001400185c30ab600fc0d98046803b0014014801d112a01140e0401d80520074017803708920054447879901b203ca01bc005036600dc2ad85c3008f246c0e48ec51aca163c1af4037802a223c1c38888805f00a400e83ab038200bc00384a70262292c023402f800a292c03a402d86fe07aa014c015005a244444a801d11be00dc43280fb005221f43e4800500060eac69588cf0186001c1668403098604cc39381f70292096c4cd8aaf016a0aac18e83d9033100b601b8029000a000c00e801500ae1e644478885109e219c141802d008600bc23b83a4805f03d402180c3005e04cc0244057806e00a40028003003a34ac3738001002a05746db879110d2214444c80fb01ea010c01780c30092100c0994049850207dc2158121088d00be28f802e806f00a400e8007009200dc44a4049809200540148a4b01b222aa024c029000e007401bc301029e001400180151a5613d401d80fd018e024c00a8b390f2100a600e8015075600a401b8799111e2254442884f01ea001c5c685150732130c0bb8056806f001401b804594961e144554037800a000c00e800703660bf431080c714962ce403a4029800a000c00e80490b86156c00a81b31dfe0bf448d8c7515a20f843fd8532803b0054002801d05c2004c0e08449182e00a42dc887e8027001401f85ab036613740f380c51eda0e140098807188e1a4413984251972134465d85b10a860f1a016c60b04c2017c1078aae803b0014001801d005a1e6444a80070732075443f402f968218f2016c007000a000c014801d007e34ac26e81e7018a3db4009822b0376292c07d8403005e011400080370016146c0164037840e22aa016c0c3026613742ad83ab0016065c31e802d0c462d0405985b500860d7c25a858310d221d41b28036808b226462688c6805f2144626885c805b1c9c24081970c7a03b40938280805300fc2768780803b0014001803f0ab60054732891110ee305c1c4829d10be34ac26e81e71192031400981bb05be05f422284d116ae12d2005c52b01861602002c0051126002c43182ed003a175c004401d800a007400a84bb1ae5007601680a1000a0074014802d800a12ec00288930016218c1768015121e240445489fb037e00242b786cd122e065c1be802f11ba00b403288cc805f02c40958511037e0eac01788cd008a072c03987250e761ccc24080e31c0e2f8a022c7c501a611c423c8439065a11a4220402f89ca0304268400b801602840058015000a1b3448b8197182e014a005c015000a002c04b8d728017002c05080050b56007646e8917002a3c9c487400b800a002c25d891680170014454800b0b56237400a890f120206fc195802d1199002e00285ab11ba0c5c0a7800b139e09e41af400b920223dc2a8889305120054366891709523bbc25c8196800b0014170800b11160704176885b029e007448186d7072a273c050808d04f2))) (q (q (ReplayFast.packedGroup 6 0xc114835e802f000c0c28d3c801f000c007801d00320a5400b811f0571005e00e8021002e0582010c019003a003c45e82f310c5005e00b892d001e007415c80198006006400ec0350006005c00a800f003a0e5402c82e10dae263c1218041006e0f1a00ec031002f000c007801d002e1c0400ccbf319521a8a00bc003001e007400c82e1002e064472d82c71cde335c05d804d00f618541b540178006003c00e801905c20a5400b801f19fa27cc0218ac30ffe04ec023806d193601ec6c38ca9057d007e0318e9505e6391200ec0030cd2000c00a800f003a012c02b801705c2007c01083eb1ad601ec011802d009d008e00184f106be0da46a58419145a151c2a48cc08043079c02e401f80b23aac17a80da803b005400782e1003a00ec001814f186100760018cdf0065006607c8002802f003c00b82e1003a006401f8003052a172401381b319fa27cc5618c7102761d0c00f8c9c8033000c00b8295003a003c17080190e022b7c0518ac313ca035c4d980488033000c0138cfd13e6011c56187fe802f000c00e800f002e006401080350612013c3d98022809f01640208037009d006600182950b9206cc687827f00fa0abc165801919860eec221405d80060a54236405990f60bd4431401d80b2003c00e803f807e1c0200ec003052a0164007801d117a0bcc0758862803b000c0078059052a03ac031805d05c20074338800713de03fc179889701de22ca031c167117d017642d82f311690076001829501d61374062801d057a0dac13d81df035606bc1894059801e016402e886305ea005443d405980ba00540328017001e015c003865d006a018c02c80ce80cb003c00a805d00960b84001865509e20d7c1b48f631a9625747b6818909663c5c03d406390e20bd442c405d8612000a02cc23713de03ba02bc87d05ea2192023c00305f206cc4f9813f060a01340ee80dc801f003c023890880170cc4005400f80ae003c2ad802880af011c0e7404f80060bdc2e8895d02e202cc0018295118e21741d688748047000c31b80228093000c1508c570372248c05e8d82808f00b4007404380060be42e782451b0e32a4033402d95d6000a013c00303660be406640218dbe008200cc0670005003e013803f0086237400780191152218c25d88bd000e04b40038901121e258c253802d000624043e288f70aa2071c2548291008e21ec384831b06be0dcc1a08e1a808f000c48088f70aa20a543e28265008e131477789b90476031c18c819f03960b7c1b8839d17ae0c7c214404788220c6c0708ef8808b000c17c806d05820d7a021c027001e000c29284dd121239640628a9f062500fe0018bf31a7e1a8a018c003029e0c3436b83950486273a013c0190062010c01f808b074a24d43008341004d010e01f80310802000c1af8ee5126900fe00c8161006300d4007801900061b5c17b83950b2e090c1e3834102b1009e001855d052a39bc40581451e0d0066007892d1212003c013803f008600c4007892d003219740038045137a22da022c8a110a2226c44c8869007b103c4b1803c806301a401840438032003c36980b700f100fe00182c5006100f626180ca8063003c4968019001a3872013c003004e1b4c1ba40198b6e003e00c800f005b00bc4844019806200640168007007a1ed4450839911f900f60168007006200f44de879d114a02e4061826306f2051a01ec8970f420e6445c402d80620064018802d114226f445a402d805a00f44de88a2807b00b401888b6805b000c00786ed0c2e157432e800714a61de40168331034e26f400186170aba294c376865d046e21a444c82c510a2010c1e7840509ba03142688665093e020c1af402d8006001c0188779001e225c04f886b115a00b41be82c500e6214c39f804301962ddc202859909ba117c0cb40378682017a01ac669000500c60018669001d00be2ae8029944e000a009c6250079003e00780130052245c1178006805300a40098019803222aa014c0131afe004c01487b5114222d46da83470766017c015803902360ec2014c0130aa206dc621811913de003c0148123005e021c25b8351074900be457834706ee131c1f640298026154408c89ef001e226c44b818b00c5004e00988f71202154400788dd122e22a400384a70a2a2e340f484a88027003c0098007000623e447788d30a2a065c31188f1153a1ecc011c6df0caa37a2009c00f0046004c481800711aa1ed41cc81128027000c014890b0026244430189db006a017a009c00305ee1b7c32a87b31ec20f340094029804627bc09180068047003c71788a1113622ac2a88c431c32000c1d5830910a203a400340138cca19f2007c00f002623dc43d88a9000e13744808551122e1f1424d81b7005a07340118017117a2fb43ae85110c46242426884d50f6610142cf81a1072e12a414880e107a203742b58b1306bd008e48b89010d9a280c7308196802f000c26e80c5002e3db41c885231a9a35a200bc2590005004e0078013115623e41c389110032137406286df002e242a009c007001e008c01489bd002500a64f788a110d2227c44b8e0d18861f5c0a34023800e1374062800f13de008c1cc802911fa1b7c00b88fa8053000c4f7839909ba048c47986df0caa00a41b88f6d0856148c31188f107821532014c00304b223ca011ce2f0dbe) (ReplayFast.packedGroup 5 0x12c002887b1202243c00688bd1dde2b542028df1092613c4226403f8b2e0e7c29b8a7680470014484800511ee00640138901004600a665b800e804f2404487800f122e1b3405c8a01032e0dc40cf890900a600cc0e282de803300144848025000e0014496891711ee003c19089010aa2009c45e849b036e0cc40fb81b10e6e006443d807111ba129c28a8b3909520294026836702a605d42308b60804f009c01440259bb6003a002c1cf001e376c002400d802a00a2002c025001e006c0078025001a001402f83410482005e019807c800b003400e80450e0227bc00b8025000e037c002885910e223bc45988f311a6355c0a180c30986258c5cf8e9f02a206940d1872d007e04ba002c00d004a011406f801d0e0227bc00b800f000e1ae401983210c063bc430788fd11721544028877711b20e7c253896314ba12a402a805b000a026c02b8a7480b72dcc0ba8b1f0c69005e012892d002d00960e78007003a0094722800d008a1c0413689ef00e23c54261803d10fa23e44818ea1122209943eb8a1f01860c645cf8132807b130c253800f06422ce428a8a7f0262032409b81db02a61cdc22a805b02150096007804500e20034003865d003a1c04039805d13de00cc04583a50c02084c1a0835b007a13c41af81f504620c0c19e854f0ad215ac033863b020202b40b885fb096a11441f780a90af2009201ec01d007a01ec03a846908ce36ca03dc03d034e051c70988d3185e230a01ec01d10fa219446f803d119d01d619884b680e31374007801d00c300cc5ae806114ba01d2022c00d0053003c664816d189601b200fc38b03f601c2006c00d0115005e00d800e801b003400f860311de005c46980450047003c0198023005231641cf80810a9e067c50986b6808b180c477865d00d63a8200fc00d003e037c00e804480e72354089890280bb00740078321117e214c45988af116a1de424d80e8802f003400780330046005c03b81c50ad201ec16c80730155009e0078cc9004e01ec03b401f801a06fc00e800f003223f44798ea100ba007c3de808911710176019805c80330064007400388d6000a03fc61100050186030800280fb0b0c001407b87d2000a03cc0a3000501d6042800280e7267400140718d92000a002c00501a901be199800280db17440014069874e000a033c3c50005019610c800280c70a84001405d80fe000a02ccd7b0005015e5888002809f2c5c001404d800a0a4a024c9990005011e17b800280870a540014041857a000a01fc005030500ee15f800280670a5c00140318326000a013c30b0005008e17c800280430bec001401d8006003c58886a28033)) (q (ReplayFast.packedGroup 4 0xc00080350429001e00180010335000e001802d0019000e00081870002025401780010006001c004813d000205ac11a879f000204d411a81b5000a18bc318808b074a0d6c0008005001605ac01c818b03ed000e001800f09ba000403080948007003c0048065000213a4019802100f2035c031806f0006127c26c89ab0082024404a400f8012000411140098002025400a8008801b000404a400b800206f2002c1950003000400780190035000600780050bae0004002800b05c2001400e800f0e023bec027400b801e0b840198cc9007601a403b400180020014373800e80030004485801f001a000446b8d790f3e001a000c00d003e001400e8011000222fc3e4890310ca237c4888007094e258c26181430056030c21d80f1026605440e58319034a37f40878209019228aa000c005001a004400f801d0046000442d88d5007a001a000c01f001a00140088023003a069c000800700560094009800a804b007442f803d11b1008e45a88af00d622e2006c005001a242c00f8005001a056c28884dd000a02fc007401f800a003c3dd835f00620164259807e803300bc0024011801e0124007801f19920074036804707123444378801105b90036626800e800b00144848025000a242400288f70032009c0078029007e0064011810d003a) (ReplayFast.packedGroup 1 0x3401680010006010c1064003800a001c000813d026a180c2a880950aee05c40018269006e005a001c005000e00040018e4d0369000e0008095131e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h105 h106 h110 h112 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u112 (R u110 (R u106 Z2356 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2366 106) 110) 112)
  have u126 := (R u112 (R u110 (R u106 Z2367 106) 110) 112)
  have u78 := (R u112 (R u110 (R u106 Z2368 106) 110) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3971,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1053 u69 69),(R u106 Z1733 106),Z2753⟩,⟨⟨(R u71 Z311 71),Z4050,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R u71 Z1991 71),Z2911⟩,⟨⟨Z580,(R Z4156 u126 126),Z580,Z580⟩,(R u91 Z1407 91),(R u112 Z2268 112),Z3376⟩,⟨Z868,(R Z1555 u27 27),Z2571,Z3895⟩⟩,⟨⟨⟨Z35,Z3989,Z35,Z35⟩,(R u70 Z1099 70),Z1783,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u1 Z376 1),Z4084,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 (R u91 Z1258 91) 121),(R u112 Z2045 112),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u7 Z694 7),Z1428,(R Z2404 u48 48),Z3445⟩,⟨Z902,Z1575,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2838⟩,⟨⟨(R u106 Z457 106),(R Z4104 u109 109),(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1319 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z739,Z1481,(R u112 Z2470 112),Z3553⟩,⟨Z952,Z1621,Z2676,Z3933⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4029,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1176,(R u6 Z1912 6),Z2863⟩,⟨⟨Z522,(R Z4133 u109 109),Z522,Z522⟩,Z1375,(R u106 Z2252 106),(R Z3312 u126 126)⟩,⟨(R u65 Z821 65),Z1505,(R u121 Z2523 121),Z3670⟩,⟨Z1000,(R u65 Z1670 65),Z2692,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3975 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),Z1749,Z2767⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z599,(R (R Z4160 u53 53) u126 126),Z599,Z599⟩,(R u91 Z1411 91),(R (R Z2299 u46 46) u173 173),Z3384⟩,⟨Z876,(R u91 Z1561 91),Z2586,Z3899⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3995,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,Z1794,Z2813⟩,⟨⟨(R u1 Z385 1),(R Z4088 u126 126),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1274,(R u57 Z2078 57),(R u57 Z3112 57)⟩,⟨(R u7 Z704 7),(R Z1450 u157 157),(R u112 Z2416 112),Z3472⟩,⟨(R Z924 u27 27),Z1584,Z2627,Z3919⟩⟩,⟨⟨⟨Z187,Z4013,Z187,Z187⟩,(R u71 Z1148 71),Z1847,Z2843⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,(R u91 Z1351 91),(R (R Z2196 u59 59) u171 171),(R Z3261 u125 125)⟩,⟨(R Z763 u48 48),Z1486,(R u112 (R u110 Z2476 110) 112),Z3603⟩,⟨(R (R Z974 u52 52) u148 148),Z1636,Z2680,Z3937⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4034,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1186,(R u6 Z1924 6),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z538,(R Z4137 u109 109),Z538,Z538⟩,Z1389,(R u112 Z2256 112),Z3320⟩,⟨(R u65 Z830 65),Z1518,(R u121 Z2531 121),Z3756⟩,⟨Z1004,(R u65 Z1682 65),Z2696,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),Z1760,(R Z2776 u53 53)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4060,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1235 57),(R u71 Z2004 71),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z630 u69 69) u78 78) u109 109),Z4164,(R (R (R Z630 u69 69) u78 78) u109 109),(R (R (R Z630 u69 69) u78 78) u109 109)⟩,Z1415,Z2382,Z3390⟩,⟨Z886,(R u91 Z1565 91),(R Z2592 u122 122),Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4001,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),Z1800,Z2824⟩,⟨⟨(R Z417 u105 105),(R Z4093 u109 109),(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1291 u58 58) u154 154),(R u110 (R u106 Z2154 106) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z720 71),Z1457,(R Z2434 u109 109),Z3501⟩,⟨Z931,(R (R Z1609 u64 64) u160 160),Z2639,Z3925⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4018,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),Z1852,Z2847⟩,⟨⟨(R u91 Z503 91),(R Z4123 u109 109),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1359 91),(R (R Z2217 u105 105) u123 123),Z3297⟩,⟨(R Z786 u78 78),Z1491,(R u57 Z2490 57),Z3610⟩,⟨Z979,Z1640,Z2684,Z3941⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4041,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1193,(R u7 Z1967 7),Z2891⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4148 u53 53),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1393,(R u112 (R u106 Z2260 106) 112),Z3325⟩,⟨Z845,Z1534,Z2548,Z3817⟩,⟨Z1035,Z1696,Z2729,(R Z3961 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1775,Z2783⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4078,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1251 121),(R Z2033 u48 48),Z3097⟩,⟨(R u6 Z647 6),Z1419,Z2396,Z3425⟩,⟨Z895,Z1570,Z2613,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4005 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2834⟩,⟨⟨(R Z443 u42 42),Z4098,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1306,Z2181,Z3211⟩,⟨(R u71 Z727 71),(R Z1477 u125 125),(R u112 (R u110 Z2465 110) 112),Z3524⟩,⟨(R u91 Z939 91),Z1614,(R Z2645 u123 123),(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4025,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1168,(R (R Z1878 u5 5) u53 53),Z2857⟩,⟨⟨(R u91 Z512 91),Z4128,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1371 91) u123 123),(R Z2221 u123 123),(R u112 Z3307 112)⟩,⟨(R u1 Z802 1),Z1496,(R u57 Z2503 57),Z3635⟩,⟨Z987,(R u1 Z1650 1),Z2688,Z3945⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4045,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u7 Z1976 7),Z2907⟩,⟨⟨Z576,Z4152,Z576,Z576⟩,(R u91 Z1403 91),(R u106 Z2264 106),Z3353⟩,⟨Z856,Z1543,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩,⟨Z1043,(R Z1718 u42 42),(R Z2748 u125 125),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3972,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1057,(R Z1742 u102 102),Z2764⟩,⟨⟨(R u71 Z312 71),Z4051,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R u71 Z1993 71),(R u57 Z2923 57)⟩,⟨⟨Z590,Z4157,Z590,Z590⟩,(R u91 Z1408 91),Z2269,Z3378⟩,⟨Z870,(R Z1557 u27 27),Z2579,Z3896⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3990,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),Z1784,Z2806⟩,⟨⟨(R u1 Z379 1),(R Z4085 u53 53),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1260 121),(R u112 Z2054 112),(R Z3104 u122 122)⟩,⟨(R u7 Z695 7),Z1430,(R u112 Z2413 112),Z3446⟩,⟨Z905,Z1576,Z2623,Z3914⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u71 Z1142 71),Z1828,Z2839⟩,⟨⟨(R u106 Z463 106),Z4106,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1320 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z745,Z1482,(R u112 Z2471 112),Z3559⟩,⟨Z954,Z1626,Z2677,Z3934⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4030 u126 126),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1178,(R u6 Z1915 6),Z2869⟩,⟨⟨Z527,(R Z4134 u109 109),Z527,Z527⟩,Z1386,(R u106 Z2253 106),Z3317⟩,⟨(R u65 Z824 65),Z1508,(R u121 Z2525 121),Z3689⟩,⟨Z1001,(R u65 Z1673 65),Z2693,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3976 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1071 6),Z1751,Z2768⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4057,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨(R Z601 u5 5),(R Z4161 u53 53),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R (R Z2300 u46 46) u173 173),Z3385⟩,⟨Z880,Z1562,(R Z2588 u122 122),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3996,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,Z1795,Z2814⟩,⟨⟨(R u65 Z396 65),Z4089,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1277,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨(R u7 Z706 7),(R Z1451 u157 157),(R u112 Z2418 112),Z3488⟩,⟨(R u91 Z926 91),Z1587,Z2630,Z3920⟩⟩,⟨⟨⟨Z188,Z4014,Z188,Z188⟩,(R u71 Z1150 71),Z1849,Z2844⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,(R u91 Z1353 91),Z2203,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u112 Z772 112),Z1487,(R u112 (R u110 Z2477 110) 112),Z3606⟩,⟨(R (R Z975 u52 52) u148 148),Z1637,Z2681,Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4035,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1187,(R (R Z1926 u46 46) u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z548 u140 140),(R (R Z4138 u109 109) u126 126),(R Z548 u140 140),(R Z548 u140 140)⟩,Z1390,Z2257,Z3321⟩,⟨(R u65 Z832 65),(R (R Z1531 u78 78) u126 126),(R u121 Z2532 121),Z3757⟩,⟨(R (R Z1027 u5 5) u53 53),(R u65 Z1685 65),Z2697,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),Z1763,(R Z2777 u53 53)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4061 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1237 u27 27),Z2011,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),(R Z4165 u126 126),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2393,Z3413⟩,⟨Z889,(R u91 Z1566 91),(R Z2593 u122 122),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1122 7),Z1803,(R Z2829 u53 53)⟩,⟨⟨Z421,Z4095,Z421,Z421⟩,(R (R Z1292 u58 58) u154 154),(R u110 (R u106 Z2161 106) 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z721 71),Z1462,(R u112 (R u110 Z2462 110) 112),Z3505⟩,⟨(R u91 Z933 91),(R (R Z1610 u64 64) u160 160),(R Z2641 u123 123),Z3926⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4019,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),Z1863,Z2849⟩,⟨⟨(R u91 Z506 91),Z4125,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1360 91),(R Z2218 u105 105),(R u112 Z3298 112)⟩,⟨Z792,Z1492,(R u57 Z2496 57),Z3611⟩,⟨Z981,(R u1 Z1644 1),Z2685,Z3942⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4042,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R u7 Z1968 7),Z2892⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4149,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1394,(R u112 (R u106 Z2261 106) 112),Z3327⟩,⟨Z847,Z1536,Z2560,Z3818⟩,⟨Z1037,Z1699,Z2730,(R Z3962 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1777,Z2786⟩,⟨⟨Z368,Z4080,Z368,Z368⟩,(R u121 Z1252 121),(R Z2035 u48 48),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z650 6),Z1420,Z2398,Z3427⟩,⟨Z896,(R u91 Z1571 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4006 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),(R (R Z1822 u52 52) u164 164),Z2835⟩,⟨⟨(R Z446 u42 42),Z4099,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1316,Z2183,Z3231⟩,⟨(R u71 Z729 71),(R Z1478 u125 125),(R u112 Z2466 112),Z3545⟩,⟨(R u91 Z942 91),Z1617,(R Z2646 u123 123),(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4026,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1170,Z1890,Z2858⟩,⟨⟨Z513,Z4129,Z513,Z513⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨(R u1 Z806 1),Z1497,(R u121 Z2516 121),Z3641⟩,⟨Z992,(R u1 Z1653 1),Z2689,Z3946⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4046 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,(R u7 Z1977 7),Z2908⟩,⟨⟨Z577,(R Z4153 u53 53),Z577,Z577⟩,(R u91 Z1404 91),(R u106 Z2265 106),Z3372⟩,⟨Z858,Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨Z1045,(R u106 Z1721 106),(R Z2750 u125 125),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3973,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),Z1746,Z2765⟩,⟨⟨(R u71 Z313 71),Z4053,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R u71 Z1994 71),(R u57 Z2924 57)⟩,⟨⟨Z593,(R Z4158 u53 53),Z593,Z593⟩,(R u91 Z1409 91),Z2289,Z3380⟩,⟨Z873,(R Z1559 u27 27),Z2580,Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3991,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),Z1786,Z2811⟩,⟨⟨(R u1 Z382 1),Z4086,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1261 121),(R Z2060 u102 102),(R u57 Z3106 57)⟩,⟨(R u7 Z701 7),Z1431,(R u112 Z2414 112),Z3469⟩,⟨Z911,(R u91 Z1578 91),Z2624,Z3915⟩⟩,⟨⟨⟨Z162,(R Z4011 u126 126),Z162,Z162⟩,(R u71 Z1144 71),Z1832,Z2840⟩,⟨⟨(R Z468 u78 78),Z4107,(R Z468 u78 78),(R Z468 u78 78)⟩,(R Z1321 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨Z751,Z1484,(R u112 (R u110 Z2473 110) 112),Z3598⟩,⟨(R Z972 u148 148),Z1634,Z2678,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z280 u69 69) 70) u78 78) u102 102),Z4031,(R (R (R u70 (R Z280 u69 69) 70) u78 78) u102 102),(R (R (R u70 (R Z280 u69 69) 70) u78 78) u102 102)⟩,Z1181,(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z529,(R (R Z4135 u53 53) u109 109),Z529,Z529⟩,Z1387,(R u112 Z2254 112),Z3318⟩,⟨(R u65 Z826 65),Z1509,(R u121 Z2528 121),Z3690⟩,⟨Z1002,(R u65 Z1676 65),Z2694,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),Z1752,Z2770⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4058 u53 53),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,Z1413,(R (R Z2301 u46 46) u173 173),Z3386⟩,⟨Z882,Z1563,(R Z2589 u122 122),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3997 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),Z1798,Z2815⟩,⟨⟨(R u65 Z399 65),Z4090,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1280,(R u57 Z2081 57),(R u57 Z3118 57)⟩,⟨(R Z709 u143 143),(R Z1453 u157 157),Z2425,Z3491⟩,⟨Z928,Z1590,Z2633,(R Z3921 u109 109)⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,(R u71 Z1152 71),Z1850,Z2845⟩,⟨⟨(R Z495 u27 27),(R Z4111 u126 126),(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1354 91),Z2205,Z3295⟩,⟨(R u112 Z775 112),Z1488,(R u112 Z2486 112),Z3608⟩,⟨(R (R Z976 u52 52) u148 148),Z1638,Z2682,Z3939⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4038,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1189,Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4139 u109 109),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1391,Z2258,Z3322⟩,⟨(R u65 Z834 65),(R (R Z1532 u78 78) u126 126),Z2537,Z3810⟩,⟨(R (R Z1029 u5 5) u53 53),(R Z1687 u105 105),Z2698,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1773,(R Z2778 u53 53)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4062,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u91 Z1246 91) 121),Z2017,Z3052⟩,⟨⟨(R u6 Z641 6),Z4166,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2394,Z3415⟩,⟨Z892,(R u91 Z1567 91),Z2594,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),Z1806,(R Z2830 u53 53)⟩,⟨⟨Z424,Z4096,Z424,Z424⟩,(R (R Z1293 u58 58) u154 154),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z723 71),Z1475,(R u112 (R u110 Z2463 110) 112),Z3517⟩,⟨(R u91 Z935 91),(R (R Z1612 u64 64) u160 160),(R Z2642 u123 123),Z3927⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4022,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,(R (R Z1875 u5 5) u53 53),Z2850⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,(R u91 Z1365 91),(R (R Z2219 u105 105) u123 123),Z3299⟩,⟨(R u1 Z795 1),Z1493,(R u57 Z2497 57),Z3613⟩,⟨Z984,(R u1 Z1647 1),Z2686,Z3943⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4043 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R u7 Z1971 7),Z2904⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,Z1395,(R u112 (R u106 Z2262 106) 112),Z3328⟩,⟨Z849,Z1537,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨Z1039,Z1705,Z2739,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1778,Z2792⟩,⟨⟨(R u1 Z370 1),(R Z4081 u109 109),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u91 Z1255 91) 121),(R u112 Z2042 112),(R (R Z3100 u122 122) u123 123)⟩,⟨Z686,Z1421,Z2399,Z3441⟩,⟨Z897,(R u91 Z1572 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4007,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2836⟩,⟨⟨Z450,(R Z4100 u126 126),Z450,Z450⟩,(R Z1317 u122 122),Z2185,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z730 71),(R Z1479 u125 125),(R u112 Z2467 112),Z3546⟩,⟨Z947,Z1619,Z2674,Z3931⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4027 u53 53),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R (R (R Z1900 u69 69) u102 102) u109 109),Z2859⟩,⟨⟨(R u91 Z516 91),(R Z4130 u126 126),(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1373 91) u123 123),(R u112 (R u106 Z2250 106) 112),(R u112 Z3309 112)⟩,⟨(R u1 Z808 1),Z1499,(R u121 Z2519 121),Z3661⟩,⟨Z998,(R u1 Z1656 1),Z2690,Z3947⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4047,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R u7 Z1978 7),Z2909⟩,⟨⟨Z578,Z4154,Z578,Z578⟩,(R u91 Z1405 91),(R u112 Z2266 112),Z3373⟩,⟨Z860,Z1549,Z2568,Z3866⟩,⟨Z1048,Z1722,(R Z2751 u125 125),(R Z3969 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3974,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),Z1748,Z2766⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4054 u109 109),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1216,(R u71 Z1997 71),(R u57 Z2925 57)⟩,⟨⟨Z596,(R Z4159 u53 53),Z596,Z596⟩,(R u91 Z1410 91),(R (R Z2297 u46 46) u173 173),Z3382⟩,⟨Z875,(R Z1560 u27 27),Z2583,Z3898⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3992,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z1789,Z2812⟩,⟨⟨(R u1 Z383 1),Z4087,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1269,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u7 Z703 7),Z1440,(R u112 Z2415 112),Z3470⟩,⟨(R Z919 u27 27),(R u91 Z1579 91),Z2626,Z3916⟩⟩,⟨⟨⟨Z163,(R Z4012 u126 126),Z163,Z163⟩,(R u71 Z1146 71),Z1846,Z2841⟩,⟨⟨Z474,(R Z4108 u53 53),Z474,Z474⟩,(R u91 Z1349 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z761 u48 48),Z1485,(R u112 (R u110 Z2475 110) 112),Z3602⟩,⟨(R (R Z973 u52 52) u148 148),Z1635,Z2679,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4032,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1184,(R u6 Z1921 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z535,(R Z4136 u109 109),Z535,Z535⟩,Z1388,(R u112 Z2255 112),Z3319⟩,⟨(R u65 Z828 65),Z1512,(R u121 Z2529 121),Z3696⟩,⟨Z1003,(R u65 Z1679 65),Z2695,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),Z1754,Z2771⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4059,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1234 57),(R u71 Z2003 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z628 u69 69) u78 78) u109 109),(R Z4163 u126 126),(R (R (R Z628 u69 69) u78 78) u109 109),(R (R (R Z628 u69 69) u78 78) u109 109)⟩,Z1414,(R Z2302 u173 173),Z3388⟩,⟨Z884,Z1564,(R Z2591 u122 122),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3998 u109 109),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),Z1799,Z2823⟩,⟨⟨(R u65 Z405 65),Z4092,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1286,(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨(R u71 Z717 71),(R Z1454 u157 157),Z2427,Z3495⟩,⟨(R u91 Z929 91),Z1601,Z2636,(R Z3922 u109 109)⟩⟩,⟨⟨⟨Z190,Z4016,Z190,Z190⟩,(R u71 Z1153 71),Z1851,Z2846⟩,⟨⟨(R Z500 u27 27),Z4112,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1356 91),Z2214,(R u112 Z3296 112)⟩,⟨(R u112 Z784 112),Z1490,Z2488,Z3609⟩,⟨(R (R Z977 u52 52) u148 148),Z1639,Z2683,Z3940⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4039 u109 109),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1191,(R u7 Z1965 7),Z2890⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4147,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1392,Z2259,Z3323⟩,⟨Z840,(R (R Z1533 u78 78) u126 126),Z2541,Z3816⟩,⟨Z1032,Z1693,Z2699,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),Z1774,Z2780⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4077,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1249 121),Z2023,Z3096⟩,⟨⟨(R u6 Z644 6),(R Z4167 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,Z2395,Z3422⟩,⟨Z894,Z1569,Z2607,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),Z1812,Z2833⟩,⟨⟨Z433,(R Z4097 u53 53),Z433,Z433⟩,(R (R Z1295 u58 58) u154 154),Z2170,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z726 71),(R Z1476 u125 125),(R u112 (R u110 Z2464 110) 112),Z3519⟩,⟨Z937,(R (R Z1613 u64 64) u160 160),(R Z2644 u123 123),Z3928⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4023 u109 109),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1163,(R (R Z1876 u5 5) u53 53),Z2855⟩,⟨⟨(R u91 Z510 91),(R Z4127 u53 53),(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2220 u105 105) u123 123),(R u112 Z3300 112)⟩,⟨(R u1 Z798 1),Z1494,(R u57 Z2502 57),Z3633⟩,⟨Z986,(R u1 Z1649 1),Z2687,Z3944⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4044,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,(R u7 Z1974 7),Z2906⟩,⟨⟨Z556,(R Z4151 u126 126),Z556,Z556⟩,(R u91 Z1402 91),(R u106 Z2263 106),Z3351⟩,⟨Z854,Z1538,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩,⟨Z1041,(R Z1715 u42 42),(R Z2747 u125 125),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),Z1780,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u1 Z373 1),Z4083,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u91 Z1257 91) 121),Z2043,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u7 Z691 7),Z1427,Z2401,Z3443⟩,⟨Z898,(R u91 Z1573 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1132 u151 151),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2837⟩,⟨⟨(R u106 Z451 106),Z4101,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1318 u122 122),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z732 71),(R Z1480 u125 125),(R u112 Z2469 112),Z3550⟩,⟨Z951,Z1620,Z2675,Z3932⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4028,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1174,(R (R (R Z1902 u69 69) u102 102) u109 109),Z2862⟩,⟨⟨(R u91 Z519 91),Z4131,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 Z1374 91) u123 123),(R u106 Z2251 106),(R u112 Z3310 112)⟩,⟨(R Z814 u145 145),Z1500,(R u121 Z2522 121),Z3663⟩,⟨Z999,(R Z1661 u161 161),Z2691,Z3948⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4049,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R u71 Z1988 71),Z2910⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,(R u91 Z1406 91),(R u112 Z2267 112),Z3375⟩,⟨Z863,Z1550,Z2570,Z3868⟩,⟨(R Z1051 u69 69),(R u106 Z1727 106),(R Z2752 u125 125),(R Z3970 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
