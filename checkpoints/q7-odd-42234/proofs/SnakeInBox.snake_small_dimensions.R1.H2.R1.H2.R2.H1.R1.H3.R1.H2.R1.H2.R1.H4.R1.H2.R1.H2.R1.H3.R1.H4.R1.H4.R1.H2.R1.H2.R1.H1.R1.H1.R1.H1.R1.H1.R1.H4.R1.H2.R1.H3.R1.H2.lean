import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2463183 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (lf 55528894275619) (lf 9298023808194401697964) (lf 16980336845)) (node (node (lf 647199) (lf 12482723845) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 1613893) (lf 130307766132933)) (node (node (lf 10256524826167014998022) (lf 12482723857) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751783081) (lf 113813212455107) (lf 132507057873101)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 132505178595529) (lf 8389492796))) (node (node (node (lf 73733) (lf 3309881) (lf 73733) (lf 73733)) (lf 125906229469349) (lf 12953575611) (lf 53332690034719)) (node (node (lf 401425) (lf 16107044869) (lf 401425) (lf 401425)) (lf 7315234853) (lf 125907840311491) (lf 60479716769830)) (node (node (lf 88520954929301) (lf 16107044881) (lf 88520954929301) (lf 88520954929301)) (lf 11289668610479358230546) (lf 7315529805) (lf 1957999)) (node (node (lf 10671579287) (lf 12885884992) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 6107586627) (lf 141304157569248))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 292768064398032928) (lf 123160269275294)) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 5302181955) (lf 66527500738601)) (node (node (lf 50031738707987) (lf 15704719384) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 6376005711) (lf 62129856946257)) (node (node (lf 87045020344130017658339344) (lf 131955623329876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 6308905030) (lf 3178765))) (node (node (node (lf 630813) (lf 3252619) (lf 630813) (lf 630813)) (lf 128105521160357) (lf 9445602264933327044768) (lf 6778806339)) (node (node (lf 99516071190675) (lf 1916935) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 119310502125765) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 104465954029718) (lf 16040714439) (lf 132506789224625)) (node (node (lf 2617548835) (lf 15033417824) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 51683154083866) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 9298023808193998979228) (lf 15101239453)) (node (node (lf 1433745) (lf 13422362629) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 55531042021443) (lf 129757943210148)) (node (node (lf 711652314142883974) (lf 13422362641) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030833321) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 6375612447) (lf 15704997946) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 132506252353741) (lf 17249050813))) (node (node (node (lf 1122437) (lf 3211583) (lf 1122437) (lf 1122437)) (lf 8412526037914533249156) (lf 12953575583) (lf 69825498701903)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 125908377215173) (lf 7047258185)) (node (node (lf 119307817394325) (lf 16912449553) (lf 119307817394325) (lf 119307817394325)) (lf 31339638579221) (lf 13758980293) (lf 69826572574799)) (node (node (lf 14966579351) (lf 119860189937736) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 5704925252) (lf 3162371))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 141300197744829) (lf 6510329888)) (node (node (lf 29138736029715) (lf 12885426183) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 109964519030918) (lf 66527500509225)) (node (node (lf 87421711769747) (lf 10201579544) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524820) (lf 7449731147) (lf 62129722499121)) (node (node (lf 106113677910173) (lf 123159932829786) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 51682550005782) (lf 3293453))) (node (node (node (lf 1417361) (lf 1105925) (lf 1417361) (lf 1417361)) (lf 8560081976655523119240) (lf 5033730115) (lf 1876069)) (node (node (lf 117110136283283) (lf 983047) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 128107668906181) (lf 68727060930661)) (node (node (lf 4093911069) (lf 109963242962996) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 53331750412365) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 14967070923) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 69823350956091) (lf 16980287645)) (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 1417261) (lf 55531042086981) (lf 7449944135)) (node (node (lf 31337759301653) (lf 14630469649) (lf 31337759301653) (lf 31337759301653)) (lf 8855234388183685070992) (lf 129207314768067) (lf 132507057823949)) (node (node (lf 4228112407) (lf 12483280954) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 8855446076609772716176) (lf 8523726910))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (lf 3154452519) (lf 1581121) (lf 6376087583)) (node (node (lf 1812111379) (lf 139271) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 8412670172895966150788) (lf 7584161833)) (node (node (lf 7969822190145161576596) (lf 92369177608216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 1712333) (lf 13503584177088541343790)) (node (node (lf 53328528793629) (lf 131954818023496) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 5704810516) (lf 3227907))) (node (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3837174995301750325256) (lf 141300197744817) (lf 15101321433)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 44535120453701) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 12819308695) (lf 14027448523) (lf 508966138500743216)) (node (node (lf 106113677893785) (lf 14630715482) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 123709622395033) (lf 3244303))) (node (node (node (lf 1679493) (lf 1089553) (lf 1679493) (lf 1679493)) (lf 1400875) (lf 6644359235) (lf 59930430971973)) (node (node (lf 117110136348821) (lf 1032199) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 62127843418185) (lf 811091)) (node (node (lf 3615787041520735256611) (lf 16913350780) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557138605) (lf 122060489179290) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (lf 125905692565667) (lf 69823216705567) (lf 1826911)) (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 112713432342723) (lf 60480119652422)) (node (node (lf 252219172996694036) (lf 15301640209) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187619) (lf 5436448843) (lf 139104127590605)) (node (node (lf 10805829787) (lf 123158187999296) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 5704933395) (lf 141304224686305))) (node (node (node (lf 581639) (lf 3342661) (lf 581639) (lf 581639)) (lf 11342766243) (lf 35738356162593) (lf 8523603999)) (node (node (lf 3422740499) (lf 10200743943) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486564) (lf 4899528771) (lf 66528037642341)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 270246767524986900) (lf 1941709) (lf 131957436268718)) (node (node (lf 35736342732825) (lf 119860995244116) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 118761551593620) (lf 3350935))) (node (node (node (lf 630801) (lf 3162479) (lf 630801) (lf 630801)) (lf 128104447402149) (lf 7121298999747529801888) (lf 15101272225)) (node (node (lf 83417800140907063963435012) (lf 15033171975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 468418346611163204) (lf 131957033337000)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 12819161239) (lf 13893198023) (lf 141303419347177)) (node (node (lf 7084274890716363292816) (lf 15705309280) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 123159866572952) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 11274616837) (lf 918828892453732484) (lf 918828892453732484)) (lf 1342104577746755618) (lf 13356277955) (lf 486445941139456036)) (node (node (lf 7822230220957885309060) (lf 11274616849) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494649641645491191824) (lf 1663051) (lf 13429788193594314162220)) (node (node (lf 1319069) (lf 138550545711156) (lf 1319069) (lf 1319069)) (lf 11511056563710483300376) (lf 101553901283135817486237712) (lf 2072701)) (node (node (lf 93469629776035) (lf 16107159664) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 15101288605) (lf 3227941))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 9298023808194401697948) (lf 16980336797)) (node (node (lf 647215) (lf 12483338298) (lf 647215) (lf 647215)) (lf 129205167038635) (lf 46734143692867) (lf 130307766132901)) (node (node (lf 10268893331) (lf 12483436602) (lf 10268893331) (lf 10268893331)) (lf 132503030849705) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (lf 12953526425) (lf 132506252353743) (lf 8389492796))) (node (node (node (lf 172037) (lf 3178813) (lf 172037) (lf 172037)) (lf 125906229502117) (lf 106115691405487) (lf 6510338127)) (node (node (lf 663569) (lf 16107217008) (lf 663569) (lf 663569)) (lf 7315365933) (lf 125908377182403) (lf 1908841)) (node (node (lf 119307280507029) (lf 16107315312) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 7315497029) (lf 8523751535)) (node (node (lf 12819095707) (lf 138551351017536) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 6107586579) (lf 141304157569216))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 292766964886405152) (lf 122610177917086)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 581699) (lf 57731139051561)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 7449747535) (lf 62129856946225)) (node (node (lf 87046200935750735069642768) (lf 14228062292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 6308904982) (lf 3195149))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (lf 128105521225897) (lf 9445602263833815416992) (lf 6778806307)) (node (node (lf 117108257235091) (lf 1917063) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 128106595147973) (lf 129758144315562)) (node (node (lf 1946378261) (lf 11275321384) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 16040845519) (lf 141303419117745)) (node (node (lf 2885984291) (lf 15705342052) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 51683154018330) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 1564735) (lf 16980385997)) (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 46734412161093) (lf 127558718357668)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 2080595991) (lf 131953878499386) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 132506252353737) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3244351) (lf 1220741) (lf 1220741)) (lf 8412526040113556504708) (lf 12819325103) (lf 69825498701855)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 125908377247941) (lf 7047258153)) (node (node (lf 119309428007061) (lf 16912621692) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 1679563) (lf 69826572574767)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 5704925204) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 3162463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 2066251531580122365960) (lf 106115691389105) (lf 53332622835744)) (node (node (lf 46730922074131) (lf 12886007872) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 113263121064070) (lf 132506789388489)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 6375989319) (lf 508967238281003088)) (node (node (lf 106113677910169) (lf 125358956118106) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 123709622493385) (lf 3326221))) (node (node (node (lf 1679505) (lf 1089543) (lf 1679505) (lf 1679505)) (lf 8560118005452542083208) (lf 5570601027) (lf 59930162520133)) (node (node (lf 99516339658901) (lf 1106040) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 128106595131529) (lf 62129722662989)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 53331750412361) (lf 9445818464107209818288)) (node (node (lf 3422871587) (lf 15301853284) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 14967070875) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (lf 99517145063587) (lf 69823350956079) (lf 1008926177527169180)) (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 3288703019) (lf 97926090784102505085681668) (lf 7449894983)) (node (node (lf 18143619768329) (lf 14630920282) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 981897982156300482) (lf 132507057823917)) (node (node (lf 6375596055) (lf 109964048269376) (lf 6375596055) (lf 6375596055)) (lf 34638710399027) (lf 696403) (lf 8523595838))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (lf 3154436131) (lf 35738356260913) (lf 69825364451407)) (node (node (lf 3422724115) (lf 1187847) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 8412670172896167501956) (lf 8121032777)) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286613) (lf 15906513101) (lf 132507192090831)) (node (node (lf 35736342749209) (lf 13422755912) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 14564368581) (lf 3260675))) (node (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3837174995301750308872) (lf 106115557105825) (lf 15101321425)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 40136939708425) (lf 131957033566408)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 1564857) (lf 14027448519) (lf 132507192107185)) (node (node (lf 123705863938201) (lf 138553095848026) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 123159866671304) (lf 3260687))) (node (node (node (lf 1417373) (lf 1187973) (lf 1417373) (lf 1417373)) (lf 25841543503907) (lf 5570650179) (lf 59930430971941)) (node (node (lf 6641530511650192507012) (lf 1106046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446953) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 1286299) (lf 15704948788) (lf 1286299) (lf 1286299)) (lf 66524816023593) (lf 62128917192781) (lf 811059)) (node (node (lf 11208532131) (lf 1917054) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 15101288661) (lf 3293473)))) (node (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (lf 125906229436579) (lf 11732417495893935505438) (lf 6510338139)) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 117111478853827) (lf 60480119652390)) (node (node (lf 252215324504653832) (lf 15302008932) (lf 252215324504653832) (lf 252215324504653832)) (lf 3557187603) (lf 5167996997) (lf 139104127590573)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 745555) (lf 141304224686273))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (lf 11745435815) (lf 35738221944865) (lf 105785658228184424664121374)) (node (node (lf 5570224147) (lf 10201653272) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 5302198343) (lf 62129454227529)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 1695823) (lf 131957436039342)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 6376022087) (lf 3178761))) (node (node (node (lf 237573) (lf 3285391) (lf 237573) (lf 237573)) (lf 128104984289447) (lf 9445602264933595545776) (lf 15101206689)) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 468414498119122952) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 15704850472) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564839) (lf 14966972619) (lf 141303419347121)) (node (node (lf 8264866511433774596240) (lf 131956428636256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 1794139) (lf 3195157))) (node (node (node (lf 253969) (lf 11275378728) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 13624713411) (lf 468429893160960036)) (node (node (lf 1237015) (lf 11275477032) (lf 1237015) (lf 1237015)) (lf 91882494649641645356941328) (lf 1486230763086635074) (lf 13429788191944442740780)) (node (node (lf 12684861589) (lf 12080627764) (lf 12684861589) (lf 12684861589)) (lf 12953526453) (lf 101553901350691461298487312) (lf 1024108)) (node (node (lf 1351717) (lf 16912449656) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 14698586317) (lf 3309861))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 55528357437477) (lf 9298023808194401632412) (lf 15101239501)) (node (node (lf 9961593105864873607174) (lf 12885426181) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 55530236715075) (lf 128108474179749)) (node (node (lf 10671562903) (lf 12885426193) (lf 10671562903) (lf 10671562903)) (lf 132504104607919) (lf 120410282221763) (lf 139104127639781)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 123709085556937) (lf 17249050861))) (node (node (node (lf 303109) (lf 3277117) (lf 303109) (lf 303109)) (lf 6641602578041397330052) (lf 106115691405471) (lf 8523620447)) (node (node (lf 1187977) (lf 983045) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 117111747322053) (lf 7584161893)) (node (node (lf 88520954929289) (lf 983057) (lf 88520954929289) (lf 88520954929289)) (lf 33538930286643) (lf 486432745389113412) (lf 7584211023)) (node (node (lf 14966579355) (lf 12885934144) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 1744981) (lf 141304157438144))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 106115691421881) (lf 1843297)) (node (node (lf 84672462880915) (lf 12482723847) (lf 84672462880915) (lf 84672462880915)) (lf 7449468971) (lf 647239) (lf 66528037642313)) (node (node (lf 10404368998033204142098) (lf 10201530392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 5302214727) (lf 62129856716849)) (node (node (lf 87046201075363972919820304) (lf 138552693194836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860085) (lf 5503500310) (lf 3244301))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 6789194545579406164104) (lf 1597507) (lf 811075)) (node (node (lf 99516339626131) (lf 16107044871) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 128107668906183) (lf 130857655943338)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 3422855203) (lf 131956697071716) (lf 3422855203) (lf 3422855203)) (lf 139101174472891) (lf 50033282596890) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 35738356244527) (lf 16980385949)) (node (node (lf 1302663) (lf 14227767301) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 55530505183301) (lf 129757741613220)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 4228112411) (lf 12483231802) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 8265082710607389065360) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (lf 1368103) (lf 12819325087) (lf 6376087631)) (node (node (lf 1204243) (lf 1032197) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 7822338331541218279556) (lf 8121098345)) (node (node (lf 6789122479188201341064) (lf 1032209) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 15906480331) (lf 8523735119)) (node (node (lf 8191210140627843104918) (lf 125357748158536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 46734747664404) (lf 3195139))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 3837174995301750325284) (lf 141300197744825) (lf 53332622835744)) (node (node (lf 46731190509587) (lf 13422362631) (lf 46731190509587) (lf 46731190509587)) (lf 4058562945784431853606) (lf 113263053914246) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 7449731143) (lf 508967238281003056)) (node (node (lf 123705863954585) (lf 15705260122) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 123709622493337) (lf 3162383))) (node (node (node (lf 1286277) (lf 139269) (lf 1286277) (lf 1286277)) (lf 8560118009301034123400) (lf 6644342851) (lf 59930162520101)) (node (node (lf 117108525703317) (lf 16912449543) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 8560262142083443769540) (lf 62129722662957)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 6644097059) (lf 16108044400) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 14698504347) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 1597575) (lf 1597575)) (lf 125905424130211) (lf 69823350956063) (lf 1135026967093543068)) (node (node (lf 1695903) (lf 15033171973) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 97926681079912863791333380) (lf 6644359207)) (node (node (lf 31337759301641) (lf 15033171985) (lf 31337759301641) (lf 31337759301641)) (lf 8855301943827497287824) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 6107603027) (lf 69826371108926))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (lf 10846892702916925472774) (lf 35738356260897) (lf 69825364451359)) (node (node (lf 5570207763) (lf 1105937) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 1630279) (lf 8121032745)) (node (node (lf 7969822190145161576584) (lf 102264782405656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 1679557) (lf 132507192090799)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 14564368533) (lf 3285391))) (node (node (node (lf 237585) (lf 3309933) (lf 237585) (lf 237585)) (lf 97318121824421) (lf 141300197728417) (lf 17248821471)) (node (node (lf 46732801155093) (lf 14630469639) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 44535120453641) (lf 131957033566376)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 1515687) (lf 14966989007) (lf 141303419363561)) (node (node (lf 123708011454621) (lf 14630764634) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 123159866671256) (lf 3293455))) (node (node (node (lf 1679517) (lf 10200743941) (lf 1679517) (lf 1679517)) (lf 1342097980676988962) (lf 6644392003) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 10200743953) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91880723694654925561987088) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 62128917192777) (lf 679987)) (node (node (lf 11476967587) (lf 16107110512) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 15101288653) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3211577) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 11732696719620923932702) (lf 53332690034767)) (node (node (lf 139273) (lf 1916933) (lf 139273) (lf 139273)) (lf 7315267629) (lf 125907571876035) (lf 57181181886502)) (node (node (lf 252219172996694024) (lf 1916945) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840803) (lf 7315497035) (lf 9298240007368015970476)) (node (node (lf 12819112095) (lf 15705047104) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 680003) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (lf 783718705347707014) (lf 292768064666533936) (lf 123710025195727)) (node (node (lf 3422773267) (lf 11274616839) (lf 3422773267) (lf 3422773267)) (lf 3288719403) (lf 5302198343) (lf 62129454227497)) (node (node (lf 50029859659795) (lf 123155503644696) (lf 50029859659795) (lf 50029859659795)) (lf 270246767524872212) (lf 5436465227) (lf 131407344681134)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 6376022039) (lf 3211529))) (node (node (node (lf 368645) (lf 3309935) (lf 368645) (lf 368645)) (lf 97318121808009) (lf 9445602264933595545760) (lf 9445746397715736690848)) (node (node (lf 83418980840616371454885892) (lf 15301640199) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 468418346611163144) (lf 130857723322570)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564823) (lf 16040714443) (lf 132507057660081)) (node (node (lf 8265006124671624773776) (lf 15033368672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 52232909905947) (lf 3227925))) (node (node (node (lf 385041) (lf 12080021509) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 13624729795) (lf 486444291670442020)) (node (node (lf 1677910035) (lf 12080021521) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 1486237360290627659) (lf 132507057873125)) (node (node (lf 1286293) (lf 105565599039546) (lf 1286293) (lf 1286293)) (lf 12416622761) (lf 114912858317001) (lf 8389492796)) (node (node (lf 29139809902627) (lf 1032312) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 16980336853) (lf 3211559))))) (node (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (lf 55528894308389) (lf 9298010295745849426076) (lf 16980386005)) (node (node (lf 1302673) (lf 12885991488) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 46734412128323) (lf 129757943210180)) (node (node (lf 10671546515) (lf 12886089792) (lf 10671546515) (lf 10671546515)) (lf 106114751766697) (lf 129206375243971) (lf 130307900350669)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 132505178579145) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3162431) (lf 565253) (lf 565253)) (lf 8412490009117514285188) (lf 12953575599) (lf 6510338079)) (node (node (lf 1319057) (lf 1089656) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 125907840344261) (lf 8121032805)) (node (node (lf 119307817394327) (lf 1187960) (lf 119307817394327) (lf 119307817394327)) (lf 31339638579237) (lf 14027432139) (lf 7584210991)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 46734814781461) (lf 141303352131776))) (node (node (node (lf 79790579942186610048679940) (lf 3244369) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 31338833174537) (lf 106115691421857) (lf 6510329936)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 113812943986883) (lf 66528037642281)) (node (node (lf 10404369013426366930962) (lf 138548666662936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103366442524836) (lf 6375989323) (lf 62129722695761)) (node (node (lf 88521357631641) (lf 14228111444) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 6308806678) (lf 3260685))) (node (node (node (lf 1286289) (lf 57349) (lf 1286289) (lf 1286289)) (lf 8560118009301034123428) (lf 4765294659) (lf 811043)) (node (node (lf 117108525670547) (lf 16107233392) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 128107132035269) (lf 1941613)) (node (node (lf 2214830101) (lf 105565196386356) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 6644080675) (lf 15301804132) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 423388398255423514) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 35738356244511) (lf 16980287693)) (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 13745439023113) (lf 14228267092) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 129207314800843) (lf 139104396091621)) (node (node (lf 6375596059) (lf 138550948364346) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 8855446076609906966672) (lf 8523726942))) (node (node (node (lf 1613957) (lf 3309887) (lf 1613957) (lf 1613957)) (lf 2751782947) (lf 864796144299262110) (lf 8523604059)) (node (node (lf 1543675923) (lf 1089662) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 8412634141899923931268) (lf 7584161865)) (node (node (lf 7969714099905612644488) (lf 1187966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 14027432133) (lf 8523735087)) (node (node (lf 1318945) (lf 15705112648) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 46734747664404) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3837174991453258285064) (lf 106115691323553) (lf 6510215200)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 1646665) (lf 128108474212521)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 7449862223) (lf 508967238012370992)) (node (node (lf 123708011454623) (lf 131956025983066) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 119311307448473) (lf 3211535))) (node (node (node (lf 1417349) (lf 1187845) (lf 1417349) (lf 1417349)) (lf 8560118009301034107016) (lf 5033746499) (lf 55531981545509)) (node (node (lf 117110136316053) (lf 16912539772) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 10537361557) (lf 123157382692916) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 6644129827) (lf 1917048) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 122610245001371) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 69823216705583) (lf 1135030265628426396)) (node (node (lf 1695919) (lf 15033475168) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 97926681115943859833552900) (lf 7449665575)) (node (node (lf 18143619751945) (lf 15033573472) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 1679437) (lf 139104396091565)) (node (node (lf 3468267126628559306774) (lf 119859653066816) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 33539064487963) (lf 5704933443) (lf 69826371108926))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (lf 96218610196643) (lf 35738356228129) (lf 8523604047)) (node (node (lf 1812127763) (lf 1187975) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 4899528771) (lf 7047028777)) (node (node (lf 7969822190145161560200) (lf 105563317338136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986916) (lf 15906480325) (lf 131957436268750)) (node (node (lf 53330676293663) (lf 13422805064) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 14295802005) (lf 3326211))) (node (node (node (lf 368657) (lf 3342701) (lf 368657) (lf 368657)) (lf 92919941079177) (lf 106115288670369) (lf 17248821465)) (node (node (lf 46732801187861) (lf 14630838362) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 44535120437257) (lf 128108407095464)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 1515671) (lf 16040730831) (lf 132507192074417)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 119311240331416) (lf 3326223))) (node (node (node (lf 1679533) (lf 10201636888) (lf 1679533) (lf 1679533)) (lf 1342104577880981547) (lf 3615931174303144902723) (lf 486445941139456068)) (node (node (lf 7822230220957683957892) (lf 10201735192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91882494582086001678942224) (lf 8560262142083443753096) (lf 13429734148748914294828)) (node (node (lf 12684894365) (lf 12080578612) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 101553310987325458780586000) (lf 6577340466)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 16980386011) (lf 3195173)))) (node (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 11732696719070832476190) (lf 69825498701915)) (node (node (lf 270353) (lf 1917061) (lf 270353) (lf 270353)) (lf 4094009381) (lf 117111747289283) (lf 60480119423014)) (node (node (lf 252219172996677640) (lf 1917073) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 679955) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 292768064666533920) (lf 123710025195679)) (node (node (lf 10134659219) (lf 11275395112) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 598087) (lf 66527500738633)) (node (node (lf 50031738740763) (lf 125354526933016) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 5436465223) (lf 1974385)) (node (node (lf 53330676293657) (lf 15705210964) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 6375923735) (lf 3227913))) (node (node (node (lf 368669) (lf 3342703) (lf 368669) (lf 368669)) (lf 128104984289445) (lf 9445602264933595480224) (lf 827491)) (node (node (lf 86321931657363) (lf 15301927012) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 468418346611146760) (lf 130857723322538)) (node (node (lf 1286173) (lf 11275272232) (lf 1286173) (lf 1286173)) (lf 1368215) (lf 14966972615) (lf 141303419314353)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 51683154083914) (lf 3277077))) (node (node (node (lf 647185) (lf 12080685108) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 111063963566275) (lf 486445941139210276)) (node (node (lf 2080579607) (lf 12080783412) (lf 2080579607) (lf 2080579607)) (lf 106114751783085) (lf 1486237360290619458) (lf 139104396091627)) (node (node (lf 1548445) (lf 109963645616186) (lf 1548445) (lf 1548445)) (lf 12416622745) (lf 123709085573321) (lf 1024060)) (node (node (lf 55528088969251) (lf 16912466044) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 14698586269) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2463183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1946365865f1235190e328808b010e19042f98642969702ac054878f0ef61c84373876a96931ba43bd4b47876e11625a2c0ef026d2d0e205879296831b9c3bd4b3f8e461e3a58dc4b516352cf621a86489677081c5254b398e421e3a59bc6e70ced2cd606a833a966715d43234b31870604d2597c5df0f1e13e439086dd123d2c9637f891e8ca318640458087125e190432186510bee17ac592892b120e1e4c3bf840b08220edc1d789029657164c5754b259656243c5928b2f11ee02a40538b1901aa23fc1bd8463076e0fd43bf892a965f029c052812f165b031c58c4b2b8116021c32a864096530edc3bf4b27837e1922592c0fb121e164c30c85c29647164c2e14351825e0d4409b4b2185e61d3258fc7210ed12c762c985a896371c8434c4b198b2616aa58bc1b50c992c5628a85f0962718943c74b118aea1d2a587c5750ea12c3625f869c96170f944814b0986f6118a583c48d0ced2c162cb859914452c0e063834a960306e406881188f5b21943d64aff837a28c6518808495fb034419c4afb81aa2a0a57cc36915ef0c5c1dc83368f831f040324af588421162579c59315d12bc635f8ae295df0c6c3d54a2988160eb23d5c7ab14512bb620583b708bd2bae25f85c095d303542d54ae7879e1dfa572c0d506712b8e24786768f2b10443ca483b90c620ea201c47b0a5212c2200c40300e61002570c79b15be183c5354adf8f16184454d4ab18b122ac2535c3f914d52b763058a7d0f1618345354adb8a56144a38fc53900f2183438f4ad98a6a12b256bc53509612b565658ad38e3628ca568cacb0e2e28ca565c78b07ee28ca560c36b154b011408f4a338c0628ca53ac38d03ae04d2539c5d10cb929b61fa834894130c3422d48678dce1a1a350c61b0c9119f6159807880b7229402d837706de0dd443c887d110a0d8c50483b7154a29ca0e2ca611131016e53a887d01fe19f4456805b10da009401180210676296c08f877310ce07143f687ab0f9a209c536841b058e0b2c35085bf0f1d219e43688670c4a2a4c3c78abd0e5e2ade042841b155f1f4c42d882c94eb03fc33e888506f622b445280fb00460084543811f111a2abc53088991596228453a879b0f3e2b0253ac1af110a0dec02d886d14ea07143f687ab0f9a29b42058ab708c20c3443c4a7586f62a4c2058361045a29d2565c0fb0e46299c3c7840b0b7e0d84116869e958322b445288950f422a4c2058ab7113a2b2443c467d915a00940118021158221f419d833d14b6047c3b983b7086a0f3c44081bf0f2222a444a87230cfa1e644504ac1915a22940118021150e047c44681bf112a2abc560860711512b063bf8025004210d421d8acb15812b3e11086cd0d112b3625f869895971e4453087231132228444e8ac984421b3437e868894e729845394a9d8a822a72563c387151529c61c38a709097218c4254a3b860211623ebc3df068d1ee604287b90fad19f64378027004a007c51d878b02e61b9c29c80790cfa1c6c44c4ac58b36186c2f04ac382b217c2560c25310f12afe3888078957b1cb43c74a0986c62824437801f150e2234530889904420d1c1f883f300f20fd425588a915771a3455cc6e70ef928263598a87111228244464ab7804a00841bd8361045a1ad41274ab589521a1a559c7150edd2ac6388876e95371c5454d4aaf8d6628244444aad8e462aae32f86989553197c34e4aa78cbe1c8c352869a954b1a9c5394aa385ba0262550c4b50d312a7e314864d153b150c3c74a9b8e2e01e2504c6a30d4e1ad444c8a0910f11f9643187e495331e4c2a78790952f02140a287cf0fcf21943f34a958dd21a945254a938c4a1e4a548c4a314f7140423f4a7586f611844568a750c4a21e43c7830d14f52a3e2e0854d0f1d2a36394878e95170c342304a8987d60eba543c02700462a0a51dc86f003e28ea542c4ab00f12a0e2c985ac95030efc3bf4a7f87ca0eba53ec71b00f1201e0138023100d29ee39188a094f318643c94a778c3e1e4a53ac6b5004a00841274a6d90da219c3c987910a9e29b2539ca65113129c6186846294df0ee41cd4a6d8e5e0212535c3f700f129a63cc870f0f15299e391879094c3197c5304a6584420d1a531c49d0039298601380250cf51ed63da814494bf12f434c4a5d8cbe19ea51dc3b30f16183429c8a3a8fff21843ff4a5b862e296601280230675295e382878a94ab13142e0854f0d311ebe04287af0f9d294e2cd862d098a17023d7c7af100a09d2403c5950b591ed63f587b5100e09d2528c317078a0cda527c53500f12936247867a9497197c33c4a498dde1bc40324a4787e201e2522c68b0d1214dc389807894871a2c3448537095928fe2b08a3e948307ec1a64a3f85c2026251ec5110512007251dc2ab00f128e606385aa946f123c2d44a35819e16aa510c00904122882519c60100f114b636f86e5056e14b403c4a318f9e28be0328a2d8f5e1f0a515c7ab019e28a63d48008944f14443714a2581ae288e0048a2180ca1ea443187c0943f1ae433c4a1d8f9a218c4214a1b8e1a1c2c03c4a1987be0eba50bc6e9142b0f3c3be450b898e142c23f4a13801202143d688650f9d28463e78084941f11ec36e4a0d870a04d2505c0ef0b7128262548a0784421a2a502c6ad12e9280e35689c0940328044f386a513e9280635386ad13c9) (q (ReplayFast.packedGroup 6 0x117a5d3c65f13792abe55780848f5b1eb40044a2d85ea0194516880c906f218441b483590ca20d25d2c3e50f152e8e060816f01ed2e760fa822a973301340964a63854e0eb250ec579143a021251ec2890759280e0fd8336865712743434267896a2ef2021c90f111e0e044e189c700861a8c50186a70d662e9418689bd134e2e9c1338bab035e243c44789bb0c9a159c0b683af07c611545d4416d833205b40ed4267861a01340e8826f157e087c5d140438702010c1b0822d138e099c4de832b134e12fc34e869f0ee21c8439185c1137e270431286fd061a1b344dd879f0ecd0cae13389bd0702010c1b082390476271c367832b0e421c8c4e089bf061a2e9c5d786fd13761da42b38b9d035e1932195c361045a234c487869b0f1e1a7c30c86250c5e12d44dd89b9065602640e7815703590cae4df88d3111e2edc2878ac30039099e1c0804306c208b432f8267161a269a133c65f0702010c1b0822d138e243c4478b990d362704390830d0da22ebc4df89bb02e218941418b9d035e19342b3876d0ed2115438083af02da01e2021c381138603ec1af82670d46280c35386b3174a0c344de89a7035e09b4532804d008625ac49c836f0239099e1af8381121e223c1958267147a270418686cd08c2116c136819b02ee0f8409280791562076a51ec0fb138e1c8c51e8a63134e2eb625f8bb084cf0cac1af80fb0702271c469890f111e26f45d689c1061a118422d819b02ee0f7c1f0807904ce269c5cb86250c5e26ec2fa89b884cf1b441368267009a08ac00b8108975b197c4e38723147a298c56689a6947b1c8c469888f0f1e18643178a3d1371298e1958381138e223c081804d0f1e18944dd81d70ba211745dc813686570d7c07d8381138e243c19589c1061a1e7c4dd86250f1e2e5c39089a70da209b45d6804d033611540ed816d075d0cae1af80fb0702271c469888f0e460cac4de878f0c32189431789bb13722ec425a84bf134e298c51ecbc1147a26fa5e0c8d3121e2f044df4a638ba2298a5e0c10901860ed42f882870a1e0262531c6cf0206013413584f3042a298a5d8cbb10d310cae4e387230702197c3c7862513761e7455689c50b761ba43bb86790efa07ec19587d712d52efe2408bbd8ace13ba5ddc3b70ef92ee61ef83e301ed2ede32f89bd137e12745dac50d08fd2ece2cd89b897631dc42e24baf8f3e162c3b64bad921e223c23084590f360edc1f183e1138a1df403c86e70b0e1da25d3c90f111e18945d389bb175707543cf858b17532afc3b74a6587020f7c5324a3d82ae041c1da8a3d0be12e9e487888f0c4a18bc4dd89b90f3e11741f183e10bea01e25d2c90f111e1a8c50186a70d6a1acc4de8953134e0c3422c83e307c22afc5d1c0791743129c3434b9f845a03ec1b04b9d88c211643cd83b70efe27120b8c3b5075a05c42964abf8e262afa5cdc2f5010a1f344054b998cbe1c8c34d4b97897e171a5cacb730efd2e4e31c87929723255c4ed89e1130a0bcc208843c971f10b451f4b8d8c22183c03c4b8b8c16183403c4b8980ea01dc1ff4b878d4e1a725c2c34b068e05ec07a4b8393120efc4ce4a43948600bc3454ae38cbe2b8a5bfc2150d112a8e01f8aa290b300ac01785b88f9b218c3e647c388f614523d4c86310b109ce03585fd121e164c2fb8917124e246c459809b0d4e197c5bf85d5021609cc2d5869914aa1a742e285c1059202bc3138b5c84e712d403585fd0bee245c5bf85d30baa246c4878593015602945c189070b52120424884f10b5624bc063891b0986131408580a7014a18942e186470c9203ec05781b7037a04b413983850da909ce267865f1166026c437873f0da215e447d8843108a218c43287a90f9a1f0c3ed8009010a019406c822f04020c6413981f0970701ac2fe85f7122e2dfc2ea890f0b26029c052892f0c4a170c07d85ab018e0e0c0964b81862e0cda5bfc90f125e164c31285a909022d442e04b7d845a1a725bdc2f30ea12d4605580a5096a12fc5a84b798d4a19da5bbc6fd123d2dd63ba85aa96e705a43244b718702118a5b2c7210dbd2cbe24785b0964b0e3422c4545837e193a035c6430156029c033806b1226151459286130c2a2d9432e4b2592262cbc3038917164a248c5b0892e96cf02ac05288b7011613d427b849b09992c965928b67165d2d963c28b64964b2cbc3038917122624bc30f878f015602a45924b2f922624ac597892e96df1c8c34c4b6d808a136a5b5c7210f212cbe5a08b2e96d3166c5754b678f0a244c5b2c92f165f18bc2cd8b2e96c7187c5994b618e462d525afc4bf0aea13625acc6cb15692d5630f878e969710443c8454592261514317892e94931b2c3b747d18fa202123e7c4bf0b8915162a289130b36195c459809b10de24bc2ef85e10f1e1e4c2e085c3059615340c8846f010a1f3c43287c3107a2d54487860712562d2c3bd877f124605945244b558b52146c27d45459226245c5ac892f02162d542cd861b152606443c782cb1166026c2ef85e10b82151405b8b5d810a1f4c42d87e302012c963908b250ed52d665ac892e96b71b3447d4b59922e23dc549861f0f1e0b2c2cd88b30136192432381b5153a02143e78865107a177c2e0851916af11bc27d4b558c3e2d4e2cd85c2962b00640ac8b1496a313bc4854b4f81f6171a5a6c3c50efd) (ReplayFast.packedGroup 6 0x243446889b91272081c2cd85c106761ddc2a680c90cc2306245ccaf3117223d449e8c211275309660989fd13d622b4478892d12c626444e389d512f6081c2cd836d062e16a43bb8491091216ac19b85e10cc602c40b183c1144511d623a89c313ba257c474892513ce27444c6897711ce307c4d04c238fda070260fc8e7040e1e4c20c8417183e0dac610c5950c8e192454e87c70fe207040b085e0983f19240d7845d076e2e0223ac475130a26044628901130616545aa85ab0bc2177c2e187930c8e19240b380b11837062c0a1853d05961f9c508447588ea306c4ab895912a6252c4aa83170b3622f443c88f90f26106420b8c1d8eee16ac2f085df0cc2198c32380b10a7a284a60dc36d12d625bc4b6859516aa17843c9813f082e146223acc150f261e3c20c84170a320c5c52d847512b2254c47c88bd12aa166c2e085df0b861ddc2a685a90b5611a40578c198cc6284a28cc96b12de230447e896d0b2a17042d586490bc2170c2a681670162043450887db01b111d63c9841708321e3c18b8c1911ba24644eb89cb0b3617043bb85df0a9a191c23a85191422205427d4c19862e1b041038337076e117422d81af05ca0934116836101f630645a989b8983319244e485950b85305660a8c17982e0dcc1b4894a982f253c1b68966982b1e4c2088995129e259c4cd89970b260c5c1038337072a1782473c3b911cd304e60986250c5e2722609c9e10c362752608c27d0dc1303e2aa855f09e930361448170981722944ee88e9124a27d44a286490c8e06ec0da8c098ae615b45184c0781e20fcc1a44c0586ee01141294c0393d61b044b14c01957e01e4255868c97ff0a245e486de97fb2f2436e4bfb812e156c37288e305152fb65f689ec97f3158c39d8bf7812619025fac02d00560d2a5f9c091011a19025f8c7550eb21b725f7c1a90211014e052805297db1ba44f14beb914e249c03c4be982fa16e2479c6430bf623ca5f3c2a50dbd23be00b88ee973b2d343bd86e912e12b7601e803f06c12ab636f8a7f8d1a236e0fa88da94a3081c52848f38bd217fc471807891df03a4475c34b06920acc11348e7862e0d94103833691c71b7415586e491bf06fc1b8844291b70a9c11248d7840a292a469c79d15b9233e3528aac91971a9c530401d91460072463c88f118d230e44388c2917f22ac45f48bb912e22ea45bc8a7116d22d645788b490d3227c434486591162192431c87f10c5218643b886090b7226c42d485190f62142426c883109920f6449883c90e7108453f483190e620c2413c871104d00ee014803a806321ac0184819803e206204cc02d1739014e0148052809f00a4027405180520142024c09d0091011e04e804680970274025404980660122023c033008d012e019804a802b005404c401380260262008c01101310076473801c918f234c00e48c39196007245fc8ef003922ee46d801c916f23ac00e48b591e60072434c8e300392196467801c90c7230c00e48619176007242dc8df0039214645f801c909b231c00e483d91ae0072418c8b70039209e45a801c811f023c00e408d811a0072020c041003900fe01f801c807700ec00e40318062007240cc86900390246048801c807b00f400e406590620192004c8310011021642680848fe721343f947c790b61f1a3dbc85b0f6d1ece42d87b28fa721843e947b190c21ec23fcc8610ff11f8643087e08fbb21843ee47bf90c21efa40bc86510a12056432883c900b219440247f790ca1fda3edc8650fb51f5643187d49027218c413480390c6200a190c81706411f5640983208fa7205419047cb90320c82042c7d501091f1e3e9808480cb1f2c03247c58f8a01923dbc7c700c900263db80088f671ecc00447b18f620022571c6a915c52b463cd8ad0970f197c5c34b0186ce2c025c7c041171d2cee3558b3a85f3028417c42f781420bda17dc0a105f5070604f81c08387027c0e140db8046036a06ec02301b90bd605082f4841f0094107420b804a082a106c0250419040601a8100846b00dc11a4495804e1252249c0270925125e01384968aef028c2bb404980420122023c021008d15ee051857a8af3028c2bc404b8042012a06cc02301b12e761538b9c95b300bc56c4ad7805e2b5a266c0410999132602084c88997010426540538076014a2c8c0ab0b211636055858c8b1f02ac2c740f3805603ca07ac02b01e903de01580f6862302a4188430f81520c3a18ac0a90629076605381d8809f00ec0274051807601420edc0a703b528fe0208a3e821300f408444ad805e12b207cc02b01f10c4e054831283bb029c0ee423d807e08f2258c02f096112be01784ae896700bc259422b805a08aa113c02d044d08a60168228844b00b4112416d814e05b25d1c02b17451f0e29487c2880700bc2014be5837e0d9c21f4be382fe185c03b840897c3013409a4bdf8a1e1b8a5eec1d508c52f6e37f878a97b31d9c2ab876e808710840214bd7809a13d25eac50f0ac92e6e3158b9a97a7013409b4bd1893a11fa5e7c4a70d1d2f3638386dd0a521a1a5e5c1a5075d2f26380870300f12f1e50d878a978b0a0c1d647cd8f9a02125e1c5350d192f0626e84df08ce125a5dec3d70efd2ee63158792976f03441eb83388f93019442687c8976318bc2cd85c097571dc433b45338ece14cc3b64ba983aa))) (q (ReplayFast.packedGroup 6 0xd944d08927114e2b2e3018acb143627ba64ac48f0b592fae18b85db192a10c46478cb117d6323419d80d5196e32ac6568cbb0832105c3128c9b993607043244cbb862e0cec06a80cf1862323452c87910f2618ac3148cbb193e1f3450887bb0fda202c3e087e70382051432783a30ade15cc0f4804905f2092a65dc2c3058a0b2412583a3049a051436487e919731efc0244cb7862e29643608cb5183200cc01b824e996b0274050825297d72a4c2058419082e249c45386250f1e2fac3948ad113e92fae658892511d21f344928927114e229418b8c8d18622e0419d87c1076e035428b89450706117422d81d117d60ac456546c3891e1b0c2d48771149932ce16182c9049932c62ed8025040e07f41018c8d195632b4657cca119521e3420c8417157a327a656c86b11662b5446e4ca98f2618a43158791191a07f40128317195132ae438809b15aa246264ec5db193932a651a8ca50b2e16a4653c46d0eed32963d987b10fd61f440a282c50745328e3e687c1092216c2650cc8d0f1e1e443158629082e327e3e687d10f82121c51a87b0992b189464a4c19862e081c3608c6f1831327664683170f160edc1ce839b152e28d62cc8a34890f165c24385a8992f12043464c95862e1e4c20c84170822241c48288c9191a192464d81c1192a325a64dc7ed0f9a326654e8646992f1e2c1db8ae4992b180c4438a1b1339324e14086de991f21ec47d8c8e99230ee40db843e991f30944ad4c8d862e0f0c630c0d70671313623a8c4d18c227fa645c015002200fa630c62518c13226022825098c325844fd8c6113d21ad44e2896106da1e4c20b84190f1e31c42ed8c3d125223b418b88ab19120cdc19c81fd1916323455e8a10991b1f9c4028275074202c40a24c8b8f26105c20c892911da058c0b383a10c9609d454e8805142132263c9841708320edc1e18c8891571c8449588ab13e2236c37286df0a121c242ff807899131e4c2058abd134622a449488ed14221f3451787ed13e2321434686e70dfa19244fb81af0ae6117c1728750990b32144e24c878e121a32642c481095219244da81c10ade320e02284de98c327ec1b6878f18e222a43608c7d07863182626cc4d190317f44e34c4d8bfa313263fc6eb0ae61d2a631c2070cbe2cec3978c62989b254c3128c4c98fb081c5c04c7b840e19fa63cc72313ed2a5e1628a96989b223c4878c4d137a2b5463bcc6713293136447890f11ce26544df8c258c02180c612413f8b2a16a42f085df0f261e3c09f851b0a92313263ac72313b531ce24085ac98e30db4618c317186131be19d85a78ee2169c33d4c6d8b2a2ba2635c5970b321eaa634c5a30f61319e208879298cb081c32f8b3b157a318e33d8a110a4628ba630c2070cbe2cec391867b0a4630cc62fc6f900ca215a62ec6c91359316e2d0877698b308c41178a1298af1f344194c558ade191a629c4810d161a1c15a822498a31c3c3b24c4985e610f2618c3c1184f080c19b4c1f983e2e32610c9ed0aea26ba60fc71b0f160acc154868d0dbe1b8c251855d15b511d66098475186230844e289d313be25e4476892913fe164c60f4c218cd2304c61089e1115a23c44e38c2712f5307e2d585e10f26035409f8c1e9843304c610896f12da2d544b98721189130866288c210f1e1c8462489d898a31e3c3908c49139930862cd87930f1e106420b84110e4231244df88e1123a2ba46104c498e0a1b743c5852b02fe184a622c7b30fc530c623a8c131862274c4bc89ff187f166c18b8c37988a1dda618cc3f182630c44fe89d50b36170461b8af903f627cc38284bf0d1a12a44db4c31982630c4622c78f0ee230d634985c098630c5c3bb859b1126244c3c98411188911d6609839108ea30c44f48c3513d5311e174874e986b226c48d87930822266c61789e298630e4423a8c131862274c4ef897912c227fc2cd8c34986330c461fc97b187e25ba618cc311892311a627c419189b105c5184c49862e166c3bb4c319862304c6268c49188f224c4aa8913188d31364b188e7186d312662488fb10f6256c6178c3d129d30d610388e71869312e4538927185e27ba624c8e7040e1dc461ac7930b8230d42e14c4791ce31164cb8c43985e2732620c0db0f661f7a618c897122e30c44ab4c3f91fe21fc4b98c2f12ce30f62088a92987705045114c398fba1f1261ac191186600e420b878f0a9a1f1c3f885e10c9204ec61a4c37915e24bc4f98c2f134930d61ca81c106d62e02619c0a3013e1932618c8e713322764617c6110c1e309650d8a6b0f1511d623a840b184930b648980150022004c41e4c27862e164c3bb85c1184e191a615c495001220e2613c4710b5616a406784d10a3e309a612cc130f263092614c3170eed05860c280b702c2050a613c4951066199c3d54c1f882e10446104c1d882e2d7260dc7b70fe1306618b877706762e04330866301ae033c1e087ab0f82305624885a89173197c3bb45198c3626e223acc13184a11d44e189dd12be279c4e88977131a239c4d08317040e24944748c1f06c60e0c59a894488eb30946098475130a2604462890112ca260c2ca8b55163217842ef85c30f26191c06b80cf183511d66128c13182a10c423a836307061e4c3c78419082e146418b8a5b1172255c4ac895311f222f44aa859b183922e63c788b9137a) (q (ReplayFast.packedGroup 6 0x11c601989ff187e00cc4f0896313fa27fc1258c1b0f3626942d288f1115a2c9c2fe89d507720db418b859b0eee2be419c8c0b0b8207f466484711881347e25b8d0e9a2f06f43244c1b806627fc61f803304961e9c4ff8d17183534766648c40983700cc4fc843113c217f44ea88af125e24b4456859b1816306c2e14d1b862e34662cd88b89a2f00cc4f0896313f227f41b68c711a2e22b44968afd062e191c2b6857300ca21042cd85c10eee177c23884fa9a2f27fc68ac5fd13a9330e160825084eb330c0e141ef83de09d23d7ca990f2207f40c782c50f5d344e1b58ae49a2312a42dc4d0f8b3a1702604c0a31811343642a86f69a1704cc09a817503b9342625a8d078b261702680c4a919f31b2c67bc6fd0d0d326e3d68cea80672d340194c858d1a236c3714c6591b61a22611c0d71631306e5c6829117cb19243238185038215cc60d48ab88220ee45f24033806622ac4ef8c23182617f44ef4c3f8bfa304a611cd010495302e09d85e09157092c31287930f1e104467b862518162584455836d125223b461148ab9816092c3d08625006622ac61f89d2915725841b68afd0b4a31c4454892911da1e4c208841708321e3c35a8abd18ca33ac3e389f113d228bc3f886fd190a22ac3464c0b8c4a1e3c3c984110496302c67c4c238f26104420b84191846326a681c1c119871f1c3f84cb19866326a61bc0fd0f5a16743bb84710b81302e3128793082200cc18b824b0bfa32c46058c371a05302e1b68cc314b631c46198c0a9a0b13e436e4cb18f2610441258cb1187e340e4cb879b139d30de2cd8c3699630db457e8a5b18e21e4c6618c33082e106465840f382de03040794c238f26104420b8419062e308a67ec74b0e9e0a7417a4033849600cc4ef89dd19fa34063c9878f082226643cd8c7499fb33f41254a97862e0ce41ce839b019e063c54b4cfd92ae26ec48a889511b20c5c6778c71146a33f44cc879b13b6299c48a889511b218dc67fc417083211d42c986670eed33f651a8c7119de0c5c20883b915f21e4454c839b073a07f4162818f08e9302e3c9841708321e3c39487c70fe2104418b8c0b1847308c1e1833899e72cfc4ae4c0b838230243264033862e092c67986250f26106420b84110066258447c8879117a257c4a9894f06de03543cd895d191a0ce432383c1181100ce3c98411082e10641b58033138a223448688d113862654638879b13822bf4658403386d61e4c2088417083200cc4fd89a10f3630c40858c0a99f707f419d403399e22e440194ca18e0a1a3257ec31707862bf2019c0d506d60c5c6388a5b067607f465080350066046a679c24b19e6258431287930f1e104467cc94f0f361c8c4ae4cf3849618943c9878f082233cc4e289950f363362679cc330f1e1e4c2088cf319ef27ec4d0879b19eb1c8c4fa4cf38f26104420b841906da31c46778a5b1936192432388ed119207043cd87ef11ca15cc5174cf18146027c3274cef86da3232676c2750745311e3958c4699d7106420b8a1099d315ac25d84dc996f1bd446b424b996e092c673c97b11fa230443e896f0c4a33965ca8ce38f26105c20c877f0ef6191c5c883c70a4228c2670c5270b19337e0df843e99bb23fc00880150026218a611cc33172219243e681671845336e0bc813699b31c8c4e04cd789f6210403288b10011062e0c580b7028933560c881870239334e0ca86231421334632f86ab0cf5333e3f38144999b004c4284ccb802622da61ccc3901b50a560f1829504e902ee2e385c101760402664c0af0b3e170a663ca2f17222842010c0230042016c08d4cc589521a3a661c039006a171a660c1fd144532fe2cf80b70b8532f63f581449977061c3244cb7969a092a547c637151d32662a685c0992318dc55e4b918c52326223ac7cd19222842125c47504962e444bd4cb19812191a657c491146132a63918974994b034c08f4ad395a61e2a5c8c96f17222a4a066c7cd1422323c2d585a9092212243e080cd0f592e464bc84111722259a650c7cd1422327464785aa993b034c0658c918f82121c3d64c4d902a28425c8c8ff10fe30944b944c18c4a2c8a125c4750496277c26085fd137513064ab89e1098226642088365077231f44eb891511b20e443c88793189a1c3c5c84c4d8a9e0ee464e8189087d31162a785930c721ddc33186611949130648b8897184a2762125c475189a13044b089ff049631144a34c8f8b2e16643d64c4581aa0dac454892911da0c5c2ed8c8d18620cec0fe8cae83ef07dc145424b92c2092c1b689fa983b106460e424b92c2176c4fd892911da092c4d1841119522be2125c10b115224a44768431188a2e044548929186210c4476810b188a32ec20b8419191a326c31487cd0f821eec64f838308160c5c1db85930eee116c0f682e5049616a42458048988b30c464681fd1952328420c84170f1a326a260cc4d098211d25f5c0d7019e1f043e287ab0f7e08bc024824e89832fac4b189fd125e24b447888ad115e0c5c2ed836d1832323461889eb15aa26941dc8af9067207f40678c8f098232440a2839c89830db418b892f115e24b447888ad183227ac56a89a507720ce406a80cf15f207f46188c8d081a103c64f86230b26170c2e0810109823112647c7e90fd61ec424387b697d72fac658895f191e305a658cbeb06da) (ReplayFast.packedGroup 6 0x232449b85d11326164c25f8c91183a171209fc36d062e0edc19c80cf19de0cdc0fe8a5918e2105c20c83f70bee01ac5c5886b10e2224c09f863308e93546051809d09be2422655c4110c0e182c2fb806b111e29ac4ca43f98822102c1fc89fb1aa20db46388afd15be2bcc4e24adf915224a447685cb136a1b2402284bf09ba136c54e8d5687f310441fc840694d31bfc4f743f987f210446ac8799081619642fb860d00d629a44438bc7133929a62fb806b0f32117c1858b8b14d2226a1fcc79908220fe4443890715be26521fcc7990816181c32c85f700d6223c22f830b17150b16208814504960fe416289fb080f26843cc8927114e09d44f742c58822102c18b839106da0b141db8ae51956268c4a3879f03ae0e0c23082af02fe101a655c36d076e31f42088d5b0f32190c4cd889b1955356e3cc8643062e0db41db8ae508220e44387860b0bee05fc6ad83ff05520acc4ce8c870dc61b7c2ae8adb88f62b6a6adca6b005200ac43b81d7070604da162c41108160b145798d50858b0b146acc36d062e081c360833b0b4e22e2162c7990c86104453482c5133530de2ca85e087f310440a283f9114e249c4fd89c315c226821fcc14504960fe461b89c50f3210444ca888f121e09d44df4c378c0e17cc31789d287f310440a283f910e2026c494890d15c224121fcc36d0822102c0a2824b1ab231f461b89c5121e223c4ca89bd0e1e0fe43cc8b8b0616117c32d8b390ed530de208840b028a092c1c88d5b0c0e268c3cf8c37128e075c1c18461055e18242034c3786da22a44768317066e1e3c0fe85f3186e274a6adc41108160c5c6ad8d5f1ac6181c6a8c9a3128e1e7c6a84d6386da0c5c19b878f03fa30dc6a64d6186161daa61bc59b0b86170461b854d19d5357e1b68a589ab723b430388d09ab30e546ac859b0bc135666a68d591389353630385f313a50a5614a839a9a1b1c8c6124cff8dd21d2a0a2cb4d028933b63e48d0c988b1b643444c4389c611e425742c5913609d44f14145828a2574162894f1457104453342c5828a2584125895b0f3a21ec47d82758c1a356a0f6c481018e16b20a2c24b058a07b413a824b145633b41258b3f028a18bc2fb89d0984b028c050874e94fb105c69d49138e3229f20a2cd4d028a0db43638d5d0c5e31c418b8a5910d6226c449820718fa17f419d83c3111e33fc0678c450f2105166a6862f122605146218c250bee27326aeccb5040e2462612c62f122630926a8c1d707061172612cd51184a355610386c2984b30944e54d51984a26e2621c5fd18850516317836d062e233448489a9135a17f410389a7067603540a24d4d8c5e3534489c5f71225353668989cd113e2b526a5c48b09b1344e6a68c7b8e0a00b4017868c8c87190c63d4acb8c0e223a515c9f71aa226c43d78aea83db092c0f682c599720b144fb8d4b134507b613a824b1a2635540f689fb124e229c3178acb13a107b612581ed1456092a6adcbc719570fdc5c54c7b814e02ac32e4a2b86da0c5c52c86c7099e18bc6ad85930eee32ac1038c7b0cc2198c65a8a2b195b00e401a85c4995718bc5798cab028a32b446a4cab995624420a2c62f0c6e18e41b68c71062e29643638cff0f221cac0a24d5b8c0e35662fb89b89aaf147c6274d559aa227da6a9c253049e0afc17c4d518c5e17dc4e74d13967e344a618c065109128ae18b8c31191a0cec51587c098f712443758c7a9a9b295c1fcc3f911a5344e4fb83170f1e1ebc2e086930eed1ebe2c9859b138217f44e742c5997235243d78c31058a344c6a64d4f891616a26a6c62f0bee265a3d7ccb9062e27d44728921133e10441dc8c310f5e2be26a4cb3f1a91352e2088d129a93319c4cf4ced93f633b46a04d478a46320a6a0cb3f13ed09d61258d411a8e09d43d14cb986da0d944d0427584ea352453341458fa232e40a24d49882226841b68c71058b10444648905110a18bc67f82c5132d1ebe1ce87af0735344e1dc8c48858b17f44ca4275862e19144fa88e51242267c1b684110772344c19c839d07362a643c8843f02ce063c16282749a27267c1dc83171a26181c4e04d478f3a27ec676c9f703db351c5334145942220143f38c7106da0c5c2c98c8d152e1ddc58c8317066a033c127814503da33b26a3cc7106da22a449488ed0c5e274c6a28cff8c6e0c5c6468a3519fd35162f989c49a831e4c208878f1a82350e391899e9a831e3c3ce8c789a7f12fc69ec6990ee2170269dc72b0f2134e66968d379a661f0469ac6ef0ef534ce1e4877e9a6320dc3e24d2f972a31543e04d2d878e339e378877c8497092c2388ce69a570b0c16482509a530a843be424b88e2092c4bc4d278dda1d32692c667045e1a6a632cc650dbd306e23d8529095d092e238897b1836092a691c96f1a4318944bd4c1b92de1894549878f0822259c3cd8ca888e32d342384c19897e1362238c03312c624b447888ad13fa0db423889c7183630644f54c978c8e06243274c1b806627fc4fe84710496325c3cd870f134a2be40fd89f317872f0c60d4c97806627fc23889e112c627f44e38cef18e20c5c125878512c627e43638669125a22b44f985930eee16a423684810d1a236c36f872118821f143e4883710aa125437d8b10988315cc291874a987f07ec64b4c1b8d1a1a243aa86cb141e12b2605c5950b51)))) (q (q (ReplayFast.packedGroup 6 0x3ec25a886506c213c411e876304dd01c6006800b001e2fd44318487024e223c03887650aa221dc2898e1f8bee225a6eecc7b1136003c006800b116e197c3538487005e00a434c84b5097e2194278858b1626225a6ccc62f0b8521fe54e857a890f00ac016887f080e1a8c63d889b024e223c443886b003e36644518ddd10f61b44445848f0cbe19dc52682a1040216c406780d501ae387c290848709be1eac710c7bb008d387e438886b003e28bc3e087bd0f56011c25c84da9bbb1a8c63d889b10e221ac00f82071aaa2cec66884910912386418d83190f561ec45f5833d07960f343e24beb98f6226c2448491040e21c4435801f01aa37745f5829d04a5386663d889b040e21c4435801f0676309c06a8bea9aab31ec6aa889a9b3331ec39f86d50e7e003c00586a3024e223c63d806f005e00a401686d31b32386c07d835f04ca0b9418988af012e024c39184c1099a04243a788970ace17442774d998e7e31ec44d806f005200b47038e1904c921de01580290c4a2bcc26086491b3221da093c00f001600344438127117e0034005800f17ea2b9c4314e15882a28c2093c607024d38363178792824f003c005800d116e049c4308bf510c6221c44b8ae7117e17f441e8dc58c362c9a63ec59b0c36170a093c00d0016003c5fa88630b4a221c036802b0052049c09b813303360774565cacb114f2b9c45f412798f6226c32f86a7001a002c0078bf510c6221c203887110d600ac014801f0b9a173c44b888b097e2e1c34c822d0592049c09680fb18fa2e5c2e2861b0c4e188c2cf883d0fa217f43d888bf079e37ea093c06d024e07740ce8360880f003c006800b06c622dc5fa8863080e0da44434407801e003400588a7118e22dc1b18bf510c60dbc43b836d10f631ec44d8029005a1a9c32f84070b9e3714445830d16fb12fc5be8264880f002c007800d114e231c45b836317ea218c1b6887b06de21dc2038897005600a409b81af1c3a19226e2c00f001a002c45b8c7b1136197c3538029005a173c44586d3097e2df413544078b9a101a453c8a706c600ac0168e0d1b8a385270ec625115d386e63d889b06c238661168aa7115d38561b1800d0016003c016802b068a218c70a8e178eea0ca42d54dc5801e00340058dc510c62ca445f83e511060c5c70acc7b1136384e32f8e118b261dda6e2c3b7001e00340058dc51c1f1dfc45f4e0d910e0da443fc34b10fd382e2b186dc9c13061c0c487929c0f0b4c1894e058706075c22c4e0386361dda5c0c3b707ca2e044414e0186f60d2a6ffc78f032a2ada63dc02f001e0034005802d10d231ec3468b41117d37f61be834a9bf30b1c6fc4dfb83d6078419b4df9857e10f26fbc64f0a8215e26fac4bf0af137ce1f5834c8a9b21c4435801f0d3a1a6c2a68a11145e124466881ff191e16a26f8c2f31bdf15d43a74c278796309a6f6c3cb066e37ae14c843c9bd30f340de843e9bcf0a1c1da4de585ae1b7a6f1c28d076533061018cc098c30f3463044bb8c6e12ec2e04de18f5a32aa3c1c6e90f05377e54e85769bbb20cc3dd804901aa124a6edc79b0f153766379877a9baf02c40a14dd587aa339a203c38d080d374e2f0840b1ba304e41d74dcf87b637363db88249b971e6c5044407805600a42034445869611141a64cbb8c4e32ea1ecc7b7104a0f626e4c04b0235371e1f283ac9b8b00ac01683f50699370e1ef83ac9b830b541884bb988322ee2572c36f15c936fe2ca85aa9b7b147c58e4dbb9b6e10fc6dcc167163136de0b58b189b6b1d3c21c864e9b671ca4314878e9b6308046474a8d8c6e2a326d7c3c50ef936b611d842706c136ae1048da987960cda6cecb910f1e1e4c438886b003e1e341658b951b3a19226d3c2870dbd36966d1877a8cdf19bc2d64da38eee19ac2d44da1867619d42d84d9f8376193a6cec1871461365e014802d1b2d366e36082070cf1366607d81af0259365e186826e9b2b31ac3fa820a9b27198433187aa9b2301bc014802d04d609bc16883129b1f0bcc1264d8d8e461d323a4c74904a5362e09b8133033607726c4c6ff0db9361e34e80ff18b1361606b8d83892212245114d818dea0f443c14d7f8e121c1c03c4d7d81de0d226bdc4c3098a284a6bcc3fb07fa01e2527c78b07f60ff4527467d8f161a240bf867c9aef102c1d74d7581aa16b26b9c58b09e935c623c84cc9adf0ebc15483b49adb08843444d6b85e61b1c3a74d6987a606e42214d678ee60cda6b2c2210e121c1c1a3834b02f601e26b1c9170026004445d4a21840228826afc3d51ab71bd43be4d598cc60c643bb44d18cbe1a9439184d10d31355e01c8d5889a31c8c3c7854b09a200e43c88d57032a1a9432f86e9184a1d2c3e688430cee152c28f86250aed35665178caa89a31c8c352865f0dd21d2c26886769aaf0b1c5534cef87121f5a655c54b193706545084c7d8b3a12dc2e24c1d81920c6c19c4a858b7205fc5424a47980e291a56fc6cf009a13ca449c013002a00f2203c1d7026d0fe63198abc858b0db463e413f969a10440a2831704960b141fc83b7027e23b449488a9134627ec1b68337067207f40638407138a2b9406789470ba2075c1c18053136a04b42c980fb1646171431b84b71935101e638836d0b9a251c57e8ade827f1044203836d062e0edc19c8cab019e0354208813f120a) (q (ReplayFast.packedGroup 6 0x181c4534029801e00340058851024e221c63d889b005e00a41228897005616942c9807110c217540df88a310ca00b42e082670c9900b61228e1d112d00ae005800f001a231c122889710a2049c443806d080e31ec44d8871003e216441e85fd117e00ac085837f10c6081c59d83cf0de61bd419e8337177a0c6c61c402b801e00340058851110e01b4203887110d600ac0168861071e06fc327834d164e2a042a083b70c4a189c46f843f05ce2abc20f4859801e00340058897110e166c30d8aeb10ca21642e78b2710c109160938887001e00340058245107a21ec463889f1596218a44fc00f001a002c015802d069a0edc3038e0e90f731ec44d859b001e003400588510d56049c443865f080e01c4430887b03fe22dc52a854d113e2e1c34d8b1918f6226c355887110d6007c0658d7b05ce0b2c12881170881227e63d889b03fe0814438886b003e08c41218a110f9a3274528487b98f6226c007800d0016214466884890d56197c03888610b36049c443840714aa227c43d8b18913f31ec44d854d0b36003c006800b10a21aac32f8a5510e221ac00f8c5901fa121c457454d81fe153243dc0d3049e09340878caf0a9b18c4591407198f6226c007800d001621443558127110e197c036840700e1091663d889b001e003400588510d56049c443865f00da101c2f9888f048a01c61bf88b710c6366c103889f19a22934038424598f6226c2ed800f001a002c42886ab0cbe101c43088b717ea091434d854d1b2e21ec0ff824f021e2c622a6cc7b1136101c0938887001e003400588510d5622dc2ed8861048a364432f869b17ea164c52a8b231a6235540dc854d1b2f1cbc4574d9185da08141264d5598f6226c007800d001621443558127110e101c438886b003e046406980cb195e110412682cb03fe35ea657cc7b113621c4435801f05da0b9c6578b1c9a6318e4457424597ea003c006800b10a2049c4438407046208bc43d8b231a6206cc0ca811d048a1102698c231045e21c4435801f1af6032c58c487b90e221ac00f887a97eb164c63d889b001e003400588510d56197c52a887110d6007c2e28b8701fe03f41188c591422122423b881517d719dc5c0c51d09f9294663d889b0b2616b424486ab0cbe21c4435801f0236047c07f80fd037231641278251040a0b9c2a648a38d5612fc2478b6c80e3148c2448beb00e2386244fcc7b1136081c59d8cd1067a0cec1518883879a220a445c3d30efd220e63d889b10e2007c291848900e21f023b1c6350f25049e4578c7b1136003c006800b00da0dec431838310c221c4435801f0ec61e4c3c782cb024e20f42cd84871ab2170443dc0ff01fa35ea093cc7b1136003c006800b00da22dc218837b10c60e0c430838110a2081c32f84071b3632443b18cd10a4621c400f812710f603fc7048b970b8e2c8c08c84c3092603446984763801e0034005806d06f6101c1c0838310c210c431b862f0c7220f4093cc7b1136003c006800b116e197c43188511b36081c353887110d6049c43d87630d361e441188ab68ec71c8c3b1487b98f6226c007800d00160a8c6af833d117e03546aa476390e221ac3978a11102e31ec44d820719a2148c00f8c630df216f61eb80d10679049e007800d001622dc63d889b0d4e2144431887110d6007c09f8afd18e2318c3c8406d98f6226c007800d001601b45fa88af10c6197c093840b0842220c18b87930eee164c2de8763118d049e007800b001a31ec44d8bf510c622bc036812710f6228c3cd879f117e225c3128d5f1bb2367243dc127001e002c0068c7b113622bc03684d10e46386c45f80fb0f3a3774609878e824f003c005800d116e2fd443188af00da101c44588bf113e21ec093801d0e46386c07d84870f1e20f43128e1e913f31ec44d820716761b9c5c0878a9117003c005800d18f6226c45b8bf510c622bc03684d11146049c4288b3b14a21b9c07d889f06c1049e63d889b005200b46cb830d1116099425f812694a322bc007800b001a22dc6488bf510c601b4218840714a231ec44d84d11b212946006800b001e2fd44318c7b1136101c52888af00da10c4438886b0462379434b8dff0f213796457887110d6007c2e285c70b3a18e42cf8c589bbb17f43ce888f0982225a44fc00d1832227a6cbc6d11b2d3666268801c9833306411e4d9198f6226c3608871003e081c6ec8d5f177a09343e4881105f20b0c16087909aab17f44634c1985be379243bc45d08b21d7c3d04763801e00340058487107a17f45a688be890f166c6cc448585ca1da21a2c4850cc219ea038c86b003e0c6c18c87aa80db003c006800b110e22dc243806d003a36440388850824f08b45c3407198f6226c0178029001e003400588af0e46233c25f8d6b096a2194037c56709e101b6037806d00e22fd41ff812680e301c4093c00d0016003c016802b068a218c24388b718f6226c093888f005e00a43538763112e21dc60c886509ee17445798860983331ec44d8127111e003c006800b116e121c014802d1aaa12fc43d8b87045a09aa43bcc7b1136159c2c5888b091e30623b1c127111e003c006800b115e00b4015834510ee218a038c487001e00340058127111e01bc036802f005200b45fa88af0812164c6ee872110d21bfc36f86dd074a0a1c0388799112e189426085c115d6) (ReplayFast.packedGroup 6 0x1b72321cb7712350446088892e8baf369424a41118b4a044432185d711fe248c2c98e450ca224aa42cc40b16d5194645980ab0152026c43785ab0b521dec373876f0ed61a8c328872110b21dda47fc8f70b263914495892719322a3c2d281110c86175c26786450ef61dfc37782a31b6e1c8c35688fe9bbf326c21f4ce787a2339a64cc0ff0c72170a5b7c6f10efa0a6c3a648ff9166026c4378065145e21245088ddf1b0e1d3a0cbc54f1931051e10d834c8223394c2c988f71c8a24ac04d886f0222248c3cf8907125e16ac06580d30b521dfc3bd8a810a460a8c3db8a2f0fd6051c0cb88b301363244508874988261cbc3c8419781fe18e47048415032d04462c988f71c8a24ac04d886f0b5616a4579877f0ef6034c240852311fe0a8c37386e900ca246c41c868d0d0e07ec11086a311f624bc5b784bf008a171426e81110e912dbe351849508da119c5b74e558c5e2cfa729c5db00d5394637e8b669c9f12044334e4d877e1df2725c3d1087939262a0854f0e95391e32f8af09c8b17dc0354e438d8e2c82720c4bf119d38fe35f8a4c9c7b06d43244e3b853a10f271cc159076538de3ee80d89c6b21bc04d87c5116638d411787b09c6b22cc04d886f0f8a1f043d88803063209dc0f84e3382ce30c661885789c5321142bc4cfb863233ea5b3c4810d0d11f605580a51c6a38cc23e8b5b12162d9c48785930b8212d427a86cb167e248a5adc8b3015602a404d886f097e2bac2e38d3d0ee2167c2ce87210e461cb43c9869d1246247c0c886fd18b22d6c3b4447d923611f413989171c5224aa5b3cb670d9612a44918b510e4634f2719ce331c6b02ac052808b0d461acc266890a9c67189448b80870112022c3178c2d0be6243c2c985f7125618dc31c88b3013621bc2d4848116a216ac3bd877f02d6148c1518a2f142238c6397869f058e1e42717c1910fa138b65cb8e2b8af21932714c6251166026c4378b950ef62c4c6488a930dea1bcc3978cbb146135c63128b268f9719ec3b9833a88fb389c49584d10d4e22cc05580a5013621bc045806b0ef617cc373890f123e164c2d585a90f9612042478721121611f427744cd89ea35c427b447d899a11f436e4e278cd209ca712c0851c47200411a4e1f970e12fc4858aa70da2248a70ec70709421b742b0847e9c37108470c816f143138661bd83489c1f0c343b34dff87d60eb26f2c01901e9378614486e29b2f0d2c1a3817b1b2d37761a38dc987ce0fa403c4d9d86960d1c344868b02f614dc6cbc2b700f1361e1608d3a9aff0ebc1da817f055201e26bccd3d0b82171c39687710b3a167c6c34d658a7205fc03c4c698b4231a26aac31d0eed34c630f8b550b5212442478c370f262e44323818d05962872687c60d15c22a6c66fc3ed0f152c1e3798b06995f0f141ea841b10261f022b5cc550c8e19242b58169146132763cd830d0edd326e3c88a991c120b0c5084c8b8cda359a63dc8f7002600540088860987315cc4384c2f89d22b6260fc2f11461293e2338d0e8017002c5274a478016291a60ec00b1af1224e00588929227002c4894c0d801635fa5e3c00b178d30060058c2e97ff002c6b2467d801619f2542c00b15092b4e0058ad297fb002c6454bf5801630025f9c00b183d2f260058bfe971b002c606408f8016023a5c5c00b17e52e160058bfc91e7002c479408d8016023201ec00b00792b760058adc8123002c048403f801600fa020c00b00812c060058b8c957f002c55f4ae180162e2a0b8c00b02e12b560058bc895a3002c5c2471f80161c7a54dc00b15352b2e0058ae0955f002c56a48d38016234a535c00b14d529460058ad09467002c5194a458016291203cc00b00f114b6005852c9437002c50d4a2182fe05cc1d848af8c5e1e3a453c5cf025d228e1ba8cde911f0a3c15c4883801600fc01e88830f3a22d444788ba913f0a9c145488387ea220c3c5489b82f2076a44bc5411935220e43486ff003a22d439188b5112e220c4614897916a002c4188127117600fc01e888f86f60d84443c40b1525049e00581269107002c4188b4b109a21a4382870d1436220c7068a331079220e00583eb007e00f42058a8902de0d841a6837d044d21ee31c84150f2d21c6312864690d712442448a2090b31dcc059878f0f221a6434d846703d60b1c6f047cb8ef61dfc3c7879102d60a8c2d485230f92215437b8da5065a06543b980b307261a6434d854b03d60b1c04287ca90a32954261840789fa11da13ac65f00da00ac133827485cf17142a585c28057292c46b802a84eb3164508824d053a28ba133c23119661a6a122c0ff0b86062408c41278f3a09d2036c205005707fc511402984020c6419d401f87020d82007c62f18cd00360d08108801731ec44d8407024e221c006800b001e01b4014837d10c622dc1c288610056223c06a80710d4e08fc32f887110d6007c2c98a550b5a12442478489048a080413383cd1b762c040dc8c1d088603fc3d682c11421099e438886b003e1f0451787ab0f7a03f46e4424598f6226c0388a4b067a220c19d40718796082419e402f897e00b62cd861b0b8100ae005800f001a00b441e806d00520e144308127110e00ac6e28896805b003c006800b00da00a41be8863024e221c2fe88a68057003c006800b00da00a41be8863024e221c007800d0016))) (q (ReplayFast.packedGroup 6 0x2d6c48584a9177624ac47f809b12362d6c48586870d961e525ddc09b12362d6c48584a90ef62eec37386a30d0d07b6218806b122e02ac05481ed12561dec373892f0f4a2c4c39087230ed6248a0f6c09b12362d6c48581ed0d9623fc3cac923086201ac48b892f1c5e189439183eb0f2a240a0f6c927121e01ac48b8b5b121602ac05380a50b2624bc23e8625098217542e080fb06fe12d427881ed025939c604d891b0d1607b41a54e698136246c3bd86e71ca72d9c58e4e35802e086c5684e2f80d61e9c3c54aff836e2bfa6edc8ff0d112df61fa8dda96b724bc493809b12361acc5be8b5a9c4f38242b54e1f8c3e191a064c0c9067537d6022837104a5373646d83ac9b23026c48d868711ff247c459c09b12361b9c38288b28c87026c32148b38ef624aa437c01902b501a60458089010e337451a877b12562bcc58e88f711fe248c49780678902169404d891b00d6245c459806910de21c461c86250aea293c48f84950e0a20cc34680670f56077c11248ff80d62c7424085930b4a026c48d870f0d0e1b2c2e988fe80cf026c48d806b0d0e1a3436782610ba6019a68ec0fb098133e6077838b0695322e1be834698c70e1c1a34bbb80d6245c04d891b125e18945ad8b1312161c8c254892319f2247a04dc09b125d2eae0fa8226968f37341ee4aa1954213ba585c48f03f616c4063834e88e30a2436f4273887e110c16082f6836b2eac2d440d18cc6078433c409b9ce219a404d82731255026e068808b0112021c6fa8cdd168e23ec59d820719a2148c32f8b0b11ee01ac48b88b3013621bc5de8d5f09a235643bb87c100ca0c6c3d5884908ce0d1434c872d18c615e40da862b0c9903460458089010e37d466e8b4711f62cec103892719a2148c58588f706de197c133806b08e21dd4235833706760a8c06880c91c692d1e0458089010e37d466e8d91120e2d1c5dd8b4d12552eee1c080a9014e2df43c9878f08161c8c230879b12452df60358625122d2d1e035891712062e44493808b0112021c6fa8cdd00d6245c58588f706de2d1c4958d5f177a08fc6c889071166026c4378bbb16fa1bcc03287c9145e21244008af5076e322c6748a11036a18ac32687930af2335426b84d50cf61a74100823499d31cbc3c882c71cd92eee4958d91120e1ba45bec77d076e2bd25a3cd91120e0f9457ac0a9014e0e0457a4b0b9616243c0458089010e37d466e806b122e3644312859316462a4c3c78a8f1c260644165831717752c2e0458089010e37d466e892700d6245c33480a9014a01a472985cf121618945a3836306da23ec6748b0b03be198c1158b7c99d3167c5754b0b924e022c04480871bea33745a3836d06c601ac48b8e530c4a173c4858d1f0216364448388b310de1eac3d687bb008e33a468e892b152622cc05480a70136102c6758b0b08b134760458089010e37d466e806b122e026c4378d5f1a5d2d1e0358917011602240438df519ba394c31285cf1216347c68e85a50216389c5a34d1d80d6245c31288b3013621bc3ba831b06322a4c3c78a8f0b861ec41658e2e968f01ac48b8625011602240438df519ba364448386690152029c68e8e1f11f611c41038903066e10845a34d1d811602240438cdd116601a443781fb04560cdc19d81df02d6347270fc927015202941378265045a387a713cd910706241a6adc3c71ab537d66c889071c4e24ac3bf83b706f6364448380a9014e11640358887122d36460358917124e10c47378721123e1c8c4918e690e5e1cb4459809b0c4a11f473e8d910c9a37d408585d9099e15e44218e7f0f9937d603589170c4a249c737872d0e5e1c8c49184310e42247c734847d1cfa36443268df51cff10545494df59166026c3e887b90fc221246fa80ba9b231a9c03589171166026c43781bd037e06dc3e887cd0fc21f0405d8697097e242c36888fb06e6364273ec06b122e22cc04d8649037e06dc47b87d10fc202ec25f890b0b9e243c73dc593182939e614e82a3088539de290864e9ceb0a6c17b4e7386fe0d1a738c6a7124d39be0358b13122d39b632f869a9cd71bb43e04e6980d602ac054876d0ed21bfc3d24e678b9a2d12732c6190f1d398e55282f69cc3166c72fc62f15d52eee459809b156d04463738bba80d7044448785f300d504462c981109cbb1e4c722c1910b85332631c8a10822324bc66489071c8a24ac72f86370c720444491879f015602a4053877b0efe1b9c1db876b10b2117a702c40b0f21044649781111cba33244838e45125622cc054809b10de1dec3bf82a3076e36dc3e087cd14fa240c2108e049cbf3914495892f1cba22cc04d886f1cbe248c546877b0efe1e3c3c985c3054636dc39581911461397e4978cc9120e3914495879f0152029c3bf8aed0f253976722892b1cb71dec72bc52316393326722892b0222395c2e8890b0b26222c6a78593125e332472d88b301362a3c3a487cc9cb7044472b85d1121624bc4938cc91c8a24ac0858645013621bc3dd87ed10861f040e183d11cb20dcc02386b3097e1df426e86f110fd39661e8877d053a110a72bc92f1ca711f44934cc9925e1054664879280cf029c0528067026e04d405f80f6999318e44974c1f85d6307a5bbc6f105e21d325a8c0d90386062466448ff814e02945a88b190b8a031c07d812e8ca3177c3bd84f90dce) (q (ReplayFast.packedGroup 6 0x8741a7441f905e107a61dc13b187531261b98c489dcf019442b86fa9dcb06941da8bcb05520a32771c7e502853b861c183609dbf08ec1b04edd8602099276dc10506c13b6628886dc9daf0e14029812e9dab10841d74ed385a61daa768c011002a22d2652c1b919491fe63fc87c49d9f1444740431384da09ac156831295a32b4407a8073044d3b361bb8045049d3b2e15683109d930b441884d4b9b7a352a763c5930b892cf607583488ebf18943bf8b3d15251d663af875905713b161f983f100f13b0e1f68bc49d830df46cb4ebf92820dd44ce4ebd8f163aee3078c1c873f0e8c1cf831d063e0f241e38a229d73182456a4eb784260d1a759ca7d1d663adc319c7290c661e3a75bc4191d6b34b469b4eb394fa34b43c98a990c6a34de3e68d369d631dcc1cd4285850a004a757c3e307c201e2756c7f103853aae1f783ed00f13aa61f68b009a1f1e646874ea7897e18bc4d44e3b854638ea6f5c29f1bd53a96399873500213a8e35386b512b135964f486c112c1019e0338d649aff019c6bf4d9780ce365a6eec0671bb9343e0338d0e9b3b019c6ce412780ce049a005c0670015291e0338a46983b019c60e491380ce244a606c06718192f1e0338bc69803019c6004d1380ce344a5ffc06717fd19f6033867c950b019c5424ad380ce2b4a5fac06717e92fce0338bf29793019c5e44b8d80ce2e325c2c0671709004e03380128023019c008401580ce0052580c06716012afe0338abe971f019c5c74ae180ce2b820b8c06702e12b560338ad48e3f019c38f4a9b80ce2a6a565c06715952abe0338aae91a7019c4694a6b80ce29aa528c06714a129160338a44809f019c027405180ce014251fc067147d01e603380788a5b019c2964a1b80ce286a750c2a307b13a7e29187c49d3b1a9c1048a4b05460cda74dc65f0d4e19da74cc0670bfe17ec03c4e9786fe3a3e0778e8e9997019c00a8cca9d2b1eb4517831906c93a4e0338b010e393a4603382211ada1a2c29b8d969b93019c6e44e8f80ce35f41a58a471d1b0acc0bf84049d171f6c3f74e898c4a164c5898bbd0c922ba45c887931c120b2c3ca4e8780ce286c36f4a3380ce28ca742c06707da28ca666c067002a33325e5c1ab17953a0e03386050c1201e2740c6e30dba0b6c1454d2785e2349a73ec0670026004400a884c9ce3019c3008603183a2f1a737c17d069139a603384a90d0e1a2c5f48539056a01e2729c01b0a1a0a32717c0670a1217e403c4e1d80320422698cb550b2a1c8c69840c38342030a6edc1fb0571375e0ba81d89b5b1afc24784d89b2305ac5174d7b82a20eca681c2830dbd23ee36888fa99c30f4465bc2f1087932be2b8848d09b132ae0eb865c98cb17942ef818f1bad3166368876e984f0c2c2314c0580ce1d9c1858ae097fb069c0624bfb8aa233825f2c1cf19b92f0e268897496f302f40a1455f8abe02225adc2b30759172631c87930322172257ac4bf0d522aaa551c61b0c8d24be4c38207129924ae03986168187030c0ad489380ce004444949238cbe248a493c65f16f1248e34c86ab0d4a257248fc5970402289248dc5510a4e163a48bc4030be205cc29a8616921705ec204490780ce004c00a8011117d23fe026826e91f7013413648f785be021e033808691670f3c459413f864604fa0a2c23f028900ce19180328e73019c0b780788e6f1cdc04b873891af30cc5f248b387ae32ba09fc23f027d01b6012806c90d70094435489f807235ea44bc323028920c637e8bc2902700dc62c45018a0238723cac09f1a050d961b28c268c871aac46b45538ac62fea23ec6c9180907de3558cb683df028c44b41ed807232aa055c3811b5902a614b81ee814f0b5c0fb40a583ea227a04dc4f30aa613da045c0670026004400a88c2801b030c006408980ce2a8a043c01317f901ae4e284c113fd019e033892e80d3089434640678136246c5ad890b00ce249c36586cf0116022423e40679062022c044808703da33740338369124d019e49388b300d6245c418808b0112021c0f68cdd11fe1e544958b5b014e02944838775062e0c6c054892300d20cf406380d511ee02ac096838511f61b1c1798253049a110c21e80491bf206dc3dd85a91026019c20f40ab80d6245c07d84c1125d02a60358917015602a432187690e422c4c49749078136246c48389230c86394a487c4811639241e0458089010e07b466e88ff066e01a639f8795125620c41db84311c5e1b9c03448ff8136246c0fd8dda906320c449348b3921e23fc63248318136246c5ad890b106223ec367890700d6245c459892b123e248c49789038e462c4a459c08b0112021c0f68cdd169a240c5948af4906320c44598795125531965ad890b01362ad448d48b39062241c48f88b280d307b4034491f815602a4321879b0edd22ce418823f03da026c48d808901161cec48f88b318c920c60458089047e2d6c485809b12361b2c497847d8e76026c48d8b5b121607b423e891f09d222cc55641ed83da026c48d8b5b12161b2c491892f0e4639ba0f6c92703da241c5ad890b0136246c035892f08fa3644254849d121e39a42ea859310620e2410d8e709cd3249c48781ed120e01ac48b80a7014a11f42ea838901c234740964bbb818e0d223cac77b0dce2d6c485809b12361a1c73484a9121d07b60f6809b1236) (ReplayFast.packedGroup 6 0x3e640fd82a7042e0ecc0ac8a5d10b50b7607c853509022b5c56c86850d9e1b2c16e85f900f216cc2264be384fe21a22d9cf4b05061b7c371850f0e75113658e89be85bb14d4240844d0b663d2c22382dc97bf0eac2f84315834e224a16ec42d08420c5416e861717c605442f883b30a1e0a2477f890697ab2b9c4ce444d8a6a11146ee8617001611343d345b388163c4a2a9ca3307da2b4a16eca331d0a0a0c15c41a3963a231a07cc0f91e96068c00d86550aa606ac00a41a381f20b742f981a3035623cc224c5630c810b761ad80f908923d2c342853509022b6427386cf0d96111c7cd85f90bee01e416e84c9963a3df216ecf3f05ba3e92223c5e90dba158c39d435b8b6630ba0d1c0f908921a1429a8f9b095216dc2d98e991e96102c7d28fab0d9a16440d18bdf085e0e0418384c906ba0d6c1328051007604c400880c5088e2f5409c82b90e4209c47dc8fbb130a2c4c4c84fbb862e0e8a7dccf4d12f53eae205824b130a2a4c4c84fa586a60d2a7cdc6850a6a120456c86cf0d96100479f84450f4e3e6a7d0ca8113293e6e73886168cab00642888fa08ca718f432a86531da600527cac793136e278459989f89ecb17e403c40f99e1603e26ebc00b1e7e1e9a598c593138903e607c80191f55228e3bf898f138a27ec4bc8947062e2b92222c17d02fe0d3207cc0f9088a17cc2058f56888b03e422486850d9a17cc7a08535148e17cc2db853513de3d042fe85f308163a5c1a683b7114503e6224868508162b6461784eb09ce1b2c07c85f71ead100612581d993023cec2d440f98a6a07640be861700f20b7479f80f701f202fc0eb8b3085bb1e8c32e819d1bae10bc16e82d905a60ae420080e103f2023a0ecc5350816120478985f900f2076420584451ec93df64c089c7112e25aa7b2cf831efa25cc5a68f8113e507663d1865d033a07642178f1505b20b4c7b24f1586fe0d2a60dc563002911267cd84490bd23e540d58c1b1d3217cc0d58bdf0aa6190260dcad70036154c00a44499f3614d46218c1b09d213ac2738fa50be617fc2db85fd1d32126c2248f150347025404981a30e76324a78ac7a11e2a0b842178bdf1e66004428786d50be20c1c1c080c3026605b42318fa385521b8a799c85b1f7222fa5efc28117be004a78acf4b1f75112674c85fd0be61b4422487350e663c542148e7d00263dac1254f159f4606740d1835105023c5410b824b130a25f449a8d71132111265ea8c9303463e8c2138d611e6639f422483490495068e0d381a3018a02327ddcbd51926241c008885b1f732d2400e4fb7878a0efc4b34fb5930e2a044cd4fb39d8a0d227cdcf0b1f353e8e21787a51da70b847694f9b9f3617cc2058f571f36306c27385fd0be63a642db86d11f463d0429a8fb19d8a38627d1c9f308161e947d74c1b8a6a306c7d184ae9f5f2dac3b582ad055e0c241a68f409f5b18944ec4f5f802a004c7af4fab88f63e827cecf4f1f39228e3bf89df1346228c4a347c3812a068c3e185f09f37100c56b80191f363c2c2f84f5d86163d727d4cb1d13793e9e5c1877e9f4b2b5c2018fa380323e867cd85f09f3f2c744e24f9d8ef627c27cdc1730346056a7cccdc906993e5e63389a09eb3279c4fe8f5913f53e5617086dc9f2705644344f9194f222d27c7c4a106a637727c6c40b13e63e2e7be8f898e4627b2523c37b148e0d1a7bbc9b712c63ddc4a44f87935e256c7bb89409f0b14a423d84ac9f0727fc53389f69f031c8c4c54f7f931a27f444b89769efb1e444f94f7b9d8a0d327bcc98f13fe225c4bc4f77897e2db27bac02110e93dce18b83b907393dc64b9889713113dbe125899094b7296c440438f825e0e3a7b6c7a50ed61b4a497c92f12c93dae1bd88ea9ed30e2c1a44f6789ce14bc2c64f6588020ae27b1c22905713d86008801c9ebf00444344f5d8f361daa7adc1fb04c93d6626889f49eaf3d344f94f5589ce14bc2594f5380ea01dc2024f51842e0ae27a7cbed13e13d363c987910e463c727a5c2e105b21b7a7a4c79f0ed53d1e79f80f1042e01e27a2c24b131d2c3658689b69e87164c4e04f418496262279fcec51e7b0dec1a34f3b8b26260279cc6191e113cde4f18f171e6b19ec4b9820712b53cce226844b0ed53cc61c48d7c9e5f27c4796c99d15ce25ca795cf170cf6278a794c5a9138d3c96792897a9e4f19ec4f54f2592c627ac103867a9e470c3c3d2876a9d131d7c7444f21868e0d341bf80f49e3f27fc31289de9e3b27e431289da9e371a7c25f89ae9e3312fc4d84f178cbe278a78ac35b03f13c4e7878f1195262762787cb1d138d3c3631289dc9e1718642058f098f2627ca783c62513ad3c1611c81f89e070d1c1a6838b01e93c061f780789dff01d400a801102e63bfc7808d7f10993c060088015010e224c77f8a81169a0d84461837b10c53bfe0bf817d002200541a9834919ba2d34573884d0842230a6cccd9910b53bf603c8509170935ee6e48d7a99571e7c6554efb8d4e39b277cc387069d234e30688d29da3004c7684ef78dd219e277ac42708c1247e5268a350b62247c2d44ef394660fdc30185f710e610840ab845b08be0e0c0ed4ef187f61c5c3c54eef8ed61d9416782a50d9a0c3a293c49909e2149c23f4b3d80f23b1459e4a738b1629ca776c6cd1d213bae18f87769c9f1d2c72784d89dd3))))) (q (q (q (ReplayFast.packedGroup 6 0x15ae2b589f29fe717ac2408a0f0e423fcc7fa4ff797e21e2a7fac6190f1e3c3a7f9c5e91c16375c2f585e905b6382c00a85fd144e3a6415382a505520a0c24d84a30b6e067c50787210c3203e45f886d708be37f47db878f13fd17ae2f5853501f235fc0aa4ff184fe0ed27d7ceaf1f5e01e27f7c30508bd3ce624089f30c323ce42b5c9f10ad61dfa7f6c30d070211627f5c96b040e254a7f4c7a10ca53ebe13d8fae9fcf26bc59589be84b309ec12c82b88aab15542b1876a9fb73f6c77e456b9e2e35444f1878f0cee19ec16586f5004a23844d7856b13b1229e11c88a69fcb12fc57587710d390d563c6869e85c700f401f835484b30964171435b86b625827f1ca8711193f8613f807897ef0a241da4a6382aa03e45fb85350b6e3a646e48a631f313f7e1ef8f3097ef055407c853515ae2b646e483af02b22fda095c34d02560d1a7eecce914613f6e3908fd98f1e3b427ebcde10122375e36e82db0e752fde34284a71b923e641d683af0e720a0c5f14b5f812e2fda264c4d1130d05560aa8685099217f456c86cf0d9617dc2fe8481080217dc29a8dd6899314d40aa868509021a8c26486cb0d9a2b642db8b5e99772a044d04b5f9d3217cc1488d5116be3cfc1258f6f110223144bf898f130a1dfc5898a930c4a1cbc2b5ccbb0ad52d7e7eb8b5f1f6d3f5e4c789ff134630f44ef4b5f96520d32264c1550d0a03e424086a309922b6436c8e990be61e847eb830716be2ca41c0845a9faf2d7c5948c8b1f6d132629a8685090212a43678f9f099207645408f3f1fab2c744ca4fb79f1e1dfa5afc9f713be2d7c4da4f8f9f6e3e3c4b24fd3931a27f44fa8a2b1341388e04286671c4509c61388b6b0dbd3f466a1878e9f9f204c34e4fcd9696259a7e5c97f0822264a7e4c08711260d827e3c36f12813f167c483a70f213f0e4c5889712e93f0612589849f7f3c344fe4fbd8b26271a7ddcb8b13e539f673e87a51f7539f63908735011639f45a58ed09f773bbc36f4e979d2e2d2c58989849f7309f47d7c2ff0571382e2878e0a9f5718944c24fa592f60da44d24f9b8e4600727cbc74f053a1d2a7cac4bf0d3d3e3e1e7897c94b3296443e4add87022b727b3caeb134d2fe6039814f011e0a2a3fccc331229194e22d845f071a05b21a8c7f9041505561a88154888f02fc01e42dd9f121e3a0aac2dd02a90b6e36e82db0dc505567b381550ca62fe4049844697f305547b3865317f2190428786dc9b33004448380131b323b427bbc6e91d352e764e2897915f6251a329c1550ca6245c2db8e991eee2e747c3c9f713be240c4ff4f77843a37f2453c21103f107764538133071a07727b5c0930e752e767b58b9d1692261a7b5c98b169a25d27b3c1551f393cae10e83469e2713444cf492f869209841a646538daa05561a8865301f212040aa853515ae16dc74c82dd09d60c2c4978ec51e261d541bd845a9e2724bc6498f6a895f0f141d0435586c60d82142c2850dbd055632984810a6a2b5c2db8e9905ba12bc27584e71e563c4c0aa85ed0db624bc1aa808d020e03121aac21703f20d541a541559eae02340aa85f1035203127abc2810dc53c4e3d28f129e571e9478987351d4a1ccc00988bf11862a044264f1397ce1daa74bc9a516262662497c24b130e25344978cd0985f2bac4da4bef8f5634ba5c5c9d9074e2a4a329c3510ca51f0e7cb898c8ca70b7432980f90f861b4430c8ad7094a27cc6178b8b1d2e3d025c5cf4111de2e2c5f7836103e616dc1a547c38c32120435184af13e6145c3e14f09874e1e4a617cf091e820dec1d347c39e2e35443c989e30cf619dc01282a113e223844c489d919222e5462746538ca61f0c36882dd0f86245c2528f411d8a0dec2db83488ca70b743294c1b930e10444cd46538f86245c27387a50ca627ca3e1c535095d194e2db8e991f5e3e9c1d5c98f0822268a1d3c989082226721adc20712f10d462fe8ad685bb17cc56b40f981f2102c16e847b06b61a1424e83a7146617dc1f68ad306a21e9c22882b9075617c430c8f9486a30b7407c8c1b0f860d6c34283a70c0617dc251849d0032120435186cd14a2014c0ee8f8f0ba603dc1a88f86874f0b741ad868501f2306c1d3840b08423e3c4b98bd51f050e9e1ad868501f20b7460d87c308f211ec29a8f130bf201e432985f107560e9c15c8761185d3c4e1ad853501f20b7460d84a30036185c039815102fe378e2158de286b703e416e8c1b06b63c2c24d86d2983711ec3718f4b141e0eac2f881ab18353c2e240844c9bb73d3c33b8fa886b70b7423d80f906b63a64769835b1d320b7424d86d70612120407c847b0d463c2c2f88f2b07560e9c6ed4ed385061b8a6b8caf312890d6e07c82dd08f612041ad85f10756289c2264c2f8eb20ae4769875714bb159400a435b85ba06ac7858f4b141e1ccc00a42dd81f214d420582dd0be63a641ad84eb0b663d5a275c6cd0da212ba1adc35b09d60b723e1c1ab0f8513ae36a84a90db10d6e07c842105ba17f407c85b709d612a42f98e990bfe0d6c24086a30f4a2974029842d03ba0d447bb8f8705061b8c2878c2f0115297604b8f671da513ae07c84210a6a12bc27384eb05ba3a642fe85b70bfe17cc1ad80f909021a8c3d28ed314ba10b40ee83511e5e0a0c371850f01163b44617cd631ae231ea52ece991b92) (q (ReplayFast.packedGroup 6 0x3f5c048808d011e223c74c85091dfe185a510c25903462884665ce0b0bd2375a0fcca0f10623f5c45f85090a1e0a246d381f8944309640d180c30d1a283c4188ccb117e3f5c4fb82890432142439180790f22102c5104ccb8186068c12c868d141e20c47eb8ccb0a12143c1448da784321b7c03c873b1e962882418c15917c617c42d98f4b0a12143c03c88310021332e0618a0f10c602440478fd7003a1cec28487230dbe1e4414188db081601e4447826102fe05e457388771185283e288847f0dba15846eb45659bc20a240fc850f0dbe0b7c39d425993e60964061868d0346088c74c888f05ba3c7c2b288f3933a0ea63af89d884b3068c7c48a0f1c0a09640d18ccb11e6085480083a90be214ac6bf43a9851a0ea4167888f1fd23cba665c2590186310e10f868c97c705646b783af0be23a64447817f14ff14ac30b4a0f8c320b7212cc25911e6236c800450b8a160242479c0c30d1909662108f2e83471a8c3658259034626dc5078619097e34f4575872111e63ef2507c759122e283c76841a38346096448b86cd018629fc3468223043608f45f181ab03522f2c19f836097c7186448b8759002a00447c8840b1fb605441f483ae96b70e2459e4a7f94fe1b7c58ac7211cc920c60d388309257004466541a384b2030c0d1868d0446086c4958a0f82ae17c4284842d1afd24ae48b8759120e00544478eff1ac618947ed483182fa0312275c5930f9d068e12c89170eb21b34061868d11b61b7c37187210f22102c28488db1062055c0d184eb1442185a418c8db002620c248bc7351b4d223e2fa8f6490632d6c11247598a1e1ccc36e41a382ae068c717473788423b82342c4231fdd17ae3c98abd123a22744d7895b1a3e12fc5cb85eb15d5194e3c9878f05963a643bf86490522389a12cc9f304b21b2c36686a3123a22744d7895b13b22a4c31284bf19222e5c5758d1f0bd706443b8859f1f9d15ae39787cc89d70ec41598e9884b317cc365825909d515961ef842106f6386c50c83ad0fae0d2443b81590446086c07a8121051a0b5e16b836089d727cc4ec86251fcd07f60fe84e7863208bc0f844b380ee24aa200c4451e410e3e6f183ae85fb358403c428f82b2286212cc5f50bf201e436680c304b23abc34684210446373212cc9f10bea17e403c8f2d1b92088c1a680c703b32c644df41a385660ec20adc01502ae17c207cc9b713c237bc4fc40c389d6030c2018535096217ac0d185f10c06006424080f902b602540ec8dd70899076627580c3080614d425885eb034617c400c860301f2056c04985f71466076451382a91fed076625986d10962006c24086a31e2e0a3c200800b183a1d640fd867b1f5103e627580c3080614d425885eb034617c45198f55188603e41f68ed302ae076436a87370aca005417e825883b313ac06184030a6a12c42f581a30be2055c51983ed1eaa310c07c878b0eaa15ac1d641a38a6a13ac06184b10bd6245c2fc84030be2006425984e91eaa12040d1815b012a066432e81d917e2375a0ecc6a31e2e376c3cf84e6834713ac29a80c3080617ac48b85f90ca505564d083cf12ed030e0d1815500320764301847b0bd617c40ad8093012a17dc519849d00361a1429a88310186375c7dd40c389d607642fb81a302aa12742e985350d0a006c23d8a330032180c2f585f102b6025404988310332030c07c86cd00a608f41b0888f01ee0e3a447cc1d1e4120c65288a6b0db2375c183888e8b231dfc7cf41d98346055423d85eb0be200640b9815b0126025429a807909d6127400d86850902164436c8dd7051e3e7c0ec8a811faa0c1c59482b88b23068c0aa847b0bd617c400c817302b60664275853500f2006c34280f9090216444188a0f144e1d5c154845f09cd298e65d898c8b2317c40b9815b0332024c29a861700f2120414784e70f3e0c2c23082b91d8a0e0c5948b9c89cf3e7c0ec8a811fa9138e7c489f283472f8c34284eb0bd614d407c8a631466180c2fb83ed15a61e9c7d7859109c6139c52e87371f2612742408b15034516467c284ad0b223b4c23c87370be215940ab801494c714d407c8a6300f23cde0a88d7e94c72f8c2f580f91e6e138c2738a5d0e6e298c7c9cffd0ac9298e07c8f37093a2974531807309d61a142f5853509022c547cf8f2d1f5e068e0d181571fe202320d1c01303453cde27584811f0a3b4c2264f0b8cb6117a5f1c4eb0d963e1429a85eb0be205cc329c0791da63c2a275c5fd01f213ac7c986d3093605543298f9c94bb3ff4769456b84f62972275c5fd1f2617cc74c85b70a6a1204351856b09d6126c36b8be31e2e27c47d389e30cf626740fd8ae71f3225ca5f1c47b141e289c7698721054e37f47db8e9713fd13ae7c9853501f21204351815514c613ac79b86539d320a0c7ff456b8bfa3e4c2f98e990bd603e424086a317c611ec24d85f10dae194c4f989d90c4a15ac54946538616289c5f882a90ca52f8e7c98e990a6a03e40aa8a6309d63abc11483af075a05645f142299d5e0a0c51e82291ff53e4e2fe80f9094605547c98fff200327c459483ac9fff3a643718ffd8bda35ba7fdc30b1d5e0ae27c9c4a31d3214d413f82831f2635fa7fcceaf07613fce4ef8985150226622f5c5eb1fe63c2a79ccb2b136517ae7f985fd0bd617cc24d84a30d463ce27facd6f1d31) (ReplayFast.packedGroup 6 0xdb437c884f10aa1f2406b8cfb15de0cea5cfc20706da19ec2448d9b0a46099c569872d188610545cf4c4386da1f3442786f900be3a7418d8274973f38ec37c884f10aa1f343e48e09079a10fa569c20706da19ec2448267155f349434c869b0f1e1e442a5819503da204c6478e0289cf27c40a78f170dae133c35184e70b4a247444e89e312e6256c6cd86f50de63cd45018a5d977a01945278a239072124a501c6250be62762340c78f0d321e440f68467106a124a285c8491c55139e78b891d11c222744f1897312b626fc6cd86f50de63cd42448e1106320c6c5de8a2285f32ef451a87c90f8a20243d8827709cd08667608f531915068e1b983751261053e17c814f0d02280c557879d0a161c140d1868d106208647b74a0385f227f40a78681134a142c38281a30d1a26440fd883115f225ea285c9f305f31a040a78ad30e0a1a3410c8681029e2b4c382868d0a16280c17c8431024e20c451985fd05223f0c7be824b110225944c28f3b0b562ba431284c101ae235a17cc2f914b92b4e0a78ad3173e0dec1fa8831068d2ffe4c08b4b13292b4e285814f15a62e7c557879d0d9e3e243518bff0dce27b44ec8c210e952ffe3408c4314652eb67e68964973f280c2858fc495a7142c5018f7094bb2b4c2fb87a69407053c0d18603122516ce56689ae8a17053c340870f0a1620c4346450b829e17dc38781a30d9a1a047a0870f0d1a142c56982f9856628ca0a7c14f13fe16cc17c89f314ba2644501837b141f2a044d24a038d02280c507868d0446086c74088b50a1201e4072817f069129764ff8a219322282e5a6897a8e0f03f444f46838b9e282a138c22117fe1a320a7ca5d04e216cc17c814e86af040c01e414f8d022e7c0a789f70e461e443c783ab175a3c7a0a7c681029e1c841ab8a0f0d1a1b7c36e82230436029428480790d06023c6a480e51f611a0e3c68a211e990d5e37386830e0e393479f8d42829f1a043c88b4b08161dec3738a0f0d1a088c10d8e810a12143c03c8ccb029e0d5a5d6c37b140628825cfcf8b13e23e2435189ed184a34b420c841711c222746488d3694bb16cc4c7827105f2262c3918681162626145a08a218d1a088c4474a038d061c1c6cb482d8cca1a62138c5b305f2288450186cf1ef220b412585f31efa225c460887d11fa3de47e182710b26105c20c8a8f1d6920b63678fc30d021c8c3c78791032a3f0c39189650f222404462888119222d046ea868d11b62ef436f86e30a1e1cec15d8a110f8e28bc41686ef142a106a501c5b305f2288436c8a5d047e1a8c1388a0311da24a44da89f70e4632445d642718f2209c418b8ca8940716cc17c86d914ba1a8c501878f169a32a2501c23f0f1a2d3447e88c1140625a252ec23f0d4625fc4c58723120223143c8878f032a12fc56686370d3e199c1638e24940718dc5d642718f2232a463c83c51b5e1b9c13842f98b661a0436582f90dfa29744db8a030d1a088c10d8e810a12144403c88b51d32053c0728b9f138d280e4ff89910d9a1bf4340897b062e0f1434689fd12c625ec1b68a0294bb1a0452e82f90dfa1a3411185b304363a0428480791d3214443658cc304461bf410d8e810a1201e42888da70f221c8436f80a517f2023c1abc0e502fe03141ab83489b4f102c20886fd1d02142403c87590a22332c072814f111e16340628357020e0d241f98e7c99970234461808f06f63f22661c97f109a26040a780e5173f12fc66180c494bb16cc17c86fd0d9a29745cf89fa8bd71ee442485ea973f25dc4c68317078a257c09f827184e20e6a52ec5b305f21bf436586cd0d021a8c5cf8a5d12c22d344a54bad897e1e44566869f082e10647114a5d94ba2eb2661c0fb1d8d2eb63c8840b0832104409f88fd10fa25a44b384bf159a32445d6869f0cca03ec116881306c203f41c18932973f22044628901131e25fc4a6896514ba0db464884bf159a2eb43c8878f0d3e1dcc33281930462204c04280af105e0ce41e7841a97070db41bb8932955b08c46614a5d8e422ab22f5c4db09ba147c2bd42f993e627c451085b313de1b344ad86a30d961b3439f8989192217ac31c877f135e2274470891d076e0f1c1df83c917060dec1a381fb0446297439780851422204451782f90a2e11f459e894094bb1e4478d8bad08162e7a340c681018528862d989f112e61c765a689888b67068c37386830b661c743838c0d0e120544222886902a205fc44783af081628843bd89f71e3e1c8c3cb4a2193fe269450a897a85570f8415583ac8e3b16cc0d18a210a721c72510c2ab056e3e341d645b383461a0c37e8711157e05442d988699d5e3b522d9c4451e5d07e625f89b48347030c0d181f90d1a20c42a9850b146616cc52e450b8d9a1d5446d86de83f3068c061868d03f2086610f8a3283f3068c061868d03f21b6410c868d1062236c11282b315a638e42fb87a710d2236c11282b31c72142c12c8425084600520fcc9f30186068c34681f90433086451941f98346030c34681f91063088c51941f98186068c3468d0f0d9a089415988db03f115962f683b284b308941598dcc83f30eb42058f108347030c0d182590aca07e450788b5199620c22b2cde105121594284850f0dbe086403c873b02a23d2c5fb41f984b2068c0618a210d1a0884111821b1832332c507883103f2))) (q (ReplayFast.packedGroup 6 0x1b5c2fa8a0306c60dcc1b683771fae39f431f863d1f763eb44824e7d8bea3f5473e88fc9faf26544b589390f3e3b140eb84630616223a7ddcfbb1f5b1e7c2c5878f0e4217e47d64fbb9192022c2c98a8f05762c8c3bb879303223eea7eac65f0d463c44797878f1faa1c846c889949fab2af43c98b230b2606443bb8fbb8fa202e43f081009f5b2b5417e4b9f9d8a3eec50c45918862197c7888a610f262e7c0fb85909407053c27386d7040a280c7d68fd5132a2ce46c84fd58d463cbc32f8f1114c22af47e6ce270f253f266e48fc5875e3eee1d681511885280e2fa86a314063b027d6c6a318ce3cbc32f8f1114c217d47d689c5130237640fb878f157a1e4c390840b082a2844517815f15aa01e46498d6f0506056451388c69f5b10c4351865f1e2229842fa873f1f5a07dc2c88e029f5b1a8c2fa873f173f10c4797865f1e22298455e879308ea164639c8b9f12f111d66ec8e04840b053c27386d708ea16442fb82051f2718944ab42058bee08141b98a511f2508162fb82051f59369e5288994996706fc73b864f0a3e3a6a321c62b1e5e197c78886291422205c41a8a610df228bc74d8a4b037a124c23386990d3a1e341208440840b17dc7b286a31e5e197c7888a610bee133c659805f00c6190c102829d19a2094c2448da71f6218a431582750f9a16643dd8049019616aa6d3c6430cbe3c445308e3b1b4e3eba659c5f70c4a32cc7d8ca51133132ce73d86251f5e2a646594faf881610444c28f1b9d8628ca659c6a31e5e197c7888a611e350b06659879105820b1c1264e9f83fe19d42d885a902d62c122c8c475029e139c36b84cf0e7e1a8c2c88879117a23e44b08e9f12ae37643bd8ce90dea3e4274fc95311f21a8c74f86a319d2376447c88bd10f236046ed4e9f929e364444787210522378c3c845918b2211d40a78e9f0dad3eb631289ba9f53210c0b48f9f8af2193a7c9c62513313a7e39f8f1f1eca07dc6ec86a31e5e197c7888a61099e3a7c4dd8f918c5218ac50887cd145e210c2bc877f1f1b05a43274f658146027c7aac64f12293b86314862b14222b4e4458a2e8b23053c36b84750c32139c3518ad30bea39f42c88f2f1eaa268c39c83731dc13d563cf8ec51b221d5c3998735120e3cd60e78b089e5f08c43978e6c8e73102c1d58dc9075a28f41d78283044e1ce41a64ee18cbe3c445308e030c6e27147708f1b8c7236ec5184ee1938a12447cf45918d463a7c2c84e7d8b16280c1b98377120a39f447a4a038d4632d40fd8a031e7e2412501c0a1013e280c2204e9f9bb21a8c67481f70cbe3c445308ddb9bc6376a6c8c58b0f3e223c3818d609aaf3b142108e1b075a310e14180789407028404f840b0822110c48083b714060eb22c8cdd919d207dc530865f099e16443c8872115322434788858b0c722844517815f15aa222c6c84591921a197c7888a610f1a065469286990a9607b404288350986227c2dd882f0eee0c7c20d890d03ee29846ab849307a61642569c6a30cbe3c44530873f1d823a7c4bc89c506b60db45698d9b04ce19ec3968523091218e46214e9f8d46197c7888ee11d3d3c4601c80370d393b860fb8de31532197c69b8ce914c237326f1c65f1a6e33a4530878d1cda1a6401b8de29d8323f41b68d5c9d3f1a8c674858b0cbe133c4b58feb121a366c6ec867b0dce1a043908ae71b2326543cf8d61111d11d60a784e70dae256423a8aaf8bee3c1a23ac9e908ea26f446e891911322abc3b88ec11d3e275c314862b0ef61dfc2d485ab14220a8c2918d909d3f3b0433386650ee218e46488e9e9d830aec39787910816105c209898713360f7c50c8e1b06f6055c56a87591f913a7e2c58645137a237448c88990c32133c3e887c71c5620dc3d887f100be018c24a85ad019624fc0e185d11956266c1b98e58955f2abc7834e7d8ba232aa557c6a31132246446e89bd155e1e443978a991c560a444474e4b85da392a715c9bd11ba246444c8dcd1f52148c3bd4aaf8f1a0654692869b0d3208c40f68c8f113e1ddc0598b1888eb27a44de88dd12322264351897108ea1dc43328667177a1dec51a877f0b521ec41ea8e9e94070a0c4474475937a237448c889914061e4454c872f1c220c6418d847507aa1dfa23ac6391b9a018423a4a038f1a1a6c34c823109862aba273c14f0dae1cfc35184e713c6256c5018e2b0bfa27c43c7872f157a2274470891d099e07dc2f989d9172a3764732c065145e38be4248a110af238243264b378d46120459b80c28c9728bc2bc81bd0c9538ae4ad89e31e2e38ac528899d18ce26243c983eb081637fc544815102b23c845d5c2a7175538ae4df89f1123a238444e8abd0f261e3c39781f71a6e3814713cb231c22164c0c880b90b82388e042889f105e0c7420d4e0b8ef62e546718ea10efd38164458e149407053c4f18f17140617dc7d64e039c76190a6d3c3730c5618a43c684131a4a369c3e88643040a0a7415187bf04a6237c0244a0393e2256c3518a0319d207dc44e88e1123a26fc69b8ddb113a238448e878d0d32378e2a58dcc9bb72a646e6c6391422365c5174da78c5603326cbcdb70efd34de24886f30ced330e0de864e98f31e7c577c1d714e5139e0a78f170e7e1a8c2738779123a238444e89e312e6256c6cd82070cf617f429189bf09122bbc1488a3295df) (q (ReplayFast.packedGroup 6 0x10ac495850f0e662f7c3704229840a10e44bb89fb029e279c32f895f124a23a445286d7099e1cfc35189c30452228c4ee8d3703ee2ef4512cabd0f1e0194517872f1c5d228e21c814f0dae081411488a312ee257c340c7930d0204fc4c646818bea3abc34087929147081458b43c586362892114cfbf0c3225dc4fd85f5162e1e7c6c8888f0e661cd4114892b131a073c1e28a73114508a673e8228962f25dc4fd859195ce2682273c4131c0910e6102814f01861b5c21c85fb0d0617cc273898d0aca164239cc065145e212439c48778e5a131434c4739942215e458b459198ce2684762879308160dec60388770692076c0cd8f4701261ce22b2c5f31f7d139e2fd8fc90aca1ccc39a842d125510e610289fb029e279c4af86d70d46270c21c8591131a139c0fb8abd0cbe34dc760c92511d222947dd879289cf08140a786d70872139c7df459187be3b047e48a19075a14242c88157050e1d6400a4ec18eb239f621184251255139e2fa8ec50f3e223c6c8830b0e661cd479a892a8873268427384391c07319c4c6443988722d0c7e480770a12161c59c87a51cf93786216842b125510e62fa843889cf139c2fa8fbe8b2337840ac88b689cf27ec7df84391502263221ccdc9111e0a0c5138e39076622dc2f68de0840b139c1028e03040a17f40a785911d82139c10285f30496261c2fd8f9308721c843c8840b04523a627c9c14f0b223b047a8c97113d23c06573899a9d8316440a784e7040a17cc4eb89e911ba246444c85fb1e0e2e543c9840b1f92338c4c34a4785023d422c8c2050bfa164239cc23d06c1164627382051c061a8c0a7873f0dae08142c885f30e722584523895695a73abc2108fc4948f23e445e8879099e2e546ec8ce9157a39941488e988e731a8c0a7873f0dae139c10285fb0b22030c2f98a4704961cfc2fd8739099e3b043c9840b1e023e4c7a28f2f0cbe3c445308ad29f2717ec5cf4f01930a2e7e7578fc4948f1a8c0618739099e3b1432f86a314c23c4479787930816291c4ef837b10ee06bc3244a478f262af46ec81f7148e1fe4569c1f71bb22af45ca8e64948f102c5cf8915130a313c0af837b148e01e447782a7042e289c45d47398e7225844ab894f164e24c43418ae71295237e5de8a308e73197c2d284cf0e72092c60b878f0e5a1cbc5308ec11e22237c4cc896713462ef46ec8d5f1cc9237e3c9840b0cbe105450887db102e2b4c4ef898f12f20d6c6cd8cd11e02148c18d8fc50df20edc02f82ed00e2237c06d4ad39bb207dc56947398d06197c5308f11157a1e4c20587391f9237640fb8f93120a3eec4be4f9398ce261459389349f233a643bf8283076e0eb22c8c2050bf6139c10285911c071c0c74c4591840a17cc2c88f9299930a4403c46439bb236046748ee08b23197c0a786d709ce08142f9873f0d4629847888f2f0b2210c43218cc90f1a349434c8e030c4a2452701c54b032a0214417841b0b761ddc18f889e99933cbc32f8f1114c23a641488f1f1eca2a642678dd90efe33243158a110f9a3ea45174cc9930a0f245178cc88c873abc21c87210d021e4221cceaf087116463518f2f0cbe3c44530814f0dae08142f984cf0e7e16444d18999120a07dc6ec8f908b23030c0a786d7040a17cc39f86a30b22190c3c68e968c870dcc7018e330c86092c7a28ae712c9190e2d284cf0d06190a719c09f01421102321c3731e5e197c7888a611c66277c4a38cb30c8538ce6ec8a811dc226122c8c37309ce053c3518591013e028476084411b921a062058fc48b231a8c797865f1e2229840a786d709ce08142f985a5099e1644205878d1f8a372478f81f71bb21a047708cd1040e25ba2c8c4e7040a1e443908d031d3115966e484399d320a0c2b286e0840b08140a784e70dae164430084391f5d369e2d486470a3e38cc6d34faf8f262944205864b183510e6267873f0d4617dc21c8faf12a533360088ccc9f5f255c47c88bd0cbe1e3c55e872f140510e62fb86a308713c0632f8d9b06e60cdc1b28cd1079a148c62f4e338e5a389e29f86989b4f28cc2d586490c8e0a447194c358a7e191a21cc6010872369c63389810f26102c3254439899e10e43fc865f0f1e1cbc7888c348873197c3c7872f14c23c443fc8438986b2af432f873f1f62280e32486471c121f3442185790922148433b44398f262af4267841508723eba325cfc51d863c0221cc7cd0f760dcc5198649164e0a4421c8049019a07fc1294591840a053c27386d7099e1cfc2c88899123223744de89e90c96275c5ca877b0efe1e3c55e864705461cbc2908e648c9717d432588dd123222643c78abd0f261cbc2c98c351c4d192e63389870f26102c5948fc48b2308142c8896112a6197c3518a0311f222f443c864a9407254c47c88bd10f2164c5478d8119d211d43c94591840a280c3fc8a03040a053c36b84cf0e7e1a8c2c888d1138a22344dd8dd9172a07dc7978abd1cc93f5e55e8c4f0f253f5642185789f5b03041a645918d4608142c88fac9f9b26147ddcd33189d3eb632f8a611e22192e3c7872f0e5a3f322c8ca030cbe08140a784e70dae133c39f86a314c23c4479787f90b2227144dd8d811bb22af43c9841514221f34421864a8b2310c43d2873f0f1e164439080770e0214242c38e7d9e461dac16786e09407197c102814f09ce) (ReplayFast.packedGroup 6 0x27ec10286d11366053c4f3892511d22294351856b13ba32f406686a3040a053c45288e9124a279c36889b313f6270c325898d0ad6277432a888e8ad7197c69b8ae30dea15aa32ac0cd0c9627ec7df8205043a0c2403986551319192e06689c313f6081436889b3029e279c49288e9114a1a8c3258b0512ed32f6381888e960b197c69b865f1abe247e247891e91bf16c42d480d71609192e06689c3040a1b444d9814f13ce192c3738ae28c970814066864a84531c0c114456b8c5218ac6998fbb0f8215ac3c848b7850638e410888b68c97192c7df465596522a0432a89a084c703d41a740cd829e03344f180cd13e2098c06688df04092d7e1f38f2a91bf3a6435186d111be0a4448e88e1113a26246ec8ce90be62764314862b1a6628c246fc8df1d312c6e3908acc91bf2c6c148891d11c222744d789731bb233a45af89d90c5218ac46f4b5f92e62274470891d06120a4411f8ae7133a0f843cf8bfd12820dbc31b8639097e1f443e68aa90ffe1f041eb8dfb04692c6e1f383a3843a322a131c0cd029e278c066814f1e2e081436886a313e226fc69b891d11c222744d78ce91c7e2bc41508dda819b053c06686e704c609f63bd89e884c7033438186e7040a1b4474c877b1c050336066827d029e223c78340cd84fa08143688e99019a380a0efc7750b3236540f081e31cda1e3439783a307361f1c0b28cbc819b033413e86a303be223c3bf877b0546098a142c759050a004a0efc205019a09f458d861903be1dfc1db8e2f0a1201e40be8b5f088938be2f880c1125d2d7e13083489637006c76741df819a1dfc35182050da20c8c13e888f0ef62c6c1e486f305460edc0ef86290c562d7c109844504263c0a5afc031104e20647ee41df935622544dd891511b222ec24787c103be31ac2d44b1b8de625fc4c0898511022314480848f0c8616c40b58ea0850b1cd414244b38f3e29c213ec0cd029e081413e89e9130e12cc5a689708cab0e1c3cf8a7117fa0d3c71780f484fb09f42f986551e3d2306288847f16362e1232ac0cd04fa17cc14882050d4612cc131c77f0ef61bcc32a86290c56098c5a683c911fa21f44608fdc84c722041314655930a2d344b7426392ca2314480826289670874140cb29191509f613e84b28423084414082b884fb0a4406682050da208fc39f86a304fa1954461c8a911da26d44e289790cbe123c71f85a9040216642cb87b118d606d442987bb0b621be406a8b5e808f011c26f4655861218647db877f0f3e0edc46185110caa1d6416d845f039e0052461cfb70612391c0e7865b1c5e3d2446187330e6a004a723c3091f6e1e7c3bf83b716e138be0e7865b1d4a3d225fec38d03ae118a461c84d169a218a13ec6a3040a1b4406682911c0608741848b2911860ae413e875917fa0052701c9b5138a35ee2478b1c9187087418482910c322ca415c828104fa230c7d685f10a1e00445fecbfd0f3e073c5384bfd97fa3e844c04bfd97fa197c7888ce914c21dec379848f1aa2376a5fec97f1502264a461c84d011a024401d803f150209941c3808a819b053c10286d1019a1b9c3818e99168227a4453c9b51c8e2712066c14f019a081430c88a712e23c1c4f485f5111e1b6c1418ae70efe266c1db8ffb1c72084442d48a78c963c1a451c17d00f1033610286d10d4603342f98e990506229c30c8e9904520c24141807705221b6c451815917c638e42f883e10a1e1e942c6876b085a3a92451c8bb10c600c440c8827117e18a43158dd904c72ef47ee40cd8d46081436888a304c6197c7888a610c321b6c4618289050e2ff430b85090be2056443188c71176219441388bf0c5218ac71f8ce91abe08040664bfd82fa05442f8850f17fa22fc0468efe97fb2f8c5fe80109187230c6bd8616918705440bf83b284c7186413186db8a221d6448b815a84c7081445184b30db61d5c12f82631186364603a8efc918701e46e4817d069d1b6e32f82050da2186445184b30db60e1c02183df11860a246c885091586219401d803f1eb638fa6c8c3df1cde01e2461cbdf075a14242058b6b0dc11b6e45184b31b220a1c14488a30f4a1a8c10286d10cbe3c44530861909661b6c28485310be21dac39988c28db701e436d81510be11b6e0a7850f0db616347b64d9197be35ee28486e2918705640ab8d63120e209c32188c297bf35ec03c48a3840a1b44351864b111e197c2fa82830612289c5ef8283144e228a5efceaf0d02010a451c8a3052208fc45488ed125226d44e289a312f238fc247868106d208042d483b70eea31ac0da8c6115ca1eec3e08b5f808e148426f48a3914629a64ca8ae712d5228e5948681857238e40fd82111c7e2192325c5f50c96097c1318ddc84530f9c18482288c97372444782298506087415c4205840a08a4534820504522d044fd4229840a08a44f7443994660c2c779422984522944102822908722684701820504521804340864b035610ac3ac892a8d03081411486011146192a21cc5f71f7d08a610289ef040a257c21c8977045215945af8bdf131a1a041254bdf96be08a4569c5fb15a52d7e0a786d7040a10e44af89e712ee08a44d088e7131a17cc6c88b5f1c5e19040d58bde9c5f1e9428787330b02155437082a51e4536464518be3162e1ccc39a892b17bf055c7fa4b17971a3b6445b48a3885a)))) (q (q (ReplayFast.packedGroup 6 0x29fe2f681591eae22d2520cb2913fd238e066814f13d6197c4ff89a513d61a8c4f98a81132227fc47186e715aa05f45738679148225ea471c8e30db629fc1428c11116a143c5614a7f82ae29fc74c8c6385060eca53fc157075e0ecc0d38289116a03142f8817d14fd30461428ed1116a0a1c71c48e38bf2223c56a88cd918a0a0c39987351da2055c1d948c585061b6c6498e3911690b6616c83ae916f00546b148a795aa1cd4608456f9d5e108c22f420598de1dda0efc01701e9043e1c3821d04c9033608789ef019a1a8c0a782050da2043c78b823f146617dc2fe8291114e278c3bc823f0e7e176c78881df0ff21e4c55e89af13b226fc4c488cd19d5077e4d789bf091e38fc6a885a90eea3c4453089d9131215bc314862b0646077a453cf1713c626bc4df8f1114c2123c71f8d510b6216a40fd80c70eea37cc2b7c48f0b6227644b9891f01aa2abc023c56f0f7a011a087c0cd114e043c45b88e3118922de102810f114e033445b88c5931a319c52889a0916f22dc519410f914e0334462810e91c71bfc51985e91da5231651985e90f1e1c84471410f914e033410286d1029e17f446286a30da217f432f8a611e22043c2fb87f914660a443bc873f0f1e1e4c55e872f14a23f2c6318c6719d626644ca88cd8fb6205c4664c638ff226144be8c551a2e3852453c0cd114e17dc7864b17837e0362557c7771b6219ea45bc3090dfe1b6c1f688b6914f053c0668205114e2aba582c3b906d210f2329ca330c02194a453c5fd114d2b8e4c2831712dd289631289aa914f17dc36886a3114e18946bd89ba919b197c7888a61091e38fc57885a90b621be42cc8c8f00c215bc73b820109be045c06c48a78c32197c08789ab134e25fc3008a33114e1e442058fcb14d60e046e548a7852218ac31489090cbe3c4453087790e7e1cbc3dc8a1110ae194c4b483170eee16ec6478aa903c2034433d86818a461be2329cc1d0745043e37f86db14660fb4184828304221a0471c88c6819b1a8c0a782050da2033408789f113c626bc25f8b9701f62aa43c9822d08160d8400f837d1e59159637a867909730a7c3be428f88160d82087c28f019a053c10286d10e7e1a8c25c8899123223744d689e9021e194c4eb410f935a237448c88990c8a12fc5cb80fb1a7a1e4c55e8aeb1a3e1cbc20581910bd61dc43ba859f0f8e1f4434e87b10fc608b40f080bb021e04541b0833b06fa25c225cc8a709720a3c06682050d4615943c9840b0cbe298478888cd097e2e5c55488e981f608b400f48cd8f260eac3fc86531fe523264b28c6712cd229e14780cd0d46229c32f8b3711861e3c3c9872108162e3445f81591fe9230e2ff88c0914f0a3c066879308163e42325c191172d15962f9828e89fb028c04e84bf09b912e606682050da226d425c84fd12d22d344bf44fd8da225fc48488cd11121e4c2058fcb119233944d544b9840a1b444da828f019a1cfc32589690be637646af8bbd111224244d588cd14490a3e066814f040a1b4435185db0aca2294474892513ce26cc4fd89c3157a0a3c4bb848f0cbe293469b8d5f177a08043e087c5107631ac27e877706361ec425c8476851f27ec4e1828f1386197c4c686a3157a34dc6ad8ec0851f27ec35186d11366197c55e848f149a34dc33b82a10dce249447488a50f1e1e4c390872f0816381458b828f13411596066814f040a1b4411f873f0d46229c2b288c50cbe230c5828ae313022d344b54ae38cbe2af42478e3f004a37645788d511e221e4c37a8ae31f762592582c889119a24244bf89691bb2356c5de8fd694d32c1c3b88d4e8acb1b442b288c5935a2cac4de45658da208fc39f86a30cbe1594461c9b5138a25e471f82091185159632f86d10e7e1a8c4628dd914c233a47888abd0f261fe42b28a69008626ec4b58995172a357c70a4a698f262af46ec865f091e38fc57882a108ea2b8c705896e8acb15944d348c58cbe1b4435185f519d22af43c78793118a3c443908b05008629a25f2cae713292c162058a611bb2197c2478e3f15e2354415086e708ea2b8c4b3830d1d5e1e7c7a483ad08be160c1438be495c72ef410087c118d61ddc501c32f0b5923164b4840b121223344448d5f08ea2e7c4c948a7819a053c10286d10e7e280c46288ed125227a44da89c5114e263c32f8abd1c7e0a843c9840b075633ac464881713be315437c48c5940603340a78205118a0c8c3688899123223744d689870f26319c2058c1b1192275c62a8e0a919317d463148c594060c8c06686a30cbe2c1455e88c51bb229846748f110f261fe446489811ab63eea464c7931bb2197c57886f508ea382c7e648c5960a280c06682050da21a8c2fa88c900f2057c55e878f0f261cbc2058c63118a31dc4c048c58cbe123c71f80251bb22bc46a88f110dea313c46248c985222af43c787930e5e102c57188c518ce232448288851bb23eea462c881118a240423a897c95c70c245714b058cbe280c19180cd040a1b44351897f160a17d463387931326102c631c30d070e1e7c762845a960b269c48488cd111226ac5408d371c152b8e1c383f10f3e116a501c205045203343c787930e42102c6c88fc88ad70f7c6314565940626aa066c0cd13de03342b2856a8c9708a474c456b819a27ec325856b12ee19565a6898c8ad70334325898d1386) (q (ReplayFast.packedGroup 6 0x1340eb8137026a02fc2f985f901ed03360da814f00561b54369817713ca1c8c08785f313ca1c8c4f48791081618dc30c80cd130e29f46968e2a819b0e1c1ef8e1b019a2f8c131410f870e1a8c2f981d70ba201344de8137026a164c06380fb0b5a3b1c24084b50f2213bc087840b0b0a096c7628458836b05dc015814f0daa06d414789f70e462a9c3cb84af16463512257c40b11d10a3e2f9828e846f08dc76e428f8056011c0da89f70e4624a4476865f029e1b5411f88cf154e152c2c986390509043e2e8810e850b1e443bb82c703d63892087c38703ae013409b84ef01d6159c2c2874f00f20b9408741b58be605dc01581b508621a8c6748793157a011c26888e51142248432f8f43164617043bb81910172388a0dac02b008e134449086a31bb233a40da865f0f2215946f141b589a2239445089210cbe1cb42b28dcc82ef00ac0a786d30d4605dc0da828f080213444cf89db050a2b9c4ba428589a2239445089210cbe1a8c3218b27166e1a0c4a141b582ee00ac0a786d5050a06d47a8447593362b9c4b841b5805605dc35181b5080327dc1e2c7231e3e1e3a142c6a3050a0a3e44c891911ba27944f489d713361c8c3bd8b770f221e3c37784131dc10a1635181b513ee277c3918aa7045a01ac78f80fb0f2e0df414741b589a2248445088e5133e276c3218abd036905de2f98176836b298432f878f0f26350c391872f124227dc2b2847482ef00ac0a781770d4606d20bbc17700561a8c023865f111e0a442c98b1d004e12442448b191e22197c1428777125225e418c83c485c70da4499428589a21dfc4cf83cf12e905de015814f0d4606d40158047029e1b541be828482eb05d40bb8348850b223c58c821d160507a649a89371456250a0dac9e513d2266c39189bd0b262a3c5bb878f0f22104c71540cd843a223a023c9c109a22712015c02b14a200ac2fb81e90056053c06689eb0cbe011c0da41e980560b8c51985e9118a1c5c769402b85c618640a780cd13d6197c4fe88f1115a24b435185db13fe00ac36889b7050a27842008755138e229c4c88b95123e25ec18b8d5f0eee34bc3f28b0d172e347c2cf818b0f5607a425748a793d6197c4db8619161a2e5c11680fb10ab0e0421083608eab123c71f877f0b6207ec1db80c7066a3be44bd4401819a27fc4d28401150226422f7c339016a036a200c6a3019a053c4f582e30c3200ac36889b7050a27f44f089ff0cbe269447888ad125a10044bd8fa5079e357c5868aeb1a3e37ec2cf8bee88031a8c4f586190da226dc4ff865f160e26942008e99045227ca200c9e113fe22b449689c71a2e123c5738b271b021f1479485b10fba0be62cc80d8850b033420082e2805703344ff82e3029e27f436b8963050a264417c802b11de2644466877e805727ac351863d0c7e162c76887550be623c4456892d138e3ef432f87771a6e3a6c18f84890f020f2401542f9819a0a144c88a0f13fd0a160a786d7099e03344b189ff05c618644f5865f13fa22b449686a30bde0a142d282f912f6081c6cd86f30dea297433d42f993d60f7c42a428587220b8c0a780cd13d6197c4fe86a3138e2cdc4f9828512f60db417c428587be2f2c453815102b22b5446082851169229e1ef8ed48eab0c1437389f30e6a3d222f7c14f0dae133c066896313fe0b8c30c89eb0cbe1cfc35189a5166e07dc2f789e1114e2c9c4a486830ea9229e30c865f115a24b44e38d371a2e191c51788450af2150c71345ef934a27fc31e863f1da227cc2fa87551b9217ba3aacae712f517be2fa828707662f7c2f78151114d100631e863f1da217a42fc888f114e27ca171c2e314a21002171c0cd13fe0b8c4c88a0b11ce1d54200891f870e3a641f88f2a91cf0334473875505c6264420088ef829e033412589ff13d6197c35185ff1d320c2c1f88b370ef627cc37388c111de291c45a48ef86f623ba473c5f30ea9238e03c821d1e7d1d5606682e3132227fc50580cd138e0b8c4c889ff0802053c4f5865f13fa1dfc1db88cd0da20e1c3aa48cd938e1a8c69989eb0cbe34dc456892d078e1f043bd88f112c63a7c79384890db60c74461c5931b491b6e6358eeb0f550b8e066840105c6271c74c89f307c21c0c46642e3819a27fc59480cd0db60e444ff8401029e27ac32f86a3166e27cc17c84211daa28f40b9815911820b8a17cc9eb0d46197c69b897b11e222b44968d5f123e26dc36889631e4a081c244826705f1215632f86a30bfe3a6459b89f311862b541418a7f07651b6e06684010db627ca3aac9b7161638fa36dc3df0842355c76a8a3d0a72056436d88b4880303340a789eb0cbe238c2008755008f27f42fe8601146617dc60e8291008d1d562008e8511c5100647185f70eaa06d6066814f13d6197c4fe85fd14660a440da804793c21a8c4e38991134a23c4456892d12f63e947b783b9062e28d44738af9191a1b44572886b040226dc557804711bd06d64fe829113221de44d281b507461b5a0dac9e10d46271c4f5865f11e222b4496873f099e1b444b18373036a12446598f270b6225240fd80c71e2906d60da8d17037a0ef4327843f0a8210342078a1c836b1f2442a86f9036a19e424481fb00da02b4200475591c603343aa89f2918b03344f947558dfe28cc46287550f15238e06689ff1652238a561c77f13fd) (ReplayFast.packedGroup 6 0x153c54b473998661ce20eec5cf03b9326e0508c9a8d7b1af4590414f8d4a053a6c8c0251b29358e00a8d989aaf024c7724d458d4e33a20a2c32302892f7e3338bde9a5f1aac7974ccb8122332a68eced70261344e35c8ef6995f1aec6574c058f3e30120fec66703f92fe60a88bf899f71c5c7ae4ce58a723a4a669c36d19f532f61bd8a6c992f025c72942b78f3a344a033c2b700cd324e51787c114222f7c3d548ff871a23fa640cc41092931de04f80a1088531be38286889823189c5f7c1b70c912f7e39382330d352f3e3928a108f2f104c397879697973efc6334b9b8dfa1d625bbc7050d0e2abe557868880df12d403747878f0e2f3c60e4b378ede2f642c64b0d8442322a585c21b1b392c0e29a868695fb07ec1a74a438436290a557cf8505b70b6c05286e282df12d42b384ec821f1dbc3b687030e7903d64ef89d7021e2782023c04713790306060816f01e928e63ba8a3906912a861f98e6e94ff03544a04a618c0228cc60e82b50f1529764df84c113b1294622e8463084e0c42523c9f70e4627fa513c9e50e4627aa50ec0951ed5282e0098f60923f123c4db44c989922642108c0110421246e0fd8b02899313244c548ef868e07ec52648ed83e600fa474c2ad0566117a431c0d710c5239e2ae851491bf27640df89408f6b08846fe42bd87f60e8a0c1c43d087e0af40c187b491af197c4b848cd843e321a45dc6650cce1eb444f8cd30b8122ae1c3827090c314b41548404834f06740d381348dab0e1c7d944af860e11621e2c4fd12110846009801510b503364bf8f3b15d500de1c68460805700dc4f980cd118200aa0a7c7271cda0afc3a6402b819a17f401b84af10c200ac0a789eb13fa033436a83c512f625241b789c701aa00a447888ad125a18045198ae90b6229ac148821118d612444c88afd0f810f162578861078a053c01b80cd005627e4519829113c21a8c4e3897b146a042c21889eb0cbe23c4456892d1f7a16a42d5848901ae29544538c15050a28bc3e0862710d61eac50882331cd9229e46b8b2290d71c9c3a08c971421218601b83c5029e00ac4fe80cd0f4e27cc4d286a31ce23e94460886090c7033c4354861990227ac4fc8e7112f623c4456892d14661a0c51a82911322323457c826390d60a1410086eb11bd00de0a7802b019a00dc2fb82628eab16142774037806e00ac4fa8723078a1c36786878e850b197c525886b0ced07a62c98c28806f00ac06684af006e07a42fe8a330e1a0a120f4c02b03d200dc25780cd0bfa0a164b989ed119e25044df8ae90b762cfa0f4c65f006e12bc066814f00561b5411f86a30bfa180451985f71e2207a45358307114e1c8c55388cf184a23343c7828515e6189449e42118506289c10841e98cbe17dc78885fd0f4e1a0c3aa81e90e462a9c4678c2510c20a14464486195e626ec4ca88ab13010a162a5896f0c5616ec1424211860e0844141804311760ae4430886303f60dbc57487751669229e4ba89c1146a229a462c96506de24d245dc2831c71229e49088e512ea250c4e0836f01aa2ba43ba82050b6207ec43582b915fa0a0c4c546838c023aac3c546439e1a2cfc4fa42658352190204ccc29131900de04c86430e46053c01586d50da6033401b85f704ca173c55388cd045a276431284c10f2e03ec205801e84cb0264321814f00561b5436980cd006e17dc02689d90e46197c218823f0d4618045198291184a3c4455388a70ace163c3a786470a760afc5cd40998c86053c01586d50da6033401b85f7009a12bc46285cf0d061c8c3518aa7045a298432f838d0862042c51982910e1a0c1c10882650132289c45d88cd962626ea45dc8bb0c4a130458c864902ce235a45dc8bb12de38e42c98c2913092316321814f00561b5436980cd006e17dc1c6804d095e1804519870d060e2a9c453822d1236163c132855701321b82321c14f00561b5436980cd0c8600da341c60114d5190e2fb86431e3a1e3a321c5f713b62284490865f099e1a8c32185cf13823c747a18da68c871cbc39685f713b60e3402688e51242133c2fe89c11a3a04cc09a80c7035e16c4324864f092218ac50e40378c8627bc01580370c8603344ce8f89169618047558988806f053c01586431e2e27b406683c50f4e1e2c3738f8914660a444ce8efb143e00dc01289d90c4a21c443d8d170f2e104c6044643819a00ac32189f513421a0c74287230bd123063018a1a916b0acc15782648eab267c4ba87550772262a453c6a30cbe1c8c59b8aa08c8712bc066814f00561b4c36a86a30bfa28cc3218683076e0fb41578385009a09943aa822d154d1d5649088a111ca267c4ba89c11316197c1b48411062e08143bb8201191e377c5824683805603342fb87a70c062f1a329c55d0e75190e01580cd0bee1e9c519860305662f1a2f4cb4b131912be066814f0056194c36a43c58bee0332197c5d1071603ac0e98bd2836b06d44fc428f85123c120dacb4913fd033606689ff029e27ac0158b4913f10336015814f019a06d4131c9e504b71c8c783878e836b053c01586a30da6133c06681b509a20f120dac921114223944fb89db1e3a197c6ec8b950aca21dc6748e6482ef0cbc33d410f89a2276a066c02b029e06d44f287230f1e06d40a7802b0daa1b4c0bb80cd12e2043c49f85f315e626f2087c38d0ba2))) (q (ReplayFast.packedGroup 6 0x23fc0f98343007e1e84584452f8246173c2e887b5046e0772293c103071a03ac0e88b988a3310a459244f3861a115658c8046846f1b44015823686bb040c026838d025a0c04044834311fd00fe1c6804d1e4600fc03c423781ea192458c8518807f0e34026830d0b0e23ec2788499007d048e081838d009a04cc53a812317c2031c07781af06ba149c11b84f300561152279c8e308ab1334279858f0a5e3c8c03c423782062f84026838d0266038429381cb046e11540204527809a048c29b802b0a4e0c1c03c857d0a6a13da293c103009a0e34099802b01c2048c13688ff03e600fc10e84c70a4e01e229bc35d02062f840d7804d071a04cc07080ef018e29d44718a831e0a14da541c38d009a0c342c0826d11fe13d40f984c7007d238e36786d10a6f2efc07a8649163226e42df802c846f084c11b801286bb01341c681030266038407781230806220c5f081cb06ba131c22ac0ab00290d76026838d020604cc07080ef0246100c44188e3093214c427743598a72184a091c38d01d604860e88bd282070d6436886cf071a04140818e471ca6031c075812106ba115429b812309022a0c02345378afe161444984270a6d048e026838d02460d640818e471ca603ac090835d0da21b3c07d84ef096a111a1aec3f51e42097c1ae845888ab391c1ac802b0da21b3c07d84549e07131c2774e539c8e0d6401586d10d9e048c07d838d009a2f4c65e81af03ae2efa723c12301de16e429a86d4977f03d45df8c7d13712efe07a8ec7096a2c745df864e88ab011c6098b22888f3b1c023440384260fd47814359820a048c1c6804d06b211542238893098e040c2014447871a0134723435982460e3402680e101d60484729844706b213cc26388931c8f0c047234e538036100a1acc44709323b1403c830706b114de76284af00f114ce2be84f080df186c0374123871a048c3da85cf0ba203ec29b8533069e0edc1fa80f50efe01aa29bc30d0da223fc299c22103f6173c09185d101f6394c29b85329ca7048c65e45378da20772299c04701ea164c2e1806b0982394c78e435984da0d6422c4089812e024c180826d0112116222ac38d009a2f4c27a84f303a214bc226cec51dd201e2201c03d06bf084c11c826a83bb0e34026834906961b5410981dd04da0c04229812d020a224c081803d098e149a0eec38d009a07741af812c83bb0e341a5825504260d241f983f107be1b545368e91009a075c0e5845506be077411d80a7010e15f420184f10ac214b42998f9c8807120420185371d021132064c36f06360322037cb1d005a191c240806e8aaf155c2b1865c9fb716544ea4fd78c163072738ce7113e536be4c18daf12d93f36606868d0446086c7408fcb8a5601e248fc9c7123e27aa7d0cfa113852f9e3818be70ecd3f161118688941700545054fbb929e0ddc49b4037839600da2c6c6cb0b191c4e38987689c37386c2d44bbb86f62eea7d9c99d06d225ca7d8c2a705193ebe110838b068d188e26286229f5b3094543874d0e9636f460f46238c46341a7d4c0c71be53be62458a308d771aec4fa89e50d7e26c235dcef90d7626ca7d0c9b3091e279a77cc6b91df13e4e35389e29f231ab44ed4f6d948a087c03c4f6b806a2d723cac593172a2c646838b23195a191c324853f030a04343ca4f6193762cac4d54f5d963226ea7adc385009a0c0a6aec8fd1aba23e27abc04d09993cd64f48cd112c13cbe55589e897c30e345f04f2d84361a32794c51f0c8d3c9e02784f08d5f088c64344bd8aea3e5c357865f1df631fc34c82bf0f8212f43e64d6d9e261acc35a86fd1ada2542792c6ad0d6626c2791c309043a09ba58fc567163d3c4e35386b313593c36184826f056a1da2782c38b1d213bfe4f489791b36258277cc6c513591aee35d89e69def27dc4b08b2113453bce4c78f7313452c960e58b249dd71afc36089509dcb3abc1d64edf9f320f9c15383b295a32b444754e279c4e0ed26f1cde3138d3b7614187030dbd29fe53f89729db326f44f58f071a0d3b5e757845c9d9f0b3c1d64e939d26251a760c6b116413a9614381708adf261c4c8898b09a2263a17fc2ff0add3a7e1418c0d0dc53a4e4a184d1127d3a16704843e97c71a2c15a868682b7056c0ab8be317ee02320adc093012a056a73ec207040939be4fc86e913d52f0e4bd8979178625c2732c89d11c2247451848dd9132237448c8a309ca72a544f543038606391e11d826c85b30b641d948c18b2e16c403288390929163e27a84f30a5e163a341c8c10d0538fe21083ac9c7306fc4a44e2f8e222e82715c073044629126f7cdc91bba0d2411180eb00f1030e34680c30d111abe3578dee9c4f35bc146482d898620b2712c1bb0c91330e6618a2e9a4f0bac3a6415b8a22056a61cc5930d4a17042628c390f2e21ec3e68d270f81388e3c9878f08161c845c64e1b90c60cda023c047138d3856789899a9c171b3c7484b179a2e2c5c3244e058eee2ca451c4e03870a3b7a6f1caf3129121960088015002621926efca350509376e183821f11fd2f5e2e8858b17ad2ace2c38ab29b9b035c2d54db18dda082452548bb8ee222ea0eec04d03b9369e32280329aaf06ac6ab4d9d8b2a1792271c73f09c536661f48e1a97e717f45f94d958f323bc45704ce38c1629aa13ac6ab04e930ce6198ce2952f) (q (ReplayFast.packedGroup 6 0x22fc122884d07ca3b4409388b714ea007439d87230e162d5461642459256043c66686b500220054009813f117e220c66e836d1da2369c18b88b71ebe1e7460082b7118e216c32f8e7c827f10c4768810f002a004c008813f048a3214665890b06f6102c45b87910e421c8c7af8e0d141620f43cf802b0bea2f9c5ad828b15a21bf436f42459da209143c887210e463d7c5058a93116e3b744478bbe848b004c00a8011027e231c495810f199a3b4421888271032224c043840b09b61e3c3978ccb0e6e337463d8b8301aa334c5918593048a1c1c68344db9da21e3426d8195072210c400a80130022209c018841b105e18dc04244db9256043c66686b51a4a102c26d8013002a004409f88c70862206401882310d36199466587b1146a337226dc013002a004409f88c71256043c66686b51da210c4449808709b63374642839114f22a0c3c78195105608c434d87710e6e2ba463d482b9056106a541ced100260054008813f118e29e441380310e5a1cbc3c687d103222c8a26dced10862004c00a8011104e00c426d8015002600442058cca94f33b4400a80130022209c01884db8f221e4c54c872f0c721f4219fc40b14f1084655e872d0a961a7a09fc13f1256043c66686b51da210c400a80130022209c40c80311126021c5698c911506108439b8ccb18f6337464c8d030eee197c108833f10ca398425f8045107a136c0158c529a071dcc18c831b0f62204c3e8872f0d352a0e7688c850862005400980111216332c45b840b1c1a2a0a642c0150022004c4268b4d19b92b4e09f80150022004c76884c30b8218bc312883d0be622da09fc59f0b3a3b4464287930816043c6668f5f08623b4400a80130022332c66e859b027e20f4569884c990b24ac0878ccd0d6a3b4400a80130022209c40c86390ee232442dd8fce97b7172c6b94bb38e0a3212087c10f1da110be2f2851d0ef5043e087808b1126021c5ed8907085e102c6814b578b3618bc2ef8b570b8110be009801500221e447cd810f01162f6c4838ae71b2610bc5df8f5f176622dc66e8229111d364e5ed8907021e022c44980871a070d841be8bae97b7043c045801500260044681801d17b61044426873b0e461e3c317883d1ac71c2c7af4d03976622dc087808b002a004c0088bdb1237104448d4bdb976622dc2fb8bbf9c1a30b25d9c10f0116189444980870f26102c1b08385164e31ea5d7cae719b92b761f58b0c821f043c45b8ed1002a004c008888715b9281e2c586d109e9043e7688015002600440878a0684570c343688bae821f2efc00980150022021c3bc8bb300763ccc186879f0b161b441368269021e0e1c1154bb39ebe32445df86cf1256133c322801500260044413881917660b941868307003a1cec35687231a6a1d3c5e6874d0aee01e4378884502be28ba5dfc865177e39846164bbf802a004c008803b010e00ac5df8a0b061a2e825dfc7230f22102c56e4bb3802a004c008803b010e2e861c0826c825f03b40e9812e964b162c277433f81220234047833f003a1c8c0468091011e2c4c3c788b70c5e2a0e2f9883c867f12a43658cf71ebd061e00a8011002630b444980871c1a1e3c205872106c228fc3918a0b0dfa1b7456d851319ee1a3403a86cd02ba089419f83ae82c319141c88ed1116e30b45aa8a770596187c0088013002a209c0188b910c92061c50887e7090e166c0b085e094f701cc1418e8694eb1e6c5ed4a3f8e12340a503c8bf024e3d7a48dcd0f10991c2e20581710506246c77e80790a121b74606870b1ac5246e20580751e6d242e00a80130022221c66548ed8dfa2732471c77506de0ce246fc0c701de16ac4e345d780ce05fc346853508f63e8c03c454780ce1a320eec5950efe1dec2d482a302d6148c3e087b700ca1f7c41c88570a8e175c06c832d03ba1dda2ebc0050166175a2a3c5950b52148c24786f68a6f00140588d9d186e14ce2a384fa8a5f192446f899c817f23ac05f8ad08a4f164c4dd4519936a123c4f444e98b262eca272cd6f12160eba270ceab075d1156795807888071bac735435d844601e2180ca4b0e9a034414c824106a107766c986f68257019c75e4129923616b2091c9c71f7a16b2081c429147d022603c8913174100fe29381230b9e040c01f83f5011213a42728129074601e2094c38d14da02ac0708403110604a41fa838d1e42097c22c842914f60052044c03f07ea149c09185cf02060e340268089060e0c0403c81dd01c2100c441823702560954214836083bb0e345364089807e32f429388ff043a01e41c6804d04da00fc1fa812301c204a447680890a3208da01fc103071a00fc0638b99035e1ed409185d103ba1b4401580f51826192211bc499002a131c29941dd807e031c0ee403f871a382c081804d071a08dc0d7812d01c2048c2e7835d096a1154293838d061a1b4447d803f11fe006c476435d8246173c2e8838d09c108de09185cf0ba20e3411b84b506ba1ed4270c455061a23ec11684e11632270a270c52f0d4e3b621aec123046e138427284b50ba20e3402680e102520d74503853704260d0c02084c7002a1464136830d0f4210a422e451984aa146229bc5cf0ba20e34026826b11fe08b41868a010a5f2aa476c4237846e13ce3678f04846f048c297812901c2149c2e785d1071a013411b84f304da) (ReplayFast.packedGroup 6 0x38c04640e181c20232084c159011902b6056808c803300640ae4017802e04221b8c3711b1d31264a6897d1892262a6f8c5951a9d3676382868113a61bf46ce4de7870604c26cec9f71caa27fa506c04d141933963c78d491f0129b60638dbe94c3031c07d81329237277c4d181bf128d1ac63588b7a91cb118c6ce845c8d031a0438286fd16823e1a429cb3f0c5229f448d46818e12223a307cb0b01ca0d22152c593151d0076152897507ea0d1c0fd8a6d0ef227d43b988e5114229844c5831f063a33943078b011e5603a47a382910446257400e89e508ca1b043d886790cf6214c3404ce593820a944ba8a6d018e2dd2530ca610f3a276c4fc84210eea371c50c82a7027228cc4e7861f0bc10a9618b898b07ca10844398dc7027233943ce89db13f2379c1528459035e3c743244de794662c044e789c10c3e30da672c42107ca0ac43c54a6187ea1e2c0be8a6112260ad450d85390e3e339430942b18a72117422d8179056201e26e7c6b512b936761698eca8f2b061c3ca4b5d93623c64322810b124223944fc8f1d0c8a2bac2e3859f157a3d340c3819116b9364e0778f149b1b3aa46b9c611178d337e63689c0913703bc6c5419d88c6116c0ce889a8e372c0438d8cde9ac70ba477c8c8299e738544d14cdb9d262522666c6f11b19196632c8c269997166c4ea4c8595d6254263dc09501261cf262dc9970822260a062c0c501192e7e30f89d8820f264418b897a807b041c01e49319fb6271a168c2df05a21d9a45ec1d70f3e118a21cc6cb1c5d0abe15784390496253221cc43912aa0abc4ab8c170842186c2cd88bd1b8e25843bf85e1076e04e41d848bd926222f4144895a917b305c210843906c622f2498c28712b522f64aa823d06c203ec24389628873305c157894b04962534498843912c2258c4ab88bd173e17ec7448952973f305c157824b129a10845cf895a855714e403382aa88731e6c21c4931855e255c4b1862519e50abe4a5836f1262305c1b181d7055e1e7c4ae8c5b12c6225c4a68c5307c2223c72a895498a7116462982a50759314e7678310855f24c40eb894b18a6316c230845d055e0c446e0896318b6225c4a68ea512b5316e2108963112e2532629c93103ae314c613cc2715c1314e49881d712962584629845d08422d344a64c539652258207bc17b01ee005c11e4c2787ee309a616c3051de92fe6333877703d61a721acc3590f152f860758cda9487006c5214bdb861e1da25dfc0eb175f0dfc1a4403180621c1452b800b02fe3f32072c0e501192e8e38d8fc495a70d741a34ad18a5614d45d94a8b870a3b6a06ec11d023e02bc06e47358e661cd40084a838dbe15743714a798a6a16e2505c42b1bcd281e6f889a486031a946d886ed060124ae7eb808a923f2cac4b442ab875e0aac0b9807881cf039c046491b8c563ad2272cba309c9242e0ba81da920f0a241d948c78e5e105c3c848bf8cca316a45bc6890d0e088c255807891070ad4113408f811e272a432c77b13fd216e212801084bf097c231408f8d72273a046c08d011d02461c38c071d8a1152047c091011e0042426c91f1e1d20f6757842508bd20ae0eb85d117c1209e5088dd9145d20663c789fc8e0f0a94188467d8d6a253a26dc5d1009a281a222c7ad191e119c2d641878f1e0b2c3c94161871a2a2a09fc6cf1569043e2ca8e5e82031c1434385350cf9022e3068bc680772c644dc403187d61e2c52b89130e3605cc222821b071d005630f8c6680270cec19b816b0546373a008c01500260044768813f011600ec208884d006222bc41e81010c4a22dc08788bf12361cec6b1410f9ebe005400880130076102c09f808b1da2104442680310202189445b88af107a17d47e48bae82033f64018c0150022004c01d813f01163b44208884d0826105441380310e5a1c8c3c68a111ebe282c40a8101185a061c42d8161116e246c5ab8dd9120d040600a8011002600ec205813f01163b44208884d1ebe1c843918a0b1dba05c477e807517f235fa020cf290b5100ee00a801100263b44020803b14ce1e445498a0b116e0404706883d0056043c34984bf1c2221945ed88c6821f004400980151da2299c3c9879115322a4c0808e0d107a00ac3978827006218e450888b71416010401d8819021e21942c58bdb099a231c2e88e111d8e31ec333866501fa1eb2087ced11256043c666813f01161ad43c8872f1532005400980110062209c3c98a67152618e43e387f11c1a20f43e688b710321c2c26d85f3118d136e1b98dbb1a96070c3e082ed088104060098015002220ac463892b021e333435a8ed10f221c1c34b8a93116e1cbc5338a0b15321e4c0208827007600c470686391d8e20f43e380b900561f8c080870b09b62192415c92b021e333435a8ed10f221c1c34b8775002a00440098a93116e1cbc3c98a6714162a640208827007600c470686390b8a20f43e380b900561f8c0808bdb10ca1c2e02285ea8e0f1dcc4958ed1002a0044009810f199a1ad454988b714ce282c020803b0d3a1c1c4638e0d097e20f4432802b17b51c1e4958773021e333435a8ed10d3a00540088013152622dc5338a0b008200ec70684bf107a219401584db8b16091648784f0827f3d7c0098015002204fc45f8245109a0f9476884db14ce29d450544db9ebe004c00a8011027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc65080d70e421b3c0fd80f9066e0bc418c8ed18f6e1f143f587b108d2319266bc6470ada335c2ef4ecf82d205ac08f4eb5803632aa742c21f1d3138ce4e7861f13b537462c28d67894e13da0b7cb1d0902191c0b78d06814b31bc38282db0d0e2b6c253849d012e02946554d61941610b40084a2d81de28b2694c1cf107932ae36f86e30aba144a509c3ad085a10ac00840ff81fe03f45094c83906a1252094c1290cf53166244867a989b03940624c3187aa34a46b34b5d96ba276a542c427002212bc11d88b4945b0d2c1118a8506910a663a5875105320b0c5164bed8c4a26925e7c4bf13252e862fd8fc88c3b2c041fd8b01044618741a64b7389461a3230ecb010446184448985b70d1915a630e85690c8d01a603b871900d10c563938bce85c30b8418a4aa5927603544dc489b913627ba079c0f30b71226e23c89f289fb166c31880ff0b8512161c5889a88f304bc4ce8f1708f21a8c0158877139a3a4c4458c8288f313f44d78bed154a27642c5812f133a3c5c373877908f238147518b7310ee320c20a8e090f221104390848496e704bc445899c88f32a944ec812f133a2dcc1ba847912812a96097899d0e923be45c88e7f15492dce7c9823f1e2e21dc5b9812f133a1d2444e8ef917da1cfc719888b1c7628bc75a880d1c1231325b9c12f133a3c5c43b87491df21054552c88b1d6911e627e89af025e26745f6836306d225cc1afc04d06be162c2e88bd709ee11e4070835702651cf62b0873c85931a7416486988b67105474244fd899e27bc789812f133a3c5c44e84fd1e2227cc4f18a5f17261bd44458a3088e70dfc6be412f93de2dcc2d9854f154a2504239812f13b226bc77c89f313c635143158eb5177a34cc3bf8973131205ac7ef8b2f137d16ce78b84731e2616ca5b9c4731e2626bc78b89f314be11cc789812f13b22e544f989e31e2e3c4444e8ecf08e626bc325c64b0f252a9678b84731e2604bc4ec89af1e2222744f18b7313e62a945ca87930c963b3a552c4731e261de409789d9135e278c4f98d4516e6247478b8f11086222745f686e70c3e18ac4e68ecf005606ec699877f0c9e05ac2b38ba10e421da4186895b1c0a2a925d0cf11156e1e425b9cf1714be27ca239cf9308e518d6071813288e73c5c78889e3025e27644f98b91099e227477c8bed0e7e1bd448e84731c1228c40b4877e88e735145c884730c561f344218f9e88e72e54618864c85a3186c3bf82a30b36170c5b9864919e21ddc2f0818501721f041cb8ee282c31e7c18682d0825f2fb43cf84311e2e1b9c4f9816112b63a8c7888877174226bc2c5812f1ac21c843c787910d3618d41188c8300aa34cc55b412f97da05845d089af0b163a8c78b89f310ee04bc4a0879f0dce3a0c4df8c59190618d43c78473195518d637381950c6a1e44655c9cd0e4200ac3b24c839e2e3c4444e8ed098b33a0c4df85931b612e8675187791c0a3c5c4f9887712b604bc4a08bed0f3e3be437384cf008a1b5c5d082e506160c1423e82510462316458d876498b30a842b385890b06320c03c80110cea057c0c088dc97433c5c4f9887717da1e7c77c86e70ede1d9c76d85890e420aec170878f0f22065475a8bbd12e60dec66142d18b1631620b0c161039e2fb4097879f1956162c2c189af00a200445f682d1005637444e642d1861a1b9c1688ba09ba339844f94cab97da0c344f9879f0dce3d243b78721005622bc4e6416197da0c343cf816116730e04230416188162fb418689f30dce1e443908f490b06109a097cbed0f3e075c59c89bf0b9a04bc5778e8319560c2c2c18dd1084e05826e8cbed0dce1b5c3bf87671db60edc170845e825f1b9c5f6879f0c322ce44df89f31ba21e3c390812f1deb3584741412f8b9a1e7c2c4858b0b061b5c029876706160c1403c8011035204ba6e8c6e717da1e7c0eb830d02c215542134b399ba2186459c89cd13e611ce2ca8ef90f1e1e4c0c38c370bbe06342a484731d692ce630c8bed0f3e1b9c015863f0c7a27cc008830516721d9a6e8cbed0f3e1b9c5778dd100563bd41858edb0ece0b847354ef5911e37464d78ef51399313617b844091c30edc6e8447380aa1dfc0b285e30bc211cc2a484fb11c2313277cc6f313c53bd62ca85a9091e278a76dc76717b21cf275ec30b1d053ad64f186f51cc9381675a89f11d7a0d8c7028ed9965235f2702cf17137e164c7024ed193c63b3e37a891d1461397631c8e5c9d7b256c4b9836d13dd109e213842900213ad64a0895b06ee27ba661c79f1d8a117422d81d515ff0c2c03c486b8c8e19242908afe8e4b1c943a08cc310d5297e3968a5e9d530e0c45e4e938c6a10543c94e8783ae1e7c0b04d85963216a451a8d849ae706443c941b383661102095c12b1ae539f610082051ab139ae0eb838308c1397e2a782c30f99394e2ca85e10bbe14dc0a1808109f5391e186858b0da21dbc71ec6ff0e1e1c5c38f4e2f843e2b826d8c0d30b5528c66ec8d451461363e37683cb0412359c50f4b93882a2e4a6b6c72b08261e42649c62b1c12192254bc62b1c7907760ee8dbe840b1dc43ba82048293293c24a403d807a052406244bd8d4e12f2352cf1119250c066468a9682bb018c18041599ada3c92074c6a51b610236074808c829b05340464149829202320a9c1530119037e06f808c81c7) (q (ReplayFast.packedGroup 6 0xf1448e823f11fa357406a86811219083e49689250ff21ad410787930c32027c0508441120a18941178914841f028404e89250d6a24b43fc85531252094408e8697045a32d40fd840b0f1a083c4828383169e0d8208ec9250d6a24b43fc8553125232d40fd878f0c322c4c48a811d11ea083c482822f8f3e2bbc1e2420f98ee315c1db8e7311f9047602b8059124a1ad449687f90aa624a4416878f01420274128822f196a1cfc458809f10da2e8c08e80af0b7e1eac34c87f5109e197c37b820f066a1df23fcc92d124a1ad434acd0d1241154e2a988fd1666027449286b5196a07ec04f8347069a0dfc063811f11e9154e49286b5047e028404e809f01460c8c1288d5d0aa61e647aa4553925a08fc34a89151b4e24042a989110c3e1fe234ac92d0bee343c48889010b362ec434a8c289903187c16e4ac181aa2b0262bc3cf18ed2ebe47482249747027404f8377023d2cce1db83f5162f31dc482451f8142028c28f483198de20c45d187050d0e0b6c0528b011f092b0e1548ae0949f0edc05080a318ee24141fa851f125129066c382f4943f197c6894a079bee192232dc1cf0cb624c639a8f4891cb0e2445e48df8236061408f46818d0200ac55a48c18efe1dec1e986f30f911d2e09681310ba2014a3a3c8bd0e4b019c5ec468393821ba44de456d8d9a383a137c6cd061a0e04137451f8dd21d4226fc915013e028c26ec6250c9911b625485cb0b710ed62358ca686b31e746004299896a3b1a130c73513e5097e2fc888f1d3e0a0c2f6850f1ac20ed20dac32d16e906c671280fd0d49053e4fe89f90d72030c07c89e1143e19dc0fd825f04c215d42b681b51846271c68a85db00c2278449688f11826293c32484930362053c62b426193fa27e435c874b0ea20b0c02f8a1f03f610c449688ad11e2193c32381bb036239244a480851422204417a8d9b03fe25ec1fa8389069e03bc46f8c8f138d097e4fc89fd0d72287c0fd867701f210c44f0892d11e2097c03185170a3e31fc794864f0ea239240c482c3010a204417a8d9b1e7e25ea12fc9fd13f21ae433b8a1f018603e421889e1125a22b4478825f040e080410482990f8209844e3886318d616aa130c575115a24b43e288370b4a124c23385fd005a275212fc9f913fa287c0fd80c301f206d64bd816987ea3cf2061c1b513f227ac43280c302d21b9c55a802b13aa27fc4f088ad1826332c5ca85e10de21bbc16886650cce32fc66b4169818627ac4ff886513f21bc437789fd13c224b445688f1138e05a4356825f005627544988ac31b7e18842d4816b0f8a28bc41b831504c1097e373872482d327844fc886501f227fc06186f10dde24b445686470c921d1c3a081af02d225ec12f89491c4a1f1441b8f0f04c3133c640846d08ce1a6212fc0f910ca030c4f586e70f4200fc1c48f0f09021a3452088e482d327844e388ad125a133c0b48bbd0862229a0b4c0d50b562ef4460415f88d213ea061c9fd13c226dc4fc85750d8a03e43d0886513fe057c24084df13d61bc437786e7086224b44568ac31666193c0c481690f6e1fc40e08045022e258c2d889c718263a14061415f93fe1bc437786e713c227f44db85750d8a27ac4ff8431125a22b4599864f035e06243bf83b702d21f143db88370fe2070412f89c70d8a24b445688f10d0e1a340fd815f12c6011423e84dd0a96358a12fc9eb115a16945e086870d1a01144b1815f84c2097a07cc0f910ca057c07c89f913fe1ba44f586f10dde1b9c4db89a506b21a0c01587258d0e12047874683938e27fc4d2892d115a2754498877f0b520efc1e987c10f8a36fc3f2883718ca11a424a435993fe1ba44f586f10dde1b9c4fe89e1125a22b447884a9027e2ad434689630d4600ac0fd837305e627543bf83d3049a1c941188d6b0ada3024310886a82bf03e44d289fd13f227840af89eb0d061b9c58b897b140e030c1ac4a0793c21b144d2822112c6281c4ff86f10dde278449688ad11e21c9258bc9ff079e2b0a341c0f910c9057e0da80f982be1e9c07c89eb006227ca07cc15f0f4e03e44e3812b13e503e607c89910d0627540af8323134a278445688f10b2a16a424485ab15b22ebc3b9831f0db61f6430d8b1697df18845f74baf8d0627545a3c59511712b663318d548d07057c3d38e7082bf03e43d389fd12f63dbc7d2810702be271c4f98bf313d617f468c89d486b3304c599415f932226941dc89fd0b4a2be419c81fb019e057c4f589f304c7295c0808ca10bae1b3c56c415f934a26444fe8c8d15f227e449688ad11e21ae46c7826281f31e9c4f986831b1a24c44e389fd01f227e42d5815f018e0d644d28b47019e032c4bd894907d62eba0afcd8d138e057c06b8bc707d625ea1acc9a506c63e941ba83eb069225240758358968f1a0c6c6893113d61ae44e389e10b5227541c8892d115a23c460a85ab018e32dc1db878b06b205cc4838b471b1e39f47684b47876e0e443bc892d115a25ec5a38df315120a6c441840b08823da471c4cb79262271c2d580c70b5224b445688f11c3625ec1f58df30f160d640fd86e702e6287c5448663081632dc6c14e1b9b1e386c3ba83191b0616a207cc9f30f4e0e444d289fd13f224b445688f10aa61c145f98a57020200c44ea89c712620edc75586a312f63e9428b852b0a6a16a451a85ab0dba) (ReplayFast.packedGroup 6 0x8e445a48c9919225ea61cc96d1bfe260a619c7231b0e1d3251dc0970702109c51d4c2b8e221a3a612c2130ad5307e44d877a8813055c6b783af02fe1022604c9fd1df627aa5f6c7271a4d2f76159821706fe14725d1c21b19dd2e8644586f694f33f7c0778a791d1d2cce5d586de962f1ec43e34b118f661faa2a3c5350a8d2bbe3d586f695db123c526867705420d42563c7c50ded2306757845a80ab01544604ab980aa33b20d8c055036100d601a80551da1077601a805503b903fe01a805501fd21ae01a805510d52ade02a80351b090c5601a80550629214e01a805510a5293e02a80351cbd291601a8055156d28c602a80351461057602a815c888b00d4222440380aa100a517c03500aa377a508c055006a3302413c03500aa209a498c055006a340a496c03500aa360a009c05500251c2e01a80550e1512f602a803509790d4602a8350925300d47d6492580aa34e2490c0551ed51a9602a86a4923b00d4615491980aa317a48ac0551dcd244601a80551871243601a8055183d1b6e01a86da90c7015401a8862850b015401a828487b301541ec48bb80aa00d445d4909806a364239cc0350e71139e01a805509cd241602a80351dc117ae02a80350bd50e7e02a8035073d240601a8055187523f602a80351d6523ee02a8ea091f3015401a8e9491eb00d474448f180aa00d469848dd806a31a2459c0551165236602a80351af1235601a8c9a80db00d402a806c84eb015401a827483df00d40f741ed80aa07b244fc055113d234601a8c8e916300d4635430180aa00d4180486d806a015464f486180aa00d46514813806a015467547f980aa00d462747f5806a015466347d1806a30223e6c0351865002601a80088f6700d43d947ad806a1eb23d8c0350f611eae01a87aa8f9300d402a8a108f8f00d402a87d08f8b015401a87cc8f7300d402a87b88f8300d402a87c6810b00d402a80848f6f01543db474780aa1f22032c05500c91c5602a87c48e0f015451746f780aa1f0235bc05510251a565f689988d23015401a8c910c5e22bc0c38e930f722104683865f0c5e1a442618d3709f6177a340c6b71599154e7758c5d12b114b62e88f26829f27ac32f814e8a3f341c4c0451d81c20d2224cc2cf0e0d11e601a8187172a32c21e2c055150e0f12236cb1913890f166db8ea0866b07ec79e42ab8d8a2c4214cc22119161b3411083f314890946296828910c1002e110800b0d1d0596662821f160100e602a877b0efe177c2f082a30a3a0594676403584a200d401c88f10532236431285c6853300d401c85f31d8e2342128c8d50b3632b2117c2890506054c0a5850700f1083e04a8a12823f1b44707405580aa2492050c3e514e9027e3be8aed0f210276535878a80ff0c341c688fa80fb0f94155878a80f7053403c40598a563aaa02ac25100aa241410788fd045e31dc1dc890118ae24a46878f6480ab3d9402a820f11fa08bc04e809f00b223d414c811f018e0354236890c80b3015405088f90532015e0eb83810ba21b3c0268bd31bb63744451405580ae016403d807d00fe015446e892d19e2245419a820f11fa10844808b4d12521e7420580a111f20e043538a6712420c341e28715153629ac5ee43c5814223e40b083c4866b015c02c807b00fa01fc02a88dd014223e41c0820f11fa11e44948499066a1e7c4904479841e23f411784790a3e248223cc0a111f2027404f8e8711ea047c06a8acb12190cd602b805900f601f403f805511ba028447c8499169a2484480830d08b611841db8eaf039e1df42c486e7126211e2107c0a111f20df419a820f1ec90cd67b288f5014223e4117809d013e0cd448c87b5018e047a19ac8f5014223e41be822f013a027c08f80c7069208bc35380a111f20df41db8a4f12420cd458b44df86fa382a117c92d045e137a28fc6ad1a19126635c851e8533242435983c4845f0d8c14c88f506de0dd447e8905045e0cd449086ad184a248219ac22f014223e419a892d12521264097c79f061a1e442058ac71986116c0e783b70e6a1df409784dd8d9a2ac224cc79f014223e4496833512520c3411787910816330c22d8589076e2ae43b5422f814223e4390822f124208ac48486b3014223e411789210e4208ac1e2433582d20cbe10e8ae085330a64128c9210d5a094214cc363041e23f41b48905014223e403f807d00f6016402a8057061a1e7c74388bd0816108421383b7125a24043a383170d9a00ac46e89110cbe30a41ce85dd0f25083e05088f9023a083c0638b1912190946612822f8e4624b2107c90d014223e403f807d00f6016402a80570f6a2374117820f1e2908be48689090d7e123c6a8420f843a084c2e8804d065e04cc03c80fb06ae161424c829909dd047667c80a3843a3a0a050c92d013e028c05084dd1229028603d807d00ae01fc02a80591cca2494050837711ea0dcc48281271252075c10789210f3e0d8c08e840b16521172107c92d124a1ad4686411d925a249435a8695124a02841bb88f506e6241449686b50f3e0f143c9861915dd028610789050ff2154c494892d124a1ad463b83bf1202315c47e811d013e0284220878d0816247404e82510d2e341c5d8890d17422442107c20f11ea249435a8cb503f62e8c0638e01125a249435a80a1013a094408e8697041e23d45d889111746))) (q (ReplayFast.packedGroup 6 0x287a090c9d112da0da41b6836f12aa24ec67c8ccf132e25b468c85cf024215f466689cf0c6a1b3c693cb49139518d62e781210afa18d2666c5cf0da233322bec1cb0af934664e489a9169a27546098a9317222e5c0c38cc0999f27441b7893b06da25541b48997169a260c2108e87139e1ab466789a9097e27545468723167e1e44566869f0c72199c1638c8e999f27441b4899706da25541b7893b19f22d344c184211d0e273c35685cd00ae333c4e58d158dd20cc633c83310ef9344e26889d49a1b1084681cb4d130533ee18688bc99f326e4199c77f06662c62342c32315ce08944cb830d0f3e1a1441e8bd9002133c60b583d8999f197c4e588518d9e39a2339cc5b13a9115e1c8816788ae27441b48983062e0ee419c843113aa316c31c843d087e3dcc0b388d50162333a22bc98318ce2752229c45308ae0d3a336c77d0542224437b883b0b2633e467886730cda16b43bb81e5016621443d54cf985422ae2678c8910efa0a8433a8ab8865b2ef44488593163a396c58c8715065a1ddc1da8cef8cce1ec2412c8250b2630544488d810dee27546b68b93054a1f12412cdb70f050f6e3db8ab9104a1dec1ed4ced951e396c5634bb7871a037c0964b2f97ca2712554ce99182523de37186df143a157447b4a1199262e445224479992611e220fc085083d045608a85ea91db197c55482c9191d1f365ca86470ef61dfc3e6852111f5238e3f38a968347068c7dd4001800a00042af48df8a462ae22ccc7b5018e33b2269c8911372274406a8b2f13960dbc3ba85970b322edc19d84d3139e33bc24588df14221b344aa48df83f61204476868e89a726e406a89d106de1dd419d88e307aa2edc2cc85970ee222443628d3519de1c1c38a87b103c21a7434d84d311be0c52677c9b901aa33b627485ac8ca7392c17683d10826194c2214c8986ee322263fc1d706fe0f7c210845d0f3e314a310cd5b0f1e1cb43fc87928ae72d3447e896c8ad3018c2b48c7f0dd615cc3a886470c9e0b0c31081bf05ea33ae0428810999b09947ad8010999738bc6374cc786f616242c184271985331667d8ae097fb0c345fe475b88b21d6c22e4cbf8d4e38ec6f58a4a996f0c6c0a14c55843e3312607ce9307f21f121a2c345126120fe3d8883e980318bc32f88d91a5e21dc64c85df0986317a5b1c2f119992d760e6810502692c0e3178a8f0f0a17843f38142827704ec06c87b30fbd157e2af849495df187c3c98187172217840c68a4491c31dfc47085e0952f02c40b18142945303540ee47f187921fe20a9c153075d1e1674981870f91194e32981c28d772a7435d46d38f72212235dc7c51fa9194e3e087f08c2315dc0328848897b07cc11e447b88f61a1a1acc71116050d0606780d715dd0c1e5fd86e0857336b43a08af083b70ae40ed8a1b01e232f20edc2b91602076c153816883b70ae41fa8b010c220d645658f31060e32f436f86e3143a15740ed80111f720b541a08458860f2b2c36f86e31e96194a15cc359159632fc2fe8cef060e0f9465f835915962c0414182b918ea28a43c842b995960d6435d8c0116ba32fc18383e50bfa2c0414886d305061e145b189a91276224467585750e462a5c3a784bd05ca272c15c8c0f043e1b625b1cb63198d1b4e45089b113b6250c71989cf196e315454b83f91c4a1cbc563430795960d645ae8cbf0bfa0c1c45089b113b6250c719898b139e29dc5c88e2518aa1fe41488b00860f32fc183866919950c1e1ac86bb197e2b2c5ae85fd19de10c46768cc719e2092c02886d316020c1c1c0826d045a2d8c63a8efb13ad33c65b0898499df27744fa8b6113a133b64e489a912da260c2ba8723028a1e3c533862b0c52105c3e28f970e9e202c5204ceb8bfa27244d4893b0aea367a66bc2831c7d331e5b089aa997f17f465f4b5d86b22b2c5ae8cc713c226dc0178d14998f331c665cb3f06b2304c783802b181d331e1ac8e41144a2cfa660c191148932fe1ac89e1136e00bc4ea46bb95961a8c60786ba996f276c4e78b5513f104860768120981f1c1463786870956128c2fe8cab054e2c02511cca9115d00263b98319063619ec0048a2297c30db46074121871a0482242c04d07162f842424cb58e8e2042658c7e10f8d303e103833a834306640d081348c6b01341c28265002208ec1358079094a14c427b457d820a2832132c04d070a099403c809b093609ac11c83570c6909ae13582ad04d90996252857d09ed067e60782650c82067c09a45c3870a2f4a092c9b909d203ec2c585d1024a272c2e286cb096a13b4173c4810b51049627480fb13a226e44488ec7096a0b9c2e1861918f2265c092879913aa274c6c0890f9726222c51841258b16174432e8125121e2c921afc6d106bd0e4e4e989d513720e4c656cd7b13510e4e4cb81d7137229cc2748619054a39746d28793030e1dfc1c98a44994f022c4e64ca3824e273264fcf490b0616246948010993701dc18582831d6a3d8a394c7290f9123e647c87c887fb05f41fe8348991f1f1c3ff823498ef22ac25580908abf019441c41ab8356157a372cbab0dc9317e62f84fa82cb1b3c308891302c931ae1098dfc98d30e2c77442b985722c020cecb010616067262fc8150f913176077838b04420d2a62bce3b157130ae2558c2a989f1b3461dc37d1d210d761ae8f3e916b) (q (ReplayFast.packedGroup 6 0x273c4488573130508be373877b13a618342274205840a38f44e98b41040b08144e9822f135205842c5879f020625b45a6898307b60f5c741830b07c21dec3b786cb1936226a1edc22f1352046c3908c790c321e3c4ea43d7937224ec2748ae8840b08bc4d4816112aa162c3cf860715c226e41fb830b0ede1a8c36589cb020625b410389d106da08145748ea9127508be11789cb0cbe274435f8b1b023508be11789cc856f0c3426e422f8cd21e7c39f811b020625b42188891056e1cd44e981cf169a260c212877f076e0f5c1ea83db08be28f428b875706161a14344419b8b161b2c3b2411b845e066c4e9811b020625b45a68983139a2d0451e83ad1daa114603d86dc845f0edc0cd877f13a5066e08d819b139e338c3cf8cc5045e2a6c3ae8ba8845f1e7c60287611e15066e4e6819b024e274a0cdc9d5139a046c08188910ae6260c5c6877b0dce04be36e86df0efe0edc1d7807b850e0a0c11780110a06325c03d411b820625b465189d3025e046c4e7858305ca340a08dc9d51946046a097cca313aa04bc4e7811b93a6040c4488573023504be65189d3025e040c7a486e70335113e50d89cc85cb108c42d412f93aa04bc17289cf0897102c53342e585a6040c4b685830ec21d740088c05084a340c4e9419b884236ba097c12f139e102c53389d4825f102c09786190f262752097c44f08961144081896d0cba196468689d2823710844c1410393aa040c4e7819b198e046c186812f1e92166425981d505c9209667b89cc903f011425f87838e161cbc55687908237046c0cd4621861a0e1c22d412f870e04ba2ccc3b71d8a1df42c486e71e9114ee379870685cb2b544e641038336275444884d114ce1c8c4e5878f032a040c4c182bf8c6e169a081c19b07be299470c8c7f02060ad60608ed48337328c4e9419991221f344e4411b820613a4594810313722eec2d54103820624ec5948f3082070dec6038955033226a40cd81fb02063b141ae80791c32272c5d582b5042e031c08d808c820727440908103139225540cc89a90d9201140cd81fb049e0e4c4ea847d057e042c44885170efe0b941918431076e0a6c09283d90e0e14ec5dc87c887273b3c3bf419b86f62ca41a3419982060dec0cc83471e7e0edc252877d0dce0dec3eb89831a663cfc28b889113aa304c3468621139506660cc8b291c31066608189c9068606647a3821b0a2e272c4ea89cd110e27544488a3d130634cc609862083330d0c085810306f6301c046819906ba088c21c819b084e04947658ec9012638741b0419b898e2a420ccc49b0206042c11382ad139a04942638bb4824b0dec21384591216066c04984bd06c1040e1bd8c0712aa04946be8e19068e24ec02780c703f618147a3835d00f2023444189cb17560ab40cc811b1352126c5a489cf198e3d2459281031985046e4e886c106f6048408d419993a21b041bd81210b9626a408dc9cd008a3b34116811b01f60d84213850d0dc504961f88e8282431de44e883630242066409289b905ea265c1c9895506ee24ec2e68a7887271dec1c989cf0242066409289b905ea265c374881e872704840cc812513720bd44cb836313a21e7c4ea834b12760ddc4aa8cc7061a0244097876b0e0227321a5c6051d8a3cc217ac9d106e60dd44aa811d127504962d2812113a20d2c1c989cb024a0ddc4aa8599139a1204455412592761694274812513520bd44c1889113aa0a946a78d971cba231c3e286f7078e1dfa092c19906960e4c4e582f5130616941b1889100ae13a44ea82a51cba04944e785a794fa1f14492412583ae16940928b2d0e950e4e1a58199024227441c983771692273c66389d512aa0c340cc879f02420d8c0978b410ed504be390812e87270d2c3bc85a5033224ec1c98b49139d0e4e218879f07250d2e3bc82f50b4a0664090836313a2265c1b9837512aa24ec274834b0f06272a1a5c2210f6a08640638c730d190bd62d2819902420d8c17a85a7139608841a580c709d216b424082711399169e090819905ea0d8c4e885a712760dd44cb83df08422d244e7879f1411169e090819905ea0d8c2d389970f0720944e7835f1959169e4e8812103320bd401f81d707be26a4259848f1eee273a17ac9d112aa0ddc1b9893b18fe265a0cccb29024227440cc895506ee24ec1b1803b869211cc063803a833304840cc89cb05030884140419993a21a9c3bd86e90de61bd44e4819913722744090836311221dfc1db82f50cd6123c4ea8d4510ee324c35d8f8d14610bd62d485b1018e2bf42d34199999a26a4090823f139227444488199139e1b143c1893b06ea287c4cb8983012234cc69685170e8e204417a881f939631dc4e642f58aea1ba467f8b0f05860bd23c1c12106c631746be89cb076e1e0a0ccc12113a20d8c0cc899706ea3b6449d4199833210c40908c4f139633344d489d10d7e0d8c32f8b07047e0c8c448810b1fbe35f41bc8983076e207c699877d0dea1eda0ccc363024233344d489d1189e272c35f89d51a52260c1ef84211fda28640cc890a999b04844e88ccd12760dd44cb84df1396333c4e789d50d4e34a44c183df08420ebc698c16d1fd934a64e489d11122349e6998d5b1a332ee467cc65f10ee28c2667c12109be349a666c03f090b173c2424a1f82420d8c4e88375132e29943eb89cb03f6) (ReplayFast.packedGroup 6 0xb560b389d1000a260c125823f13aa093408d89d30862272426786b3139a2ddc36688c717722e444e780850e4615d44088cfc849b046c4e9800513aa304c59f8acb139d046e0b3896d1a0600144e8816712da2724448820513aa2ef45c8811b139637646af8a310e0e18ac70488450f26064471641b5858e29120d9c6dd17f61da208dc005040a273c0da89b9036626a44ea89c917220e44218811b18262c4c5cb82cb198108be0c38a10836b396c0b3896d036a1694448877f07aa13a43bb85ab0cce19941a041b5836a1dfa102c0051392081458989d4840b1c8c4ea419987be0d341a48387044d059e0b389d3064610c400289d5182606620b3c9d5139a04844e7800518262cfa0a4c0af0f5904861fa8a748237001454989c881e7318406b8b7481bb0cbc645408f85062b82002c14912da04844e98005040a272a002c08f1cf60012047c16713a20014079899701ba1cfc117808f1396052409089d3023619144488dbb15c22c7458c829109121c1c38a87ef0fba09344aa82f308822d44065811700da094a126c12113a605244b682bd15c1059e079899701ba059c4c18a2b13a908be0a4896d0242274c102c005139a2b8458e84810d5d052609089d3040a272c3058148840b03cc4cb89d106d2001406e85931122363c6ac8ab6829303cc4cb8457130604844e98eab139a1c143068ae107b60a0c74f850d1425048606e811b024203cc4cb800519c227545c98d6d05a9046e08d80dd0e7e03cc0a487a283df06440ca8b22829303cc20589d518b607bc570411b81e6046c0b38672823703cc4cb814913a6081457083ed07f6046a102c149194e274a0f7cec31399052607989970efe0edc1e983d1077e0f3c219898312da00142058b1d163227340638a3d075e0eb403d877b0902037444886e70dd21bbc4e587070e2a20dc343868d0dba1a8c49781fb0e422554126874f04a60b1c0f784d7029103764ea89cd01e6273c10289cb0dfa03744cb822f159e2b9c4b6422f939e03740798997000a222c10289cb0dfa04844e886451122255435a87490b26396c1528b9319da194c1e882ed1cb2207c33689a904a61b2c08b8c730d0d081606e80f313a200144cb8891111627546c082a5172628c206ec9d3139e03cc1028996800b26e406e800513a90376079899713a20da4117400585ea1c8c3c7879105ea1c8c22589d1000a26a43628d2501e6265c209873f047e1b644dc80dd139622446b58b210ae207bc37388350d0212fc41687710ee61eb424b86890f9e02bc5b681fb12760cec1da896c88970bd4079899714ce10544e880f3132e35b400289a90d8a10f63918a8d097e2b3434f8667191d0f5e25f832d8f8a38842f542f581e6265c4e780dd13960cb44aa8c4f05ea25b2196c0f3132e26e430389d311160cb21dac5cd06fe28b2196c9d1000a26a436489cf065a25b406e80f3132e26e432288910efe1dec1db83d108e624ec02283b50e2a019441b884910fe2f021dac6c90a42351a196c0f3132e0bd622b89831a1e0a4e57389d281bb0a4c5948293000a26a407989970efe13444e881210d7e351432f8a5f1bb236044dc889107a60f3c51887150e8e25b420a8e090fba2044239844112760bdc02280dc85270a4c4c189d3000a26a46878e41139d0a4e00289a913a203cc4cb89b90c8a224422b896d05ea0cb414983bf0c0e274a149c4110d7e2a646338b4b087e10f40c488d505861f1440a87ed1016070c1da83d70dee37ac71d82931d6219e21ebc2c300c6123417b87450e8632bc29284b709fd0ed635f8a9905e6207a196c0f3132e115c4b689b905ea104400283bd087e06bc0dc893b0b9a0dfc08e805316890816687898308ae0812002c9b9000a0cb44e789cb1a263532196c9b9065a0ed438489cc876b3a0c4dc432d9d0612a4079899713a209044aa83730d1a172c079899703f6088c4b686071a22274c06383cf067909063678c54800b26e400289cb03671b2c2548824800b26e430389d30efe03cc4dc860713a62744353865f139a133c4cb8891076e0efc1e983d1079e260c4b6877b0dce1bcc37b8065107206cc33d8493000a001c3ea83b4836711cc49d89d10c0e274c07981210d4e197c2e58997112207ec645834d12aa013c078832d164a12d44ea869d059221dc1208827082a06ca196c49b094a0f6a16ac8910b26222c676422f85ea25b2102cd9512d9059e079899713a20d8c090837306d2274c4aa896d07d60cbc1a3411b82ce25b2081c59f0eed03ce4ea8205139e040c1178ca313a61dec37486ef13960f5c22582d501e60cb47578205139e046c3908a670f1e1dfc10289cf13a2040c4b681950d5a075c08d872111220e0c62988b300ae0b1c753869e865b328c4e9877b040a273c37883f71372040c4b6877f146a0cb21fbc0771d050f6e6218caa81e7040c10289cf139a1ba41eb844b0dde1bc408d810312da195c59483db1d060a0c76983b10aba2b6c07942d5820625b408d8205139e328c4e9877b139a1ba44e583d708961bbc378822f05aa2ca41ed8e830c1218141418ed3076232ac2ae8adb003223346438093039e3b2c41e43db927622444dc8aa50b56165c26985b1177a157a16ac103023608144e78ca313a61dec4e686e913960f5c225822f03ae2ca422f845d05aa0e346e08ecb1da6157456d8c8687af)))) (q (q (ReplayFast.packedGroup 6 0x27f20cfc8cb1149056e502897681bf0abc4af402b982e259c1b78937010e08ec2e8804d06c63e94015836101f63b1c4ca8851012b181c679402b88160b4c136802b04bd021e04a815b06d2021c4c986b31a7e037c39689a481bf02540ad8369010e264c359836f097e2e5c57587710b3e0b247d28d73124102560ad83690d29021e0ad8369182e1a5404386d10489021e60b815b06d20dbc49b8363033e08ec04380fb020a224c34a81a10489021e0ad83690d2a0914043815b182e16041b4836f126e013434a8363012a0852043c19f182e08ec043815b06d21a5406f82459fa226920d3cb3f1349037e0ad83690d2a037c27f8b4d034e10b44be41a789fe2d344be8409000a166c470419f82b60da460b836f126e0d8c0cf8f5b034e0d84122801101be10b427f8b4d12f909161b18c1702b60da41b78937034e067c0268695012a160410acd0b0b9e26542c985c1096a09120e3ca330009069e0cf8f5b01f6041444981a18b021a5459184b10b9e26520cfc04d04d609b434a83131c0e025c70180fb1646171c4ca84b50b9e163a0adc96706ea24cc691819f02b625a20cfc19f12de0d8c6918b9701f60d842058a9312f5067e691822d033e25a43598fe4833f259c1ba89331a46056e0ad8975167e3e920b7c5f10009037e1b4836f126e1a544cc81810126305c1b18fa50176264c0b785cf132a164c06f899b0cbe23c40028c2912fa15144ce40bb8d6612fc69e80bb0e5a1cbc65840df8b4a1b344ce83590d9a31bc10a8cf7020a3db40e380df0ba605f468e40df893a037c5cc416f8da23d6c026816f1332067c34a84b10ace16043268011035e04140d381a1035912c602686d1096e13d404a84b5169e342a0b7c6d11eb601345ae858b17ae1e64258801082b7305c3688f5b009a0d8c0ad852502de2d742c58bd70f323374258c5610eca314478686ff0e3d05be1b18c1702b614947d2804d0da225bc69084b112e61bfc0b7896b0a5212dc27b80950e66126c685847106ad14a62b388708a4b25ec4b985cf12d617444b78c170da23d6c1b185250a5225c447880050a8b1bfc3ac8011085a3c6a294c04d0da231bc67b8439042a12747b6835701be05e409645258ba212c669188c882b7259c27f8fa502b617443af896e82b73e944b3815b12ca12c4208825f9c1a00120adcfa512ce056c4b78d21152610dc324415b92e63e9460b86d11eb601341b18b5d0b162f5c0ad8cdd1e1a131c12f840b1c1a13964478004896325cc60b86d11eb601341b188c91a462d742c58bd719ba13dc26385f5173617cc258425f86c62e341ab813301c613920adc72112ce25cc7d287910f1e2d2c457840b0c322594002815b0e6a097c5e1450d96b212a42e78be9157d13fe4bc89fb06d2268a274c6ad0d35137603c80e51ef61b54113412f93ba27ec4e189fd114a3efc68b8a81131a04bc002877f07a2137428b86f7192239fc0c387c489bb10c40aa8b431f9104be4fe8a81131a1e4c20588af0e42388c2c9869113ce1bf409744d780761512269c5df0bca063c5bc44d1898620b41648730896f1b447ab44b38da201342e884cc88a3114436f44a58e621ee442f449786ea2522246cf1f0b81115e4ef891b0c9111562d485ab01a624b2227c5cf1cd10f6e4be896515ce263a19ac3b7066907d60fa8fb0879f14e429586e0847b0a1c11e429b87f21e120dbc1b7082a10fa139c0250e7e082410082071172165446e85a10b46203c3d687b30fbe0a6c4c889a5077209cc19c81bf037a036a14dc61f14ee1e3c3968785102625f2149c6e30dbe157450941f186d236aa052c2071b362f8419b816b080500ee3838e28800b02944cb803b12da0014149407b8dfa1b7c5ac86dd17f63bba002c9d1014a265c01d896d06d20f6c4ea8005139239fc5c887490f92201403d865f05360f3c18c820103e23a7413b43cf93aa27440528997007625b414d8891000a272473f874900f6197c5c38103913e0c6c081429b93a201ec3538005139202944cb89d5007625b473f874917221f1c3f0877911220f3c3c78b3f0d2e0a6c647844b91b202ea14dc6a70cbe0da418c820101a23a7468b867b0237148c48c407b800a272c609803b07b6260c4ea87930f1e2cfc2058721139a273c71186ff0dbe362403d83af1d5614a4034cbcd0d9a01a201dc0a5132e00144e4803b127606fc4e8837513aa224414d84130236274c72c83dd87ba192208dc9d50536102c19183db130630e454483cf0f1e1c8439189cd139e388c08d429b800a2724052899713aa39fc01d893b07b61e4c3c88a9908960a6c4e9444b814a265c00289c9037e27441ba89d511221dfc1e8844105860f764828e770ef50a6e0528997000a27240df89d106ea0c8c3bc8441087e0b0c527829b1016208c42183dd00c205ac32787451cc615e221dcb2908e500ee01d89d3014a265c4ea80050ebe272201dc37f07b6260c1f5803a886730745df845487f70dfc60e8bbf15a50f6e0528997000a27546098c66879f001460943bf8d8e094a197cc830f910bd63b8866e85ab24b42d4424d8d86281c024843b04a508161d682831601059e18d87b0823701ec6c440a58236274c052820507ca29d44e640a5814a272c32f816712da260c18b824d09d21dda102c205139d029608d89d302ce260c002824b05aa26a436780a51399) (q (ReplayFast.packedGroup 6 0x21c40fd8c6e87db26447b78af90d9a07ec63789f284b309cc447870f16b217f4447812b04e6221c30d898312161e4c45789111c46102c39083ed1d560fbc5fa8bcd0d9a09624c1c61b12db2da44d741678632059a443c5fd0c0e221a4aac60704e6223c095870f12de17f40178b5912d1223e303827301f21e9c5f9871b13121044447493b840219ea48dc3cd080520960de86a084e7209448d89eb0256041c122897b1322269430389fd15f203e44f082730bf9246e48d89a1104a26343038bca923b12d4476491b8256181c04388250bfa232470688af14b6306c459891b1a3625f248dc2cb1d2600b42cd891c904b181c41289e10bfa166c30d891b13e5244648887929237363458087890bc20a0c09c83b2904b17f40958e0d115e246c4b982cb0b362ec4412869313c62274497cd59020524b623785de923b356432f8102916722cc4cc491b8bfa2c041f68e0d1223102c102490b805e26da480c5070db9204640881570e69232631788c885c700ac1ba82e2801f003c49b48e78c5e3392470c0fb090d06b621681ac91bb288c4bd48d586d200aa465c31f0f5904ae75d812a918b26dc45cc02f13c122ce4f08411130914be0f2835089f338344fc412b88e6181c297812b0bfa1e9c449859b0c5e22bc2ef872109f23622455c6a713d5224e4f089a51b8a2522448c59b1c1a18bc6e9488f9e9a03e2443c9e110ff39844d5452f88e6181c2fe89d90c3614ba438cb9f1e110e9e1d38e0c90bf3e24457485b8d2a1e4c4d2400f926a003c4a4483d86e6255c61e894c906b26941b98962904f3af47354825832a39121ccc7750732178200dc01b012e140414644638be21394762830b0e06196c23148239d6e023240fc5090dc520460a8880f17920012407c5110db91fc62848dd68fdf2a0c3f0c2831da60b942f68ff88fbf31042d847d583ae1ecc17284e507c212ba3d9c50f0c1a1392395ceaf02a51ca639587288f471b7476e850900f11e563c78b1f0c8d1d6e55f81d107c61d6a0bec5d102fa2f4a3c5c3e11d051d8631586290f1a1d3c7cb8d8719d60bea3acc61f08f11d3639086dc8363186c0d8474586460db406f4241848212a43678be30c0e1d144f9474386de25244a18903127909063678e690b961d0c12080c30e8b2aa416e47438dce030c3bd8f1f05b91c7e367844e8e270b941d747099b7e17ca370c37f1bdd1b6e6aa86da8dab01dc03985da89eb17d403c44cd89ea158426642b78f3e0ada364c5f10bea2bfc3cf8bd90ede0b9478545af8b1629222b6c6cd0f3e0c340e78ab110790b7e05885ae84d31e7c5fe86cd061a15b40288edb05be09a2362c4391c562cf22a8c49d011214560e88bb688f71b3423d81510d0e14d42b8447b8d9a05bc301860108f6145447380790aa20c2438946c38f161804755469189461a1a342c61f0f990b662c38d66841f0ecc16c81f48127024c0fa820e8ce71e2c3008a6a8cdf130c683466d8eee30dc18e89008cbb032c2a2465983be31aa32bc7891471194e68389c48ca306fc490464f8c12192e55f8b588c7b1654328455989fa24ca12fc32306de097c5a68946812b1d34290874e8057021c60b896706de24dc015809506c618f44c986d1009a136c2e8858b099a158478689a50ab23a0c68389948ab324dc26d85590ac218bc2f289950b2624dc2e880950b8a267407d8a0d03a62e1231ec08712ce0dbc49b802b1972305c04a86b30e7e19144d2863d0ee221dc164832d0c7f18e4325463d8d662bac3e784bb032638c419641a78d3a0b2464780031241025625a84db179d00ae0158993097e259c65c802b1326267c35681a715d61f3c04a8637134902560c98095159a1a7c3338c8f058e1e444d241a78ee21a6404ac723134900ae4b3836f126e305c0438363012a00ac2e8804d16ba004431e84810c7e069c25489951d8e29842d6463f8ee21dd42cd85e50c2918f62bf84f70d9e069e4d2899b119e267a04ac08712ce0dbc49b85d1182e267c25a863d034e18fc56f8094834f16ec0d3463f8c7a12a44cd8481133e197c35689670cf60c9c3bb463d982e021c4b3836f126e12d42e889950b2618f432f899b05ce2b7a31ec61512ce385c4ca4095812a269230ace1113290576312815c85f7290417d405d80be0172269c77509a5184e31287948b3310842cc445188e21142306c0731d3d176e2ed86148a27176c30940198bb60062084c5db0a25001608480048bf717ec00245ff8bfe0012301c603000917b62f6800482a30544002415782ae00122fec5fd0009141628280048c03180400245f98c7e00122fbc63d000917d62fc80048be717dc00245f18bea00122f2c5f30009143e28780048a23144400245098a1200122e3c73f140100d6011803482bb1c8c488405d80ba05722d1cc49131916661c18c528b2f0f1c3f842658b9e09922c7c381150915e61b48d8e8ae73bfc4fd45718d9a3db22afc6c9191114b63538a4a89db0e2453c434180460d0207fc52d09d9016e02d80fe86bf0dfc1af455d8f3a309a2a2c02712590d4601283508a5301dc76f4525804e2472219c37f08650ac603382b089631e74723444d8d9e376a204c38708990c4e3688f5a85ff01dc17f41598d460562169c7091f890abe35389fc84d73e444ee425f918a2632122cfa513f908ee75f89ee842b35944fd41a19806) (ReplayFast.packedGroup 6 0x65c05a808b1b2a343c047899b12fa259c0b1c65f03d1023e00581971a1e02d40458d950be63a4c3a483f90f922014047841111920c5c1dc829515f1023e2ca8d95130e25946ac8e7b011d02d60458d95006626544b588d5137a2e9c687898108220c5c1dc8af91852319c7b98deb07360ce410080b50bba058c0c14197832e27ca0f5c1930659065e00585f31a1e0e9a095c5951b9904263178fe6811f2b8438485a9052212241a0408b8be6365437f87991a1e295c0458b89011e2b82045c7991586022a04ac721033626ba049c6a712e1023e1598a830dc6175c084406387720c02025cd0f001500665748948801700647e982b900960064031800b048a23546548bac8017002c0d1860b07f5002e36787b504422c340bd87871226002a00cc06300960ae400c87050416023c06f8c17197225da00cc9ef00c6012c7d9836307d62b741a48347034603ac107821b0126147400c85f280c70fbc02582b9099e19140198197115a26944e389f90256264412c86ad0be6294c0f5896305e6018c1e681ef1d8235ac04a888f1c7615dc20686d283d71b3c26f8c6f12f607ec57b40638e4e294c35682f3079a07bc3e287ed108607ac03183bb0e36110c15081c304a60dc408986971d8d07ae37b81eb1cae1ac212cc19713e504ae0198197138e27e44d288ad009619a415c84cf0c8a1de42f989f3025626e44bd86ad14a61c84416820b12c60bcc7218d6b012a15dc4228847102e059c1b286fa84171b3c66541eb9b7a18420cbc9c911ce17ca0c4c6ad03d50616178879282ef1c844574165806626fa094c4411cea10fa025c16513fa2694105816513fa00cc4f589f90d723ef4025865f14a9037629f85411a0d012e0b289eb01ba05dc4c889fd006627e435c89c71f7a269445682b9099e1914025840f1b7606144b1865f105a32fc175837d04b204a20c2c6b90d7a0bcc376404b93fa1ae445684cf0c8a061464685a91b760f344bd8481081a0bcc3e389630f7e012c6528aab129212d42e88433009a1d520c2c9110dd624a20bbc99113fa00cc4fc86b9138e3ef44d288ad0572133c32281970e4e05dc4b182f3079a09cc2078441031206121e6c3bd1b72110a139c7c5124e018c44341779322197c4fe89c71f7a22b40bb840f1b7632fc13982eb820e3842139c65f0d720df4094848904b3124436d86f682ef08fc322872713fa1ae44e38fbd032e22b426787c70f8a1efc0258f0f0922221c6468ca502ee25ea06ec165134a27f406e820b848a20d41ba817787da252206ec39102ca27f401989eb13f21ae44e38fbd134a22b415c84cf0c8a082c604865f14aa017406e896305e608c444789cb04b103764fe86b900ba197c7de8a55115a133c32280dd12f605dc1758df9079a223a12cc41f1b76249a105c39113fa1ae44e38fbd115a133c32281970e4e082c4bd85f301ba39ec4b182f303de1f1420f8dbb110d082e393865f13fa1ae47de81970af205de4e38fbd115a38446ac89cd02ee048a06ec3eb01b907be0f78273088105960b2820b134226345a58cf50417059415c80330806082c4428995133e266c4be85930d722b6453e8e5d0cbe2aac44f831f0c29082e1058c1b0f21082e50089d3099e00cc7f1864517fe2e4c4578d6d151a164c3e480850f8a197c3a887f71002210c27487770416034403082588807289c6a18165006633647f18b9319ca18bc31b87230b26262c56c872f0cbe1f243bb8815063e227c3d6848908ee2e0474d420b8f8a210c201871b092236f433f86770cc6082a376c6ed111f025444749278f921f1438384030922249a43dc87b115e35b454687518f9220543e3865f0b2635643bb810302ce12245f5847682cb1d440b240bd913e02f42f0475199ea0e440198751132a267c4cd86b91a86197c77d8877036b164c3c88e5d0369246e72e8a4483d720b443d8593054a35b43e487c702ce1ddc3338a350f5903460f58234814b1f140528c8f01a2246c6fd492f8b7624ba3a8c1650e4605940198f4313ca27040cb8b930e5e1f2440a85f31cf62d5a178c3011695082e3a88b7b05e2082a4e9c99f1696262a4e8c489162d273e18c8c8e939b122418d81670a8a1f1c4e5c1ef1b75265e30c8d08910f210c44342b985720fbe1f789fc811f0fac047829287df265c4fa42e78eee280c52642b987de00cc4e38fbd05ce081415c87050d0e1b644668ae085730fbc01989eb138e27e44db865f15ea12fc15c49c9939208120a4c5931a3e2c8c64a8ad9029127262f988af0e4226e653d8ae087df265c1f749a982a201e24cbc72302c9260e0b38e1092ab17e4008491192522434376888f8c221d3a443c4030e3715dc48687508c0f088436c43ef80660fbc0b289c10f1a2cac4d843ef89f217ca1f6c60b086509ce3188185830a2c8a12cc5771ad508164f98f8902cb22bc2f9412b95c21c241118fa8806709cc303803302561c145f98b590f4d00ce303803313ba17f401789b2825700cc4f7406994f62c02019c12b0c0e09cc12c8967134a01a44be8033040a05944c9420584b2181c4cc802f0bf901a612c860704e61c6c3d38999134a04ac2fe8b5514ee1c84205899d171a081475584ab00d10966139888f0e1e2d6412c895504e6223c09586070bfa0fb4095860704e60fbc00a802f12fd0fbe0438ae3130a0ee401986cd066e))) (q (ReplayFast.packedGroup 6 0x22544cc89bb12de3a4c2ca812b146a16a424086870d961b344d5895707f21d246f8848311f104e6043813902fe03cc4ca417f8c3e29dc749801502fe25ac4de8b91164e19243c281bd086a1f9c3ed865f03061dd42f741838bc232dc3bb4139912a26644dd896f13ae3a4c2ca8d59146a16ac2d4886309122be43d887e90c5e0572058c0151319018e018803300c6271c00589e10b2a012c08086ff0b52120405886870d96242a058c0310066018c4e3800b13c216542d48b19115a27ac60a84890272264456c861b0bbe30dc323853d09f602c441f41398066002c0318031138e2c6406383eb06920dfc44940638062002c0198063132a2664079c61f0b2a324c02085a90bbe061c1fc846918bd018e018800b006603cc0318031001604e44598e0c827300c41f5889081e726ec53b80150816260454481391589018e00a817e80630404025800b0066018c10580310306092c079898c8307082c3668b770872180c2b840f38066012c0808063041600c40058087132225f44c289651f5630443cb898101e6220479d851f019a010431184c30d961f243e3816718de1c1c0fd8da8806300c441886cb17e214247c286af036d018e031800b1f7e018c4fe804b0202082c3e1406380c6266c02589a500162664019865f0d4e21dc4ca88850e7e060c34a810c8307002c42d406380960404105873f001600cc3bc8063115a271c4f58991055e060c043810712f607c463083b90672033c14289191f7a30520c1c00b00c6278401989c7020227ac157804b0416264419181970306103c20681ed1a2e096410e86470a862aaa0f6c20b13221034207832313d60abc32f873f0ef2180c3008079052207f4555854b03da1f1410e8817108601840de86f915e2281a0fec54f0949065e031883506ea252430084328307060c4e381970f122c9c4a4837f033f2cb41a4419793d60abc65f820b132207f419188ad0dfe1cfc3bc819f18122aac2a58627043a08c41198196833f060c390880f0c0618043c48079033e0b0c22081bf12920dfc5ee8346833f153c1918627033d018e02581010416002c0198063082222cc60d8413082a22044c08245010e2594104c0f30cbe1a9c43b8e7d02c61f1c436816704123162122c20b08222604208820b082a104c7d58d170489096668b8c350439091632f86a7064621dc10ec6030c0233240cf40639526018a0cfc7c50fb2067c43086f7182a32cc17c418587720612031c2450016275c00580330096040410589850f262d2c10e808700c625ba10ec1830c0618043c4807904b20d8c1b98347043a255a12cc65f197e0964293877684b30c7c18e8775112a195c22a837f127909160058033152626ea105c6ff1022180475583b3050606de3018078832f065c60a81b683fb06f41de843e836f0d4448c852c832f197c4588909109e14b433d84910df1058e32f86a7172239f43bb88d10f9104064f981630202002c43841659376265400a898082c727cc1c8810102ca058c4ce817f8c3e0a6c74987e702bb16540ae4101801627cc5c583910016276401989bf133a27cc44e804b020218940cb89731a0e345c26284c3097e26bc3cb8c1102fe1f243e3895b100a059c1b2827703fa21b20cbc601164e1b844a0417f8d961c3c5bf817f1aae190422485810ed20c240e3417f8e1e11ea080c10113e505762d58a97186d04064ce89e300160404019804b0e7e3c5c4df89d90f2e29742c98623165630540a4ce7f0eee1aec05c86510c9904360c385931cba13046838777182a1f24522831f063a052449084450d76043432641018c4a058a047cef1038d012e00580f90f4e04044ee8197011e05745aa804a82bb057400587a7011e295c0bf8031020200cc7bf81b707fd023e08089e70066270c4fa800b13ba268445280f91f7e023a0f7c4150826249a0cbc10113ea002c39180f88203057400587a701f200cc0cb803114ae05fc1058721020226644b38b55009625f41ff8da7036f0acc131410180161e9c0ae819704161c8408086a3006600c4043870514ae05fc1db80f903de06dc5aa8b4b00962ffc4c5888112ca0ffc079829105520acc54182630e76168c15d87d11b69082e3828a5702fe1b7c36e82a91f9507be44a81ee832f057400587a701f200cc0cb89951332267c4cd8d4311e2060c4b3878f154e197c31586290f22384416383171489065e019800b01f2065c1058b13001603e43918197001603e4654803319b20574043820b140207143d389e511e209146a4898b0c0618047558bc6848b1cbc396862b0f1a39f46f48cbf10d9082e50081c503df26ec4ed8c75031225ba0cbc15d00161e9c07c8033030607bc0cb8cd916a9065e5c8819683df002c3d3815d030603e463a88ae83d31c1436f86dd11b63e146504025804e008c01287cb10f9065e0c18e7f002a187c58c8c3711c61e120c1c6030c0230745e3415d933a057400580f91f121e9c5a581631902012c4c44163801627620aec99d001603e44f68a01038a05944ec89e30c4a023e68b815c81171ae42bc8d6d1cfe36cc73e87c910da23446e6404b8d86180c489400b8066002c04789c3032e022c4f3804b1b2a25dc0b1898c811f065c047800b011627ac1578d9512f6091401989c7134a22b439f8779009626440838c8d03e228bc72b8918816b3164498408f8016) (q (ReplayFast.packedGroup 6 0x424044413982ba05a408f808913b2278c47889be823f05740bf800b0f361bfc0258721027219ca025c04b0dfe002c186879b0ed6047c5fd8d8882ff002c1c083e50842372a09cc15d0096002c090816916aa04e44dd416980162b2c0aec01713fa005c4f7801713ea1c8c025870c829f002c3cd870f0a622cda0a5cacb001504e65aa89d715c62d1a05fc1cf08521182044c00b0f3619cc38b81c680fb0b9422f406f802e27ba000c0010a4900761c481d101d604da00bc00b003a01f400b8cbd018e01bc58c89c680df002c0b48cbd07ea11cc07889f314362c0415e82a700d30ab45418124803b005c03e801d00d23dbc0a58069002e01f47b781ed11b625ec00583e5003a01bc4e3859518da16a44a484810b321a340e8891280df01a400b807d1ede07b446d801d046627ca034c017003a01a42fe824513e501a600b807d13c225ec00e8069136e1b3c04489c70b2a2ba44a4804d00dd022605f824080d3005c03e88b8803b005c4fc89eb00fa278403489c700160074085897b115a10c47de86b90c4603a432f8c15184628d42d488a70912189c3524069802e27cc2fe801700fa002c00e89e118fa03ec0348f6f07ca10840f68737147a08f2034c07d002e278400581db0b9e28340d786a0803b005c4f9807d002e25ec4a48069138e31b41b789eb02ba041c00e814e80d3005c4f9801700fa27844f589f902fe3dbc08385fd12f625241b786b9115a08fc2b4859b09fa00b463e865f1d3a295426181b0803b03546d040178016007400b80690c3a32f40b483fb018e086c11180e103b21c644808177038d01a600b801d00d206f409c89ed0e0a079c7e18089040904e6034801d00fa04e40f481bb049607f20ddc01d00d204e400b800b089a071a09cc1bd00d2007403e81390496052c1058988827306f40dd8069003a002c218823f040a3e243c787911e4a04e2102c70503ce08120ddc07d13b201f40348017003a1c140f381bb130a08fc0448a7d04d631d44d58791083210f2105c1e70db22dda0f3c7050016071c3008182837b17f4034c07d1caa276c03480f3138106ee03e824b037a2612044c00b089a1b3c0268b7f0d0e154424e835680d3217c00e80690e0a08cc46d81770dbd01a600e80bf10bd005e00b801d001601a465e80c7163218744e04069802e007404480691f86052e0f4814a80d3005c0348089003a09144f6408980fa005c4ed894312ea0074636821d1381005e00e800b002e05a4111820a802f00740dd80170112079c7b881e9801621cc0f68157038e17b413d827f002200142638bd083cf022400b81bb003a3dc40a5c00b10e607b40a888db1226311200bc1bb00fa01a400e814b002e27644b98989062e26fc4a0836f15ca3e2c1e083c30832105c59a8a5b1b6621b40f38e10829706ec11f807d001610c479289d91f1604e459f40898376217a00bc6cf00160e041f2842110e607b40b68a3b095e0a3404482390296005c00f41bb80fa01a400e86691caa0574122824b1efa25944c28935129a03543638cd30376133c39187df0b6228d4574846b0a4906ee4a686c712ca035444086690ef207a44bf8721158215d415587df03763e5c48a424582ba09143678c6f043e071a122c705040b071c3018601119a3e1425686dd1bae28742b1886f02dd01a62fe82050c3e01a416e4205840a01a62fe801d0e0a02fc30e823311b61b7c3908b5500d108ce0058ca10952076a034c01d0c3a02fc03e896f112e22bc4c2872100d108764f680bf0c3a3f0c2fe80690e422d520c1c7e10a1e183205fc705001604fc0ed401d817e002c0c183830039060e05f818300160dec00e4183817e250c4ba81831f8627b40ae817f19bd060e00580bf0702007600e89e50cbe1ebc3bb40bf817e01f448189d8817f060c05f800b02d232f41fa807d177e11cc50d821d175608cc10b86e30a562d6a119cbab01c2089c03b86e30a26144210ec00b07ea2efc50d8169197a10cc109860101c205dc48040bf8016060c1bd8169197a01f410e82331e9a102c5b085fd017e180c0ef40bf9756220c05f88f706c108ce0058cbd018e01f463a8f5d115e17f210ec18300160fd41d1820b967e18bc0e341ed801610846e34183841607b40c1420b83da081603e89d883db01f412d890303d907f67d58b3e83db01f44b781bd130a197c4678b3f0b7630a20dece5502b906de7e38972832f24e41b7896a8307189416e417f801610847618b0082cb13f4522415d8016180c3008a1b00f20a0c3f7413998421d82095cb8301bd04063e380cf946a1ec2058c2c70abd01f600581270409018e210807c80b3164c4b5404b824e002a019c15d146a2c42018c8bf19de1dda00ac34105ea0cea005c0330016012c080803100c601644d089dd138627f405889e70c3e00544c686ff0f1e1e4c390840b02fe060a058c9fd12ee277445280b10722187c7498a3502c90166031800b0062012c08086ff006604ac4e385950b521204067868719421b3446d8f6f17662a0c02c8a12819f271c4f0897b0b2a16a458c80cf134a2fbc45689eb10c62be409c81658b2a16a42448d591622057209cc61b13c104ae0198063001600c402581010dfe04e4095861f14ee1e3c205872102fe060c079816483071144270417f88722f3436681e882570404019800b00961bfc01880630272) (ReplayFast.packedGroup 6 0x1e3c0748ce9032a152c4938c8d148900960058bc30003027c012800113fa10c44e18977001627ec7df859319222d343c981871235027e00580251342000409789ee804b002c000802512d627145a68981013e05fc043409f801600944b589c5137a00044dd809f134e271c5f2800b138a25ac6af8bbd111a37645a689810d7e010c4a98feb0582324c3fa402580020354000809f014202d200acd5f002a009408340158ee6005205ac00b12f221f44b7897b12d21dec2478c930dea1dfc2d88b9102d628c204fc00b0002027c04380b512d627143a281638086053e5a68980816b000405a80d592e227ac00589d711ea27a205ac001013e021c05a80d5013e000405a8e1711850356005843113fe1a9c32f8f1f16620a943c98c2919d2246a05ac087086202d44b7409f8016027c4e28001137626f44b584cf0e7e271c5f2800b138a25ac5de8dd9111a357c383880d0e2a1efc5a689810862010c4a98feb0d820b046a98049172228c43158738813f002c000873f01aa027c44c89e913ae2d344c38ae7177a266c3bf8c1f0ef60edc1ea86e7157214844f58e1f029d027e000816301aa027c00588a913fe277c4d187491cfe08220b1c00101aa1cfc0b1809f9abe027c52c80150d4e041a04fc7730eea1a9c04f4163801622a44ff89df0d4e33a40ce8c9302c506763538431033906be38e8016802b1dc43318661182a00520cec00b150e1dd43b9809f13fe3c7c4ef8793054a043206ac00b12f225bc4bd875f016b002c4bc861312f5000600089e7138625dc06a89b31f42164c35480b4824f0c9c33d40d58002270c4bb89e701aa384c4e1877506520c940ce812683570a44272419d801627ec3c086710b59049e005832706360c6432f89c313f619ec09385450dea0a120bcc22b0e6a27ba093c00b177a27ea06ac0d50002279c70989c281ab002c00089e712ee27ec6af800112ee279c4e181270d56002c4fd8bbd06360c643ba895f13ce270c2a285ad0eea270c06380d5128a174402684db070a04cc25a80fb0b89049e4bb89e70016164c32f89fb013f39f43bb8d5f177a027a000c001137a2e9c0938179138d05fe021874482f3002c446896b138a269c0aec6a710ee357c31f8bbd1461049e000896b174e26f409389c6829f204476a414b913e23b209ccd591abe37643178bbd0dee28c42ef87ab08de1722093c00b138a133c353888d1bb2357c0938bbd021f16742cf810e824f002c4e2888d0139043e03286f710721eac249893a813b1a9c6a288771abe1ddc6ac8e5d0636227c51885c511da2484103836d0b7901be7f181dc800301bc04e89eb0002043a08fc15115aa2042087c00b1e2627a44d68f01001622644f48593192212fc5fc8109127e043c5a689870f3e047c5fe81218be23aba08fc00b113227a42c98c91097e2fe40848e5d01ae353c5de873f0e8a30c455c877a81af0b2406b41098b26353c27584bf177a0dbc6ba80fd09061eac02d86f718620b22000c06f013a27ac0008ea30d46162c08485d1009a136c25b84f7098e2b5a084caf3127d000600584cf13d222642c98bbd023e19943338001127e042472d8c3100ca0d0441c84950b5900065de859306de35d472d8c310001047e005859313d239745a68c9111322bcc06b87490e5e06d434d40d78b261ddc18d831902062484763409d80de0274050cf1301ae197c78981c50142164c6ac40d780162cc44da8519016b197c173409d80de027408480b50d4e035a084c8d50e8a31e426d807f03563a1a083ce7d0141035e73e81c501ad02d6005809d00de02d41b184ff0e8a33ec0338160816b002c32f86a7166227fc04e806f1cfa1ddc43b8e5d016a08fc48e84da816b002c32f88a912c20d6c05a409d80de002c04e89ff115a2524353836f020d027604e86a7177a07146af85931922397451841079cfa035e32f80a19abe2ef469b86f711621ddc04fc31b0a8a280c33d409d80162bcc4a3406f92e201bc4bd408f8f3e0584186822b0dce2b5439087350392027a03ec67b1d360a84297406f801625e443e80591922365c72e8a310dea12e4296404b9cba33b200cc3e300f9005e4f8800b801600643ce804b125627bc00b80191b2a012e00580190f3a012c625804b00162b2c00b404b80160064093806f00160064093804a8113196c22f404b80960222031c2e50022073c22e404b8032002c02581d707061572025c9bf12e631b44a0401980960064005837b00c6002c3cd808f16fa0ff429c851280c7002c1fa879b1e62067200cc04b00c6035c4b9804b00c6041c06b800b0f361c3c05080190139041e4ec80d780161e6c00c8a5715a229aa04ec09d13e502865d2800a813b369c4c440638016012c3cd8063013a00647a0409d8016012c565809d0142166c00c810913d625ec4e381a1020e2c6406b8da3145d042600c8fc10032002c218824b02d10276044804b802e190c4fe40378e461c3200cc00b0032234c005815d00321c3c3668c9d0f360c340a78ab301390066084815d00160c341c089fd13d61a9c09c879b0b36006478b803707ea2c240a5862102f2271c2138a9b023e2f6436889b6806f05740bf859b020e1dda00cc00b061a1e6c56581210096271c4bd8735085200dc00c41698c5e08bc70641398112057208fc00b07ea23ba084c169023e057400581390962))))) (q (q (q (ReplayFast.packedGroup 6 0x27944f581e7944e2c4c4eb81c39caa17920aec00b04f902760058009013a3d4209cceb902c10276005800913d225c45a6809d0b3627ac317878f0e5a1cbc70684311235043e3cf81c2813b027404fc5e500010276005800913d211d4005800913d227ac39f89711132000478389e3169a261c3c9840b0052166c01c40298bf6047c75783ae8027187c04f40098016002400980c3000216945e18401001604e406140138016043c00480010d4e0714009812913fd004e00586a70cbe004c4bc896f12ce159473f80a48027002c3538ce90cbe21dc39f809d13be268c73f87c9002616742cf80290f59043e000810f0d4e197c0e2856503ce2d340ae8991177a37644f9874710ba1c54353865f0e7e07b42cd81f1823e17ec43441ed8eee2954268816682bb1a9c0ae41e98b4213ec2f1409d8b4a1a9c04e41e7821e1a9c00481c50e7e07444bd41db823e3b520ecc61902dd0746353865f10ee37644b785651a462e5467c81c980ca382431f850a838f143c0b7410f801600244bc800b13fe1a9c67489df0e7e2a4c009859d0b3e043c2188a10821f002c3538ce90cbe21dc4548bb910261eb4100852d0cf6148c08740138cbe1ddc6ac831b001627fc454848d1cba227a004c00b0002004c0048bc3169227e42d281399402071404ecbbd1bb2357c04e408f9402197c43b81c502710026009800100121a9c0e2808f025306ec4bd408f811e1792081c6a719d2376432f85650206382420a888b196a04a2081c6a7014b222c67c408f8d4e197c43b8ce91bb215940da813912cd002600085e5011e25ec0528009002600045a689910206252432f86a7061a1e7c11f859b1ab2295427e88ed070212fc05f89b70e6a08aa047c6a7014a00240098001038a1794353865f10ee04e404741c39e92327c2c482871dc9023e04781bd9cc225a2093cd330237356c353865f10ee376451887f90ec5040e3cf878b17f9029660f80138016197c35389ff12f222a4004823f000233a443b80131346040c4fb8a4714ce2a9c3c78195139e0292081c00b134625e4454873f0052197c353887719d22e4c08140298016197c35388a90632080401481f1066e292c33d816b0235040e353865f020623b2087c00b11521ee43e3885702ce043a009c00b0d4e197c4ff8ce91152004c4fb8a47119e299c3c78195125d004e00985e4821f3a7437c4013801618bc457859b0e4208ac6174009824e004c000810f001106ee57389a48013258c75181c50b4a17941038a950cbe099c6ec8d5f0b362ef43bb86f700121ea45298730821f00047518013024e37646af81c5021d05760e280011bb2357c087c5a5177a027632f815d021e02720b2cae7129d00563cf87350eca1d9c2c180148273197c2cd8777063604e2093c00b00263a8c0008bc311ae049c0b241b5981e2e820b2c97b10ee35144a581f710fa0594487896682cb21dc2f28e0d08161e7c21888270ab229120a2c1651c19049e005839100263a8c4bd88d7178600047db894b024e3344240814512d206c673085e4828b172c0a2804f164a12d40d8412790ee35140fb873f0c8a07fc0938969097e2e1c31f82430bd5049e6a28dd910fa049c3bb8145126632640388a310cea0f243be41458f3e31e419f8826824f166c2f240718eea0c7c72e889f0f721f245d88841080e1eb2012cc79104e3a0c213870306161552004c65f0d0220b400440138016197c4ff835b12c225e44548ea3000215cc6688ce910ee004c4fb8145148e248c5338aa70f1e119c0ca8931014a2912009c00b12c20d6c66885230cbe21dc67489790c8a169439f801313462e4c3dc88570df20f2c1768e7900e2009408b82528027002c4bc896106b63344291873f024e22a4218801300161dd432f887712c2334445481b503f226d42e48344836b002c45485a5099e002423381b197621792093c00b1152049c638891882c70c5c537412787860b12074c4510a0621a2050c0a10ec9036e00589a3131e0eac18b83b91696319c58285b30586293c4058ded05ed035636f8be70ece0b3c18740a197f61b7204fc77b0dce1e5202fc1530021009602f820305da0d9419e84430636070c74580da8033075400c4015860a0042000c00b00023d640058001008e009400a80d481171654018401580020094050808b002a002c1b480f50c26030a00ac0a114020052045c00b000200940508a0113ee197c074808b1662308c6ac877706361514093408b8016277c4fb88a90186022c04f40a1801625e45a48974804b002c000802512d626f44e289c1142e1ba44ca8ba71b36058c4a94025801600940508f50833b139c3838877153a08443fe86671ad608d2050c001004a002c5e180a1016a285c67989a4816b2b9c4cf40a1801628045e188d5038a291c4fb89ff10f6027a012c00b086200040128a01016a028444c89e9135a27944f58a27167e2ef45a68dd51a6a1e443a38195105e106c0bfc791020f0b1c7ca40a1816a028401240b5801600045008025086219142678107016a22644f489e513d62d345de8dd51a6a289c53387070f1e0654414841b0107020c6c3888e820f002c00080250e8a0dbc66d85d103ae15f4415804d0b8603ec0638593088e16b425a848109de15fc2c280110b1e01e40bd8a3a816b28042188015013f002c50081c5148e27dc4ff87911e5e) (q (ReplayFast.packedGroup 6 0x383c0d78721039e1e442058b3887771bf45578cf684931ad4359895081b7090c10381e904f6036c0fc88c717262c143598c9115f209242f543b18d9a2dfa180c5e501410a6e5a6899084df2d344bf894d126a1acc64884bf0c7e01143c141af8dfa00520a4c613137d017e218805f0b2a2bba050c1af025206bc1dd80a1029206be0d780a1013219a414d89c704122784456897b04de3dba14dc1af0496028404c873f06020a6c4b7820b112a0f044c2429b814206bc125830101320ec414d8369002d0ec605081af04960c042188612860302644dd8981137e10c40b4805e85f327bc37e830d13ba1b347df8794835f028404c8669035e271c10489e1115a25ec5a68ae713222694137cbbd05861dfc15183b713e61cfc55c85210a46191c2d486190b2a09ba0d7c1af077602840d7814986020be4035c73f04861d24020cb91054e0b040358d0716561e3c020869302910be604c86690e7e1dec5438c930efe2e4415188f512ce222c3a487c515721f642918e770b5216c40df82f886030c044b5414f829e08720d7c0a101321cfc0d78043150e0ec44b7820b07830ef44ec805f8dfa017a1decaf303b9017e210805e876302840d78043086202641b48613002d0da621086fd01e6017e02f811f0e4221a43c7850903b1017e08f8bf70dbe1b743d1880f050e143c1f1805e84df047c0b7850f0e2506be21880a1035e07cc137833f92d6184c11e426f862e2d34153821d1a0e1e3c3498e1083e7260430981e8835f25bc1058b4d1309039e0d789728143026407389770142092c4c681f304b227bc4ee86fd16b201ec4d98733097e3784016833e83e7039c04c89770142092c4c689fd1f7e27bc09fc6fd0f1e07cc3c940a184de09644f786fd027e0282137c26f073627ba137c6550489039e13780e7025304a410440e784de0964073824b01320da41d883bb92de082c1dccae713310ec61d8899d002e39fc4ad8b910e921ad43e087e3077222744d784bf0c4a112a1dcc4a90d9625cc4338a148763096403d87210f1e1e4430f837188160cfa1b4c369013109be073809904de27847b7837113e50eae168877a86e31bf45ac89b7005e07c2137c09901ce092c218838104de0dc44d589d91cc207c21b8c09908620e041b8895b0d6a22744d784bf0c7e189446c80ba86e31bf41b885fb03060e9e2ff807884df026425486cb19ee276404c80e7049610c41c086cb086205a413743819f561e4c0c38abd13121bf45ac897f0c7e29121b8c61f0dfa29dc3c781f39c46102c3908edd08a208945fa83e3075d039e04c81f304b2039c4bd896f16261c8403d8972860706ec10440e783e6096404c830301ce028400b40e7860607cc04c825917aa028636686fd19ee1a240508b7f0d2212ac10f873500f2039c01e43699d2e2624390807a860707cc04c86cd095233dc00b86cd095233dc4ce8a150dce2d620f9c0990d9a0c340f9897b12de2c4c39089730dfa2d640d941f3861a026436681f304120a9c3c780170e421bf467b876916b212042b3820703f21acc26c41f3886202643668b4d06d20e6c0f984a90d16087c554837113e509be55a8439157e054443441f3818a0e6c2108381061a1b3402885d904da0c0c13781f303ea0e9c25584a31d5e15c40a683b0874f1b345f48abf0d0d031621083810d9a1d6c5bf869106ae038c0628687029a12ac2b8439b8d9a1bf467b8b7f0d2212ac2b8814d10d10dc63c98187142227621b4c30d0d9a2d344c486fd19ee2dfc34884ab156a15c4073803d0e6a06ca04cc009013209140aac1550efd0d962f289fd0c5e3a0c40c870305062d921adc42103ae18141c18ed6831b39844d9409f812e1ccc64f4099801227bc00489fd052a00244f389770132027c59d895e813f0024000818d12ee1e7c19b898d0bca18bc186835b15aa07541f18b70813300244f3818d00021b9c04f8099084202263cf8e8306160f84044435b8012166c0c68161068b2bac4d940998b36197c04c8976813f027c0c6433f8bf6047c6bf418d831a002412289a113fa27744bb89e7114a3efc19ece7f17221e5c3e48d5f1bb20ce65de8706866f2d34122418d80120a5400489fd13ba279c0008977048a07b43bd824513de22945de842100530e4421880290c3e2e440c3818c8017002c36a43298016176a193c00b0ca5097e005825e864b002c6a0431b801615ba097c00b025d0c6600584568613002c1ed430180162cba128c00b04a10bde00584ec83f3002c0fc40c38016030a17ac00b08d90bc60058e0485d7002c74642e78016336a167c00b1f050b160058cf28587002c43242c180162cc215ec00b1e690ae60058f2e855f002c77942ad80163bda155c00b17850aa60058a46808f002c02340f5801603d210cc00b04310a9e0058f1e8537002c7a2429580163d62142c00b185d09fe0058f4e84fb002c5ce427b80160eaa13bc00b1ea509ce0058f78842b002c10a406b801601aa131c00b1151096e00587a084b3002c3d24245801627ea121c00b134508f600589788467002c4a3421d80162712108c00b13ed082e00589de8413002c4ff4207801626d2102c00b0c2d080e00584048403002c4f441fd801625820f4c00b131d063630f87930de61bd4032809d10821f240c681e915dd07b600589770caa27ea04ec6f50a750026004809d0002) (ReplayFast.packedGroup 6 0x14441ab8514818b2d34055c1f3130900f6062850d007a09f404cc71d01fd00f628680c50d9a0c3437e8cf70d221a241d884ab06ae038c10f857101560a2c01e8735060e0262014c0190e8a0dbc043800101ce028449e8949046621d449f86250cbe1a9c3c983310816097c5ca80291135039e073820913c226dc5a6802f132207c44f940e79e260dbc07f80e713c6226c78b833081ff0a9c05d820681cf2d3421880d703e205a443f40d79f5625fc05dc63f01750286368863481331bf439a8768812b34cc68c4019803209144bb8591003227f407380d701420264317809513863ce44e189771ae21e7c63c81d7039a03fc0d289ef084a1b2c37e8bf7175e1a3c253849d0e5503fe36583da812b035c00c89fd01420264327818c8033035c00c8095079a0f040dd8ae701ef39844c940958032035c05080990cd2133c327809512f608f44b3896b0c5e396c7068b1d1a0e104c20a832e812b0c0c327809504c6090c10e862f1c1a3244193878f08261054261869313061f1a04ac73f0c9e2b9c04a40e98d96162c2e8826f09b601341c285611ba23c3403c81d302f9025644283bd1329022629183d11571006607380d70142191404c873f0f3e00644bd859b011206042b689630d6a02544db8053097e294c3e780fb006625241ad80f6812b166c2c586cb0c9e271c58e8ae90902252407f899718f102262cd8301136e1acc52987cf15d603ec3188089138e2c646f180c703ae07341c14089936e12fc322873f01d205844a4896300671c2c02282311a561a7a00cc0e701ae028404c8019047a398404a89688033039c06b80a10e7e00cc1dd80190112398444483bd134d022604c81a9084a1bf4044401981ae00cc07380a102c60eec04c8153003204b20b1c0d70066039c0508163035318bc4b641638e6a3b747414161856e0e6c7578609056e2afc03c821f04d103a63cf835a80331cd400c86fd01d21b7200cc7350f3e0044172830500322afc08741538e7e010c0a7c5950b56008c514403381421e7c073839101ae0264365864f029e098c10e862f002e1bf40d78161033606040fe87210d6a34944168032829f028404c80e701ae025604a80a1084a02642b681cf0d961e7c3bf877b076e1b9c22f819b061631ec51e8153044a127434740958d9606bc267879f0ef61b9c04a88ae81cf07b40a781a901ce060406b81bd0612098c11e824304f60c5c45f8af902c60abc46383f903c6050458b4309837a06a41848a8112cd0c265a681bd861206a60a780d7014206a443e823d12ca06f41f1896a82131dec084877e87c7396c7068c910b2e1dfa0dec0990c9e06f20d4c0e70142035c04c83e3169a0eec1f28b4d03510e0e1c1874a8353073c10e8b1915e6031c11985d118f206a46f343e58c9e2d341dd43e38e7e07a444083e3077a26021f1c0990c9e0bfa1edc1af13dd0f361dd8208865f3244261832e86031b2c0d789f281cf035c0738301078306f44bd430184fa0c041ddce61040d0c065a682ff9cc225fa084c3c707922ae2073c0a1013219a439f864f01ce0bfc4bd823d12ca259c7c7810885ff039c05080990c9e035c13e83db052f09ec706427d85360822073c0a101321b2c0d780e6839b1e7c15b8eaf17f90426208823d10fa25ac72d877d1116315a06bc0a10132035c08489ef0357047c3d98de11ade13920c2c4a7093a3abc4348e3f02a23f84002410981ae028404c8109041225ec0dd818313e5042606b830101420264084887d12d608f402c8d971cba05944b38749035505960c18972821306140848bd5002d042605080990dfa035c3d98917002206040c2811f0602191439f8109048608741608c910e921ee44248165040e07e435984eb17f2352c2bd84d90906016c0d6823282cb028404c86fd0f66047c36581ad16ce09f2084c7b3023e2f9414b81cd035a059435a8ae7150e264c49b84bf0b260a945fc8108839b1ecc08f86cd03990a5e3d98be5023e1b2c0e6c297035b282c00885f9039a04140d6429795ce24dc7288afa84df162c25941858132028406b8183030a0c041378017025b014c4df8a8712b61ad44d78593097e13ac1528bf901f603dc084894081ef10843cf81d707061cdc616812d01ee1172137c0990142035c0c1826f060226fc53f8b1884df1e7c63c81d70bee17e427282ff0021060e37e85f1030613920c2c2b70d9a3abc2fa8abf0d91035e06b814f9442082206bc0d703d9036e3cf86cd061a02fc0d740d786020284322873f030a035c1ed80db0479035e04c80d7047a087410382c103d207e43598d4b191a005c59584bb0c7207a413188c707821f240fe8c710e0d035e32280990e7e035c43e896b12ca01644b48d97118e396c25f8c911cba1f3c35987c10f921ee40258bf90fd621241e3818b0af61df426c82970906232c1d040d78c8a1cfc38e8b4d029e296c37e8f3b019a25fc1dd84bb0f9e18e435984bf0d9a03ec5fc826f070604240eb874b01ae031c3b9833b187e16b20c2c30101420f341ed823d048608740f4827b03090f6e7c783db10fa25ac4b3896500b21044445877d118e38ec02543db969a0c221e6c099079a0f2c00b43cd81320f3443e896b12ca01641eacd971cba231c0d5c1ab19d90f3638e83cb8f3e1b2c37e81af0d12073c21488e909c90f0e36683ba87831bf43cf86cd061a))) (q (ReplayFast.packedGroup 6 0x27e464880c9002a25d40628af31381024e1c882bb1d4a29145b5408f802a25d40478059114200ac0eb809313820ef409085988127005401581d70f161662047c01512ea00ac049836f1286023c02b89b1169a262c4fc8e610141023e00a8975005600044f289f9011e1792049c01512ea2d344c580931286035c579804281af005406b89f881b7172c42840d7802a024c4a18975169a10c464880c50193051439788ae818b17940154093802a27e400a8975169a262c00488a10056024c02183bd014327b404cc38d0fa9024e00a80090056173442881b11361017e31c84190f2500f63a387150ff600f2015c02b004900f610680c90f6100ae00a80c3009a0054061803d0862017c095824b005637547a68f75120631d41358957127a1e3c31b8639148a2ef46c382c70abe020a015c24b002a030c21889db1f8605a401586131381017e00a803d0e8608fc00a80c3007a10c40498b4d1baa3d347ba890318ea09ac3c7802d0c6e18e4267805e8127005421889db169a3c741178f4c807b005401e801880b32d344c5403d807a005406180590e8a013202cc015018600f41258431012625bc44a8c7513b609ac4ab878f14ce18e431b8a45188e08c45568dd50d3e135402c4093802a030c08584311206005478e84788057005478e82dd0f1e1c84015407f94ce084201ec015018600f4026c9751a462cfa01ec025002a030c11f8431009a0e4401e889518ea276c1358b3f005a18e431b84cf1baa3d3402fca4500b32ef4041403d804a01341c8803d002a030c11f843100b23c940168f4d0596284202cc4310e3e184c021404d807a0054061810b0862013438f80c4809b2d3406b403d802a030c085843101ea00943128478805b3d343c781951e3a2894083843c805710840b882830bf600a64d48868804b005400cc0c305520a9c3c74015805200ac4bb8019002a25141b389a106d6257c4f7801906c61e7c18680bf12ee091439a8b4d131a10840268701021d005601589770052006400a8cb912be009401689ef13862294122873f169a0ef40d5898c805b27bc36686fd0d12087c7414025805627bc015802912ee00041228b4d06ca263200ac02b00320d8c0148015005a0094029803d13de270c4bb88a5048a1cfc5a683bd0306263201ec79f03ae30b42e6860516ba04dc00880ed0b06155c55f82fc804b00641b18029002a00ac4f786cb0ba2193c0eb81af0796041400581310872228a00ac02903ae00b4015801906c600042e6802500a61b5c4f78b5d026e00540768ad4804b00944f7402b805200641b1802b02560b8c02f8019005200ac171812b007a24cc4bd800112e2235c0498d4510ee021c32280190e7e25cc09c8969097e18fc08a8b96805700f44bd80290c8a006439f810b00b200ac60b837300fe03a44b484bf0d6618fc05d86370e920cb203fc01900b200ac1b98c17021600f44bd80290c8a1cfc0008971012601fc4b484bf0c7e02ec31b8d45065901fe13786d10c12099202cc10b007a25ec11e887d0052191400c873f005a037c35a807f013201644b581dd1922365c0b28e5d12ca231c3e487e70142186463c8969097e353c27585eb0e0e24840c58247078e0c7c1aa839c814300f4014891f079625ca04cc10b0c9e25a404380ba80ff00a401e897b000201fc043c62f0bc901fe01e80010052042c4bd80bb12d225cc012c79f004900f601480190e8a23540168363007a017e06d81b6809b1084460403d80320dbc3a288d5005a24fc32f86a706de08cc1b1879f0e8a0c3405f825f066210844a086e70e6a043a016c79f061a3a1c5fe81d7084e1c942c186cd000217342ab80671e9100a600c802912ee27f44ee802d128a0dac1b3895f13420be44bb801900020d9c4d08245169a00f2016c029048a055401680291f7e27f402689b305f2092c4f7898d027e2cac4e1404d805a00a44ee89fd00320d8c026824b131a10843ad8b591386017c4f7404d85f227f2016c0291f7e27744fe8977048a000402689b3097e27bc0168b4d131a0dc43c9404d93ce3efc4ee89fd12ee2294122804d067a2682026c00113ba27f4050824b007b26344f7843102d207c2014c01906c61cfc043802910fa25ec4b78d21007a25c4026812b12660c34366807f00a225a413684bf0d6618fc5cb822d0f2603f434e8187117501fe00c8029009a1cfc4bd803d12e204ac366807f095233dc0db407f92de08f404384310c26065a026c96f1a4225ec085804d017625a2026c73f12f600f44b8896f0032021c21886cb089e0cfa01ec23d10fa0742014c019010e0dbc014803d127a252400c81b70c4a00643a286cd061a1bf43ca403d805200643a2836f010e00f4026807f13e61d141b7809900860ccc00b407f80320d8c0438745005201341b7803d0ba601fc37e86cd061a10840d98735020a072c545813504ae1a2203fc029009a0064043836f0e8a00f41e1404d8032021c01480e3002e00643a28313010e01fc11c8029089a038c146804d06de00f4366873f0e3a1084021814f075a389c7578157046e0012071c7450d9a0dbc01e873f01c608244e3812d04f9038e37e87450d9a0c3447f804d00fe11341b7803d01ce082c10e8369043a08e405380f301c5039e1b78745007a1d14366873f01ce010c096c14f030a33da073c4310189038e40f82db00f2) (q (ReplayFast.packedGroup 6 0x804121865f18ce0a5c15385e50169029602c80a5017b283c4c840a580b23ed4353865f0aca071406280590d4e197c2b281c512fa2e4c052405980b2080432f820903d2098c05080b5843a0b04038c77715b21a9c32f8877063e397460a88c713a201c2050c0590402197c10481e90142166c3178e0d07321dda050c0590bca01a600081e90412017c463837b180e080432f8263054e005c192878f15aa1c84034859b17621ddc56c80bc80d300042fd809116663cfa02cc43100b227ac4c3889900d226f430983e30b260f544eb406980b201a400089eb08620284317837b180e1e3c39089e3144e2b543cf8cc71de90286012862f11321f344eb406980b210c42f28025113227ac4eb8f070f99016602c865f0d4e07142b280b500d23ef44e38ad90eee34cc18f82d480d3000405a86a7038a197c4f98069014227e43748a95066a1df2050c00106f6301c3cf8cc715aa3af405f80a080d300041bd89f3180e030c4f08ad51bb20eac2fd8ec501223cfc03c8473175601a205ac0b500b10316699805f19f102d635381c50163197c2b2865f0d4e21dc02f8d3314610166218831b1102264439f865f0d4e37642b28d4510ee02c405a8f3b00b2260205ac00108620d2c49a81450bc902c644089851f562a4c5ca81c9148902be012877f19e236fa051c001198e1e7c1bd80bf0dce226c050c7350ed502663bd898512fa2414435409381460002026c885133625f44d289990d4e349a012c323000100564458ce70095000600a82450002055200ac00102520054000804d004a098c11e824304220aa40c4821c804b013404c8093004a19145738a670d5a2d340008885132a365c06b4099802a000443e815b12ce25d46548b6314ce104c69a888b033901360128015009a0aa4043878e809b0054026802511ba1792026cae7002a000401281c3133d00ae179802b1ad2223a012c025002a030c0268015018600041dc8001002a2c4c5738d428127000400a80b4806f00dc4fe408f87c22f12000c015000227f44fa8723011e18bc40c408f800225dc19b898d011e27bc014c5f11d5e335c014408f800227f400a864280af10643b1402b80ae01141c9802a8103250c27c859b0c5e13f4547808080572a340228d3500561c1c39487c90f22361c058402b8c7200aa040c187148901666cb804a80af1bc4177877d053e11f2018c5331ca500ae66a879280131c8458940038c6634d456340018012000c00a8211047a000401582328013000c004801504e5002600180010466002400a8211047a00ae1b780308013000c11e800104660dbc00a821103d208fc00486ad0056191421882a904121e3c3c888c7032a2a3401e87c5040e202c42180db012608746de85768003015c00a8003042208f4000874500630024356802b055208243c78791032a18bc0184057802a000c1398001800608240008059002a0844356802b00ae081c31f8e55059e00c65468031002d000600180150422000401581c3041101660018209000607a402c8015042200ac11f8057007a081a02cc0030402197c11e8317002a084415482090eee1ab415c85bb0f1d000e001802b00b21ab400a82ab12f625cc0408ca9167e395431c863700621e42040c00300b225ec4b2887d19222cfc31c85a6807b1ab431f88c70879000e02c86ad000600ac3a2836d06de020401e8099115a25242cd808f13d6015c4f989b7097e2da43e78a5317f218c407d81a710aa1994116869f0e421c9c51f81010141023e356808e81433a0c021409980b2395404040939f2e0bec3a7408180060dbc3a2802b007a02044a48093013227ca049c0810006016435689eb011f197c68a4081800600f43a28059014200aa01ec29b00060164356802b002a1c8c01e8b3f0c7218dc3a28431169a097c02b879112fe041c522403d969a1322001c015000623740018059005625ec533801502b632a43c7819512e6023c00486370063102c1c884310126291461986e70f66375c008850902ae21a2001c08f00b200ac06284310c8a0e4472a8bbd0d5a34d46ea8421115a1c1c37b87151052200c41d800312c600c44168d250f6209e401e841d010218b43e482e904620b32040c8ad0d5a2da452987c905d2223a01ec59b010218c409e84fb0bcd00c639084e3062a18c40b8863d05063a0c4e34003977a37543568d35001222b43a387fb0e2a1c1c2cd8669047e032441681670062000c106803d0676252405780570f9e26da064c72109c60c543188b690c7a26dc06d8042818b037c45680c912c601646ea86ad011e00ac21080c5138e2ef469a871501c6349441680ce81c71c8427181710506139206fc059011e00ac53383910c8a10c42f28fe30d5a2ef406bc7230f1e06546ea80830e0e1bbc6488c331489020e391878f032a20a420d82c71f2a020a064c02b00b2002404780a1115a08fc6ea86ad0cd203144e38d35019220b46cb87470e2a1fec0b38e110cce0d04106833a8193138c04c8de28143299c391878f032a08fc6ea86ad0722191421885e500862a1c050880d10520bec20d863702fe365c44740a19baa34d419c408f80b20054047887d12f625946548a670f1e106415f408f80b200ac32284310d5a2d346ea8a5b13222a343918a670f1e18e45228d87058e1a7c25f8bbd111d0166218801512ea01641c8808f1286) (ReplayFast.packedGroup 6 0x5566ad8cf882a7000400a84731b260edc7628bab0efa1b9c40f82f0829f000414c814f13ae27844c288950d4e02c20a7c001053200540a789eb1322197c3538d330aca054c0a189491f7a271c7878ad90cba2c620a9c001004a22b411f8431021600fc1bc89b7103a2c1c383414f80020a64186801506c605240a18c1f029e01d403b87010a121964740414f80023b140a785110a1e109c1a48459074605d40ef84dc829f3f8c2188025040a05cc0ec87cc8293009411f8431002a042c1bc881b10421fcc0a181f3177234cc0e08a9f118e1f120a1c0010bf602420a0c6cb065504fe4ab83771279046e08d89e0827b160439987688273365c06440039d26000a064c5930095031606280c881bb032440380dc825b030c06e87591129032644680c8824b030420440c9938e03244c0412195b20c7c2a240dd8186033c4c288fd13b5032647e89c0815b0ed4000409b914207744e0407f8242026a019c4bf14a600ca02bceed000100ce27e80328043077449c401580420054104827b00fe015c00a820900420a5a02bc0150412008413d81e9014a015c000821d0e7e090c10480b703fa1ad44638c6716962a6400b87211b3a203c36e82a70a12189402f8137040e07e425684eb0e163cb40568920816f02dc0004057802a0824010827b048607a402b80a4816f2b2400b405780021cfc1048c4f03fa1ad44638c671532005c6ce8b59054e081c0fc862500be0ed43858232802b008405e8057002a008405b8a811102262c3568a671a6a2d8c20981b4816f25f444288fd133d015e01080570179022e17682a104a5015e02b808b15022622045c0570042267202bc73f002a00840528669016e015c5408015110226042ca877f0ef60f441e983f91d261d240da87c1085e148c3f582df0285015e4be8885132a16543bf877b078e0f2455c842f07f2015c4638141072e022c3e340b7814a1bf400a8b59016e2a0437e8b5905fd02de00a802101ed005601080bd016e00840648fe3019a005454080dc821f000435186b50d5a30ec4ae40dd9a66267c5338d351a5a2a343fc401592fa3cec4c587490029033666c8bfe8193008405b8ce50bca3c743918e96816f008405e8001016e1acc06e80b70d6a0494052813712b60a0400040b780020494064873f004202947f1812d159204dc087810b019a2a044638993132a324402f84bf09d6352c6cb8921010a1f1437b80b9016e20241e3861501530e84054877c819b1914010897d019a3cec4c08b930e92222c31b8ced0f823ab472c413780021b2c16984e4825b00847d34125804202f40108259014a00043bd8e970dce1c845c58ac90dbe1b7406a8eef0d962fea064c5e50191043e322810f118e2a044a789371326324402f84bf0e15043e322897d129a24d44bf8b930e92011425f8109992217aa064c021019202f206ec159135d0326052802104b23a5c390807b17150086010820901920374072ce550421037601080c9014a0374072820902620eea072c21d041203cc10540dd814a04a401082090192082c30f80a50242166c14240c98042082405280c905521e3c08382a681930004052802101c6043c000829901360a9c16082848043029401080dd019203944e380c58efe0edc06240e58252030a064c02101ca029439f89910cd20322072c021014a037409489e10242242a06ec001021200844fc89911a5a1ab40618645115a029409289c71a6634d449287071096039426784bf165613ac0c985f1062a18ec76280dd161a1b6472740e5804202940848125018627e44c88d33115a34b469a8715106e17c400086691d8a0d7479f8e190436031c072812308ca1252092c5e50185042601080a50e7e264433480e3019300044e388ad0efe1dec1db83c9078e386406388df0b61008609280210212032405281291fc623f41f189c0824b00842fa8001014a040401040e9800222dc303868c8043042421880e9115e31d43ac8021019d03a6000810904b6032405280df06ba17ec7f18115181a03a208ac2dd1e3a214c4ec41098192029408a8125025a00041bd8109026b2a84000410980020d747f186690a2e1cfc08441318002331c1bd82990d96039c027813100ea0fcc3078cc3093a109c26384f08263000414c80e7009e1b2c663879f157e0d740cd85af094e0c142788cf70e7904b6052812980020dec603860506b9049670688af0f1a0494094412b82420922094c001053210c404d859b1ec23d9c54380ce824b00044578e0d0f1a0dec603835d0a2e1dfc1db839508e6178c7ba85490b2d0486000837b180e192a083c5f5020d045600080a501ae043e2fa8100820f0004080c5f106b9035e000837b014a0a6421880e30136014c2e980d70dfa007471a80ed00e60fcc7408e190a220392076c00101b60d7200ec001003a00041ae8abf01d3036c29a8f2c81af05244ec409b8d96039c2ea804f05b20004073804f0d960dec762835d1e7e183c24e84f70136035c34340e780020dec36586c481c700041bd8c070bf60d7206fc00106f601cc1f98175161a294206dc077181a142474040d78eba0492067c0250d0903260128431014a03244c08e5b0ef60f143bf4083816a1c1c04140c98192179472a82ff0c9e262a064c4311f562cfc1c0898a818b00045368e18816b1c8c5b740a580b2029413181e90412)))) (q (q (ReplayFast.packedGroup 6 0xb40968152805b000411f800f00e200b40f48209042200f426f8206805b000406d8071161a3b1401680c5801e03142f84071847e003c18d8a0101b6017e02381c50b26017c10482010cbe01c202fc0250b2628046cb805f13d627e454a865f182a159456c835080bf28040e282a500be169c0aa89e481d3000428785f50be204940b740db80020244302802d800204d4007825b018608fc218801506c604ec7928149161a037c76280e91c6a00b41548f8901ba036a074c4ab0a7203a20a4c0250276003c79280c3047e10c407a81c5005a18943e682a88277000426f8025001e030c2188a0101ea071431287cd064904d6000800f007e042c0618135161a0edc3bf80fe826b0004007803f0216030c21880f501fe1d640a440a98002075c661807905c203ac3a54085989a0002026c1dd019e26ea009c1fd06ee08ca007c013002a013400781a3106a02c405e8001002a068c1b18135010a1a8c12486b5161638ac21c894f129a01e407581d30e960d5c0a086e71c99021600a81a3026a042c39f8fe3192202141b9874912a605640ee813b12a1021600a8c911fc6068c09a810b0c8a1cfc4be8995129e231c02f81dd0b26365c04287c10f9220243f5813b132612fc2758d4f0bd624840c58707048e0c7c1e380a90d3904ee00086cb087238ac27a41359fc60054648813506e62e4c3a4894d12a625643e48e4d1b2e027209acc9112fa266c4ca8d5b118e017c6ec8d97158d02c600084731b260acc741400f80020134009801506c608fc007820904860dd4119811d06be015c10e820703f208047898c910c7e3b1c32f81a6801f004c00a8363001e04d404a80b10d4e015c08640b1800200540588ac9047502c67f1801502760dd44be80b1133504ee7f18935126e24fc49c8d5b027504d6000800f047e0134009873f002a0d8c085835f00ae3c4c322813513d626dc7de89c7097e13ac32f8aeb14aa0b240f541359fc604d43a4814b137a26b4152815882971d2432f8877029605663228b9307ad052e6c08fe3134e04ee6cb8b9319f104d64c9802512fa266c4ca865f149a29a46ad8d3314be33e457687f9000e078c3c9818f073d003e000804d0026005408e8c4f001e049e353810d927e0dd44cd400f80020054009804d023a025462785e5038a003c1ba897d024e266a04ac497134901360098015009a025405ec24306e607f204ac0150026013441a80690129026636e86df01aa1424287858d1ddd025600a883d1332184c4ca40698002005403481a2809b004c0268209041609ec549404d802600541b1804d012a015c3538fb4812b000400980bd012a3ed45648b8a812b1dec7f1865f0dea1bcc6748877013202544dd852700e101360008013002a313c07d804d06ea252449a8c3d127903ee000806988e60bac6c94013802a0d8c0098209021a08cc1bb81fd01f6081c0348e6100020c343cf80bf198e17d400b81318e6a2b543b540fb80260054086823306ee07f4186836300d21e7c05f822b0e6a005a034c00100260054086823306ee07f414c82010cbe082413184310e7e082c5c8806901f60872034c00100260054086823306ee07f414c8068821b004c0f4810d040e08240988e6102b104c600981e9021a048608580ff04110436000810b04c61cfc07382010cbe04341a58c7902b2087416086190cde00943bb8b19186e0c7c18e813a821b080432f820904c610c4105801d043a2e4407dc2a7021a2a4a00ec0010b9e0bda009c01d02421cfc00a80fb00fe04c4009859b02c60ddc3178c84802703ec0908131002a01fc00e80130252052c0b04131802a048407d807f009e0074009873f06c604c47518101038a00841bb8959024e2532080c001198e172c741860507e2330c79f8e19084e085c2db8f03011903ee0008013003a1e7c39f801506c6042c1a581d7185a03ec0808135157e0d7403b81630a6a0d64796828b02ca1d5c1e789f282cb0004663879f017e09847a441639fc6077473089a682031cfc426806f134e18bc05d40fb80020074009834b0b36075c090879f002a0d8c53980e70c320404456899113d6271c32f866f02c603ec28b8781078e19b207dc00103ae0ca4075874b01f62d4a0b1c1d70f3e29cc30c86f50de619b20adc1d70f3e29cc61680bf117a004403385548203039c0eb879f14e6186400a877b06c61b9c17880d70a561d343c740d780020d2c7628cc30652109c0758a8317560d3a00ec0010242004c00a83630bea056403f80d702b604040008cc70f3e1b5c051801c81af004c098815b01ad05864ac8377127d056e18584e482b300042f884e51d8a0c2c472414f8bee25520a5c6a705fe071409341218242004a00ec77d076e0072090c00105320c3406bc0a30ef501fe4b18377129100763b6885908b5004e2188015003a004c06b807f118a21fc08dc759019e0ddc43c40d79d46071406b861b0ef6033c32389eb0a42197c1d540d793ae2614699811a8027000400e8299002622b44f089eb0cbe37641d540138002007414c830d047e10c400989d7130a225432f86a70b3618bc3bb879319222b6418f8419082e052a009c013019e1a8c0e2401d802a053c06b896306ee252409080e301ce014c2e9801d13e504864c889631a6600541bb894913d6054c32f81f71f7a271c78781210eed055e0008aa101d9) (q (ReplayFast.packedGroup 6 0x400d800f00ae004a00dc00f002600b400d8120805b0004009873f021600b4456802f015607741da89c6815700bc04c8012805f00b401d89b713c2003c00980b1005e02aa058c00106fe271c3bf83b7033d00b6016803b00021cfc085843b02c500b6009802d0133000400780578be21b82016c0010076003c009805700a600641bf86e100ea1c4404c80ab0ba6362c1d4811f1416207c05883a5005902c6000803f023e03841d783430bad02ae00085fb0dc1026600c810b0d2a02ec4c940978dfa026202bc0010716015a034c0010dfa245c1698bda80bf1ad44a9403b8026006c00740298d6a255a00dc00108721b82009c0130052006c1038201043a0b0451b401b802600a400c8201003602f40fe8209042a133c00c82430216003c1c882c10e92197c5478e5d0f8a1f1c3bb87bb0092009410e826305ea2c7405984890d6e1f4c0f2824e80530004009801b041203bc0148053007617342f2800106fe2384099403b80260484014c0b10002003c01480ef0026006c104820b0c3e0dfc00b8e2311d5004e01d801300361cfc08580b1018a3a8c00c810b1fc607743bf8e0d132a26f41e8841507a633e201dc00f0026025c4f9811f035a17dc0e3401380321cfc085801300d21cfc00d80130aa600ec04b8019021627ac4b189a5106a017a01dc01b000203bc007837f08e623ac1db803f11361df2009c01b00321cfc085800f099e004c45689eb0342258c4d2883513c2376402f80290c363604551859b104a177c29e803a80bf27846ec88ad138e0b0c6c0877f1116027437b87bd108a093433a81ff116216a2009c01b012e1cfc052801902163a8c009805e80d7184c4cc405f838a26544a989bd137639fc69781f71bb2017c67c4029800203bc2e785b90bfe17ec24d80791f32085c0028528803700a400d820900d602ac000811d043a16543178284815700041af806b8036082408580ff00d6006e00080290e7e042c00d811d01560314000811d0e7e042c0b140ab8156006a062c8ad03ba271a055c35f0001006e00d801900521cfc0858069814a004c03489c6814b10ec00040138b2a004a00dc0010052006424284cf047e1cfc085806f003500a60078029014a028400b40a5824201ae000820b0032121410e806b041100a60078029183e0286000822909c900fe000811f007d00a6014800f00a2213404bc077183d02560008213051d01de007811f141601c6594802c80d33c4c0e28995137a269c4dd8ba71b02376452f8e7f19d228c402fc9051a2d014600084730bf6372201fc289120e3724380881e8053000400c84850da2133c11f873f0626006c01f88ab04b200a4479404d8ebe2672014c00f023e00a4000800f1b92161c007811f0e0214243b28b1502dd00fe012810b038a00fc4f58fbd0586365c37a8da51632305438a80b31c6d00fe5948c1f005b003c08f8029875e102c2168793002218640e3401b932a22344e389bd1376189408187931bb210dc20a84130d76193200cc0010032003c7ef821d07120f7c0cf40198002003c1ef80191f5e31fc000801b001e0f7c00c8faf0051006e00080190712003c1ef8349018e3ebc7ef843102161cfc00d8c7f009a36fc446401b8032003c073800117460e241ef83491bde01dc07084a10a0a11fc71f801b09950066000800f003231fc016402984b600041c483df0842116c24c8e3e803300a400c8001007e081c10082a915e900a60008019007e003c7ef80430862042c014809b0b2a003c1c88b490b5222644d6848b015e1bc43bd4029983e003c014802d8002003c2188fdf007a006600c802d00a10166000800f07be076a028c001001e3f7c10e820908620e4463f82a719222c8c3c7879303221cbc522404d83ba01344e3402d8002003c00c838907be108460f808f147a089c1a340198002003c7ef803f07be0e2467d80430e7e042c090806f1daa047c60f40158d4e26f2009c5a9004e0772007c01500260064052802d001e014405e8835021e1c8c59f8fe30c7218dc2d38d35016a1e44273897c80a3267c1b9895c805b004c03480198002004c00a83630032014401687b5161a09dc0bd8de500b212b4138823a80b3000426f802c80a3000400a801300320d8c01682210f6a137c586821916e603c4028808d116a080a016c01500260064007801d812a0b141ba82e680330004009800f0032007411087b50432031c3468481024616c4066401d803208fc007831b1402017a00cc0fb0027006400e8015005a028404b8059001e01c4009807f1fc623f408340a1802a24d41bb894c812f000400a8363001e00b400e8059003238d412d80df002601fc21880dd015603b47f181148033003c04b820900b201cc00c83250c5e17c204bc05900e6025c00e80c480e700041ae807316b5025e0008059003a10c400780c304b6037c1ae807701423f8c04b80ab022a303447e87f0812f00b400780970622003c12d80c3002a0d8c7a6840b1652116a050c9c10c26276a038c94306ee257201ec0c301ea011c312861306490076000801506c6301c050835d07ee00040508015005a007403f813f06c6301c1ae80130862046c2fd401d805a003c00a8363003a014c03880190002003c016801506c600740298071007a096c36c847301be044445b40718002075c733403d801e0064085800f0862) (ReplayFast.packedGroup 6 0x2ec454780fd0f0a24b42ef881509f60184581401f8036008400d80070002003c00f81c503461794012800105ce03d407c803d837e39643a483dc8037001c000803d008e166c024801b111a24e44de89531bb23002024c001000e271c4b189eb115a252403f8b1d1632197c248848901a6032c036867904ce1534529809d0f91011e007811f0092011c272404980b2001c00081a3038a00f403b89c712c627ac4a489e1134a3c3c58c888b0cbe188c6088cb31c2212240598274808f0314631403d801e001c01a803d0ef61dfc37383b71d060a0c1494043853a0a846fa40338002258c4a48033136d00f60e2800f0ef61dfc1db889113d6278432f86f305a100d62fd811f02660ecc1d78bab06a6037a018c007004f003c00fc0b11c7e2eac0b4401b8b2a003c1c8801f0efe16a41e983d1004e36fc3bd852300ca1edc42087eb18ca11a40184007983e006c0038020804b0b144d24021808e365c2c981c5001e0e443bd877f1cde395c09a82a317262a3c27380c91a760332003c03d0036071411f873f004a014400081c5001e0e44024859b1b7e1dfc010888b07a216a43bd80cb0a4600d455c80650f6e001c5fc8da510821fac729854b0085014611f801b007a00040e2873f004a003c05080771f7a27ac4a489a513c23c3c2d58db11b02305451b865d0cc6295426b4025800224e44ca89c7004a26f2021c4fb09a500f660f800f0072000400d80430862007c02c803d029e139407482e5011d007e00f877a809b03c4186806303aa2b5404f403988460a1c0bd401f8b2a003c1c8877f0b520a8c0138523015d006e00d802d003e1df40fd83b701bd007e525815c803b003c017816f016200042108ed5001a007c12a8459012605b200dc01b0dd21cfc0f38e6e803708fc000800f0722006c00e8943114227947378081004b0dd4081401d8036226c000800f02a6009400e810d0de6197c024837510ea3a0c168893c804b006c00e8049038a169411f8001007227ac4a4859b0dea1bcc32f805514a613f43bb885d09a2222c04e8715004a1f2441b8493097e0b2201cc23f0206166c3178038809300040078391134a24dc4cd83f919d2051200ec89b001e054c3738001016200bc18681810122062c0cf849f0a0e240423f8b8f1daa028c698401b913608fc000801913ca39bc0a1801d1142040c4cf4019801e054c009c5fb074d000602680010032004c00d8049055a000400982a88093006c00080490026084400c8243031e081c5f6823f041218fc21e40498002004c02480010402006c00982110032090c104805105822a3c6b68b930f8e1ffc03782a9055901be11f801b0002004c1548e6d0a5a078411a401b8002004c024801b001e066c000820900260c942f882a680930394104401b8002004c13f801b043a080410880190486042c104806f017a07f41798d6d05820a945c987c70f7e16a4247867500920efa037c0010412004c13f801b043a08041088019048608fc16082a5172635b43e387ff0b5219ac3bb82a901a239b200dc00f0036000400c80eb02ca02ec028820900de046c0bb825080df00041048019021604740b980fe800300043bd404d802601f45004001814a01bc007819b0a2e000404c86f10136166c3bf8fe30099026e04c8e55138d0266009810b0135000603780990001029603780ad000101be07080a5002609fc373800f1cde01bc31780eb0f1e1c84238801b023503860008019002617940238e6f1fc6164c70a82a511162e4c06686f11ada33b2066c9e50dea28c2052c0130002047434180a500df004c341810b1cde18bc59f806e814b000400785f109ca2c6409980c702f901f6792818f00eb1ab46e740538bf617fc09f80ab00f1013608585ab02d6019438a88410fba14dc0664001814a0064009810b01f201343bd8001013622bc3a08e1e809b004c00c80f9014a065c0878f4d1fc626644ed8c751376104c5b7813880031dec00c8013014a006c0078197033601f400080750942129c02985d30db2362c0ac80e08003004c00c800f01f23d34205819700fa066c3738001009a006c60c87f106c214041ab41978026006407c80f50ebe3852028c051001d01f65948196804b009403e40019e5a00020d2c463000106865868000833f208c000419b8dc200020cccac90001065e7d780008327114c00041918c4200020c7c4f30001062e0cc8000831300943e64187998e00020c2cc7f0001060e1a5800083033094000417f86ba00020becc69000105ee6e1800082eb38640004147828e00020b9c485000105c626f8000823b0474000416f8ad600020b4cf3d0001059e169800082cb11cc000408d811a0002070c0e10001058e61d800082c322dc000415994860002048c0910001055601283d882a708a4000414b96be00020a4cc8b000104fe7cc8000827738d40004135804a23ea099cdc9000104b66cc8000824b37740004123804a0c82090cc070001046e4758000822b299400041118fae000207dcacf000103c6538800081df0dec00040ed81e20002075c0ef0001039e075800081bf0d1c00040dd869a000206dc34f000103661a48000819b009406c40c587ce000205dc3e9000102c61ef80008157088c00040578436000201dc221000100be1c38000805b0df4000401b86fe0002009c013005a082401d83ba8027))) (q (q (ReplayFast.packedGroup 6 0xc39f80170492017c33e80010b2a00142d5877f00460f4c004400580061a8c00781670dfa10e40a089170d120c3c099807900ae04f40a68011085a0eba000c0150006005c0068249000e0064007800300be0924003877f0ef60edc3738141000a000c3518001001e031c06085b1041e12043454019801e000c35181670dfa047c01f80270872050448b82591afe01e418780d5010a2f641704017800e000c3518162802b00340234005828e037400280ab071d00360038003002a0034792824100e900360068015000e000c3518001001e0144124867d0c9e00a400b80530c362c9c4a0401781da2afc0b04015800e000c351816300ea3404124400d800e000c0078115025601d2003c0010032003400b8f750006001c00a85c70efe1dec1518e5b163a365c3388ab88033005c0038046802f000c3538200801b000c0008126800f001c7c98002800f000c5008ea31e26007400781530d4600b404a8e8304b22ca40a480d901da023456a80791202161c3b785b504ba1332001c0030412001c1088325059e102c00b8209001e0a9c72a802a800f000c003800d002e1cfc104804704861d2400781990032009c45783bb0e421b2c2c5806880330874104804104150036001801f0006005c0068003001e001c02881fd0412000411982631b3a2d640fc862f11b100360078007001a000c0268016801b000c003801b002d000e0068003000e000402381a3001e06841b1803b0a8e0492006c003000e00341b180070002003c0d1803b034204941db84ab157500360078363000202c408a811108423b5471f8019001a0b5c0fa4009937e1dfc3bd80891815000e0048003004227cc54385a51f160a9472d8047133a139c67389ec8043000c54385a50012001c0078391003600840618fbd13f226944458d3519ce1bdc3f2883b006636fc5298c0b02be3192019c007001e00962f88025085610b43d980108043001c00d8003150e0024007839100420fe43bf877b1b7e383460582a302d6148c273815480432a1c010888b0e9200cc69a80b50e46067453340338e92222c0078a87006603242f8829107a204cc03c877d02a235dc71d4021950e003c1c88d43133e1e445898d971cb6020a001c00313e6002400189bf000e003c7c488af0042179402a4021825a17ec0bf40038012001c000801b000603e44d288ad1292271c4fc86450bca166c52984fd19ce222c69a890d0dee1c1c38a87c5062a2f7c416888f0f6203f43e74003800e006c00780090002000c4e0888d12722654533803d0042102c4dd802b8be2009609983af075a054462140038012001c00d802500021d247ba802b0bca222c01c80b5000500e60008021128500ae0008f750e92001c7a68415006602d43918b3f007200f454680430056255a021c23f02e210f4512403980022c4c49e40338002250c01e89da804b267c6a18e550f1e179434a40098066002401289f3133a222c0008a87000e19a44a087491922164c72d8e5d00961f141e88e5910661df437380fb12b6010c0458117022616b476384c3092900ce01c80070332002454385a5004a1cfc00789a5111601143228027006601263658e51181501160008949000e19a44f08f0f037e1dec2918e59157100e60048a870072222c022877f0ef60fe47498c0b05461d243e285230ded011600386fd001e245c038403980122a1c012873f000e012401c813700d5002600489bf008a00244f94045801e001c0288009004a1cfc00080550c8a193c4ce89410e92256c4d78045097e18fc0844055933a27640008f75007a2502028c03b0d9a03ec6158abf01da04fa004c025000e014437e8199001e271c02a802704b226ec004809680a3001c37e8199004a1cfc0078b59009a0144322803300ab22bc2cd862f0e4234142ef40518dfa2d6412c807b0e4222bc462404d823e009c2fd825900f635fc21687348093001c0cc8001001e26944a78937132603dc25f80270d2a2362012c0250b4a011e00780b100020ad40ba403980023dd400783910b2a1dfc0ee877b181636c42918134804b001c2188025137e038c09489d900023dd406789f2804b001c00dc00f022a00660078039016200040b480ef08423b5425e800d06c1001e0038017000e000411982010032087400d824306ea009410882430412098c19282a90cbe233c5538877059e01740f781b901a616fc08c4025800e006410e801b04860804012800f004e39ec1048e930cbe33a443b87b910822d5a013c4e5018a009a012c73f000e082400c821d0036090c105820119d2010200dc431000e009400d8016804b001c100865f0412003c1c8832505520b3c34c81950a9633a4522401b803200943cf801a80631e7c01c80b1005e013200dc00f0162006c2108190804f047c63184e4804b001c1048019043a082c07980588033001c00c801f84120aa43c78087054d006600380170032001c1048201001e0e4432f801d048633a443b8e930f921f0440a801f03fa166c31784870eee02e40918b570bbe07fc28d82bc803f006400781531d060824000820b0c3e0c6200ec01d004d006e000800f1daa38fc07780c11756036a00cc00f003200d2003cc1f003e000400d82e7000e00c40d18025038a13f4010896313d639bc4fc82f303ee390c69a83151ad21c1a010c4fd0b36003c1c884870c5e) (ReplayFast.packedGroup 4 0x27f400680010e19002600480050dfa1b7428480ef02ae01cc09d400981c600160058009000227f4457800113ce27f44d080030e5a1cbc3bd877f07a6000c002809d17261f22005c001001600244d0800f002327bc0008027025d003e000800b001e00d44f7400f801600b40a58012801700040018a630013003c004800b00221e7c05880ef0842061471f8ed508b611745d580c10325002e000803113dd0026000800f000e27f44c68011138600544af862f165626cc004800b000227f431789e70d56270c2ca89450cde005c2e084c51a5e121c692805a802f00044fe862f13ce19bc2ca865f0e5a1cbc3bb831d00b6121a005c0ef02b631e400580ef002e1cd43998753020a10a405483610a56029c371401781de1e7c00b8ad50562019c073842701b6156c372401781de035c29586dc802b000400380111386003c3cf89fd005e0c343178b2b136602fc0bc40118002003c00389fd0b3618bc00880010306013c0778101068900460078001061a00bc3cf8187017e048409889ee801f001c2188001000600144fe80cf13b9001e000800713de0036077879f0349002600089ee800f0004002800313ba10c44fe8fbf0311001600088a480070914000c0070006000435686b5042202dc0fe40018002001c08780028003005400680070cd2)) (q (ReplayFast.packedGroup 2 0x2472a89fc8013000c0008295020e001e0028001006d0016001800113e9000e00089ef000a000c004800113fa001c00080491385002600089ef0002001437e8b59000627f4003c0010319000e00080030012001c00889a0801300044f780050006038c0264003800600044c68cbb000227bc00080090e42) (ReplayFast.packedGroup 1 0x8005000e27f43918003001227bc00588af0049002e00089a10bd227f2001c00300020a52004c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463183 : (runProg 6 (evenMask 217) (s2463183,get4 s2463183 0) p2463183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h43 h44 h51 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2463183 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,Z854,Z1529,(R u110 Z2363 110)⟩,⟨⟨(R u7 Z296 7),Z3911,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1037,Z1693,Z2579⟩,⟨⟨(R Z495 u27 27),Z3987,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1194,Z1879,Z2782⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,(R u91 Z1406 91),Z2043,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3586,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z886,(R u91 Z1561 91),Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3931,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1076 6),Z1725,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z554,Z4007,Z554,Z554⟩,(R Z1237 u27 27),(R u6 Z1921 6),Z2806⟩,⟨⟨(R u71 Z723 71),(R Z4099 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,(R (R Z1612 u64 64) u160 160),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u65 Z399 65),Z3947,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),(R u43 Z1757 43),Z2662⟩,⟨⟨Z599,(R Z4027 u53 53),Z599,Z599⟩,Z1309,(R u7 Z1967 7),Z2862⟩,⟨⟨Z760,Z4119,Z760,Z760⟩,Z1486,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3372⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3854,(R u6 Z262 6),(R u6 Z262 6)⟩,Z992,Z1638,(R u57 Z2496 57)⟩,⟨⟨Z450,(R Z3969 u53 53),Z450,Z450⟩,(R u71 Z1156 71),Z1827,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 (R Z1369 u89 89) 91),(R u71 Z2003 71),Z2904⟩,⟨⟨(R u1 Z795 1),(R Z4146 u127 127),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z863,Z1533,(R u110 Z2368 110)⟩,⟨⟨(R u71 Z302 71),Z3915,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,Z1701,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z522 u107 107),Z3991,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1202,Z1886,Z2786⟩,⟨⟨(R u7 Z695 7),(R Z4085 u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2051,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3608,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z895,(R u91 Z1566 91),Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),Z1733,(R u51 Z2650 51)⟩,⟨⟨Z566,Z4011,Z566,Z566⟩,Z1272,(R u70 Z1938 70),Z2814⟩,⟨⟨(R u71 Z730 71),Z4104,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3317⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,Z963,Z1617,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z424,Z3953,Z424,Z424⟩,(R u7 Z1129 7),(R (R Z1796 u107 107) u115 115),Z2667⟩,⟨⟨Z607,(R Z4031 u127 127),Z607,Z607⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),Z2875⟩,⟨⟨Z768,Z4132,Z768,Z768⟩,Z1491,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3378⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3896,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1000,(R u1 Z1647 1),Z2541⟩,⟨⟨Z457,(R Z3973 u124 124),Z457,Z457⟩,Z1170,Z1839,Z2764⟩,⟨⟨(R u6 Z647 6),Z4051,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,Z2013,Z2908⟩,⟨⟨(R u1 Z804 1),Z4151,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R u110 Z2304 110),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,Z872,Z1538,(R u110 Z2374 110)⟩,⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1057,Z1710,(R u51 Z2600 51)⟩,⟨⟨Z530,Z3997,Z530,Z530⟩,Z1212,Z1895,Z2791⟩,⟨⟨(R u7 Z703 7),(R Z4089 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2063,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,(R u51 Z905 51),Z1587,(R u43 Z2395 43)⟩,⟨⟨(R u1 Z373 1),Z3939,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1744,(R u51 Z2654 51)⟩,⟨⟨Z576,Z4015,Z576,Z576⟩,Z1280,(R u110 (R u70 Z1946 70) 110),(R Z2830 u53 53)⟩,⟨⟨Z743,Z4109,Z743,Z743⟩,(R Z1478 u125 125),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3321⟩⟩,⟨⟨⟨Z189,Z3811,Z189,Z189⟩,(R Z976 u148 148),Z1622,(R u110 Z2462 110)⟩,⟨⟨Z433,Z3957,Z433,Z433⟩,(R u71 Z1142 71),Z1800,Z2692⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,(R u91 Z1354 91),(R u71 Z1988 71),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z777,(R Z4137 u124 124),Z777,Z777⟩,Z1496,Z2267,Z3385⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3901,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1004,(R u1 Z1656 1),Z2553⟩,⟨⟨Z466,(R Z3977 u127 127),Z466,Z466⟩,Z1178,Z1848,Z2768⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,Z2023,(R u57 Z2926 57)⟩,⟨⟨(R Z814 u145 145),(R Z4160 u53 53),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,Z1550,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),Z1720,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4001,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u6 Z1909 6),Z2796⟩,⟨⟨(R u71 Z714 71),Z4094,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,(R u57 Z2074 57),Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z926 91),Z1595,(R u43 Z2401 43)⟩,⟨⟨(R u1 Z382 1),Z3943,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1105,(R u51 Z1749 51),Z2658⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,(R (R Z1292 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z751,Z4114,Z751,Z751⟩,Z1482,(R (R Z2167 u105 105) u122 122),Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3818,(R u6 Z257 6),(R u6 Z257 6)⟩,Z981,Z1634,(R u110 Z2474 110)⟩,⟨⟨Z442,Z3963,Z442,Z442⟩,(R u71 Z1150 71),(R (R Z1820 u44 44) u164 164),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,(R u91 Z1365 91),(R u71 Z1997 71),Z2896⟩,⟨⟨Z786,(R Z4142 u53 53),Z786,Z786⟩,Z1502,(R (R Z2274 u107 107) u124 124),Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3905,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1029 u5 5) u53 53),(R u65 Z1670 65),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z473,Z3981,Z473,Z473⟩,Z1187,Z1852,(R Z2777 u53 53)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4061,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1396 u27 27),Z2034,Z3158⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4164 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R u110 Z2359 110),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z856,Z1530,(R u110 Z2365 110)⟩,⟨⟨(R u7 Z297 7),Z3912,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1039,Z1695,Z2580⟩,⟨⟨(R u91 Z503 91),Z3988,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1196,Z1881,Z2783⟩,⟨⟨(R u7 Z688 7),Z4081,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1407 91),Z2045,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3598,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z889,Z1562,(R u43 Z2387 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3932,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1077 6),Z1727,Z2647⟩,⟨⟨Z557,Z4008,Z557,Z557⟩,Z1269,(R u6 Z1924 6),(R u51 Z2811 51)⟩,⟨⟨(R u71 Z726 71),Z4100,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z954,(R (R Z1613 u64 64) u160 160),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3948,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),(R u51 (R u43 Z1760 43) 51),Z2663⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u7 Z1968 7),Z2863⟩,⟨⟨Z761,(R Z4120 u124 124),Z761,Z761⟩,Z1487,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3373⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3866,(R u6 Z263 6),(R u6 Z263 6)⟩,Z995,Z1639,(R u57 Z2497 57)⟩,⟨⟨Z451,(R Z3970 u53 53),Z451,Z451⟩,Z1158,Z1828,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),(R Z4047 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u71 Z2004 71),Z2905⟩,⟨⟨(R u1 Z798 1),(R Z4148 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,Z866,Z1534,(R u110 Z2369 110)⟩,⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),Z1704,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,Z1204,Z1889,Z2787⟩,⟨⟨(R u7 Z697 7),Z4086,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,Z2054,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3609,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z896,(R u91 Z1571 91),Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),Z1736,(R u51 Z2651 51)⟩,⟨⟨Z569,Z4012,Z569,Z569⟩,Z1274,(R u110 (R u70 Z1940 70) 110),Z2815⟩,⟨⟨(R u71 Z732 71),Z4105,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3318⟩⟩,⟨⟨⟨Z164,Z3750,Z164,Z164⟩,(R Z972 u148 148),Z1618,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z425,Z3954,Z425,Z425⟩,(R u7 Z1130 7),(R (R Z1797 u107 107) u115 115),Z2685⟩,⟨⟨Z609,Z4032,Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z771,Z4133,Z771,Z771⟩,Z1492,Z2260,Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3897,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1001,(R u1 Z1649 1),Z2547⟩,⟨⟨Z459,(R Z3974 u124 124),Z459,Z459⟩,Z1172,Z1841,Z2765⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2016,Z2909⟩,⟨⟨(R u1 Z806 1),(R Z4152 u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R u110 Z2306 110),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,Z1543,(R u110 Z2377 110)⟩,⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1060 6),Z1715,(R u51 Z2606 51)⟩,⟨⟨Z532,Z3998,Z532,Z532⟩,Z1213,(R Z1900 u69 69),Z2792⟩,⟨⟨(R u7 Z704 7),Z4090,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1429,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u51 Z911 51),Z1589,Z2396⟩,⟨⟨(R u1 Z376 1),Z3940,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1745,(R u51 Z2655 51)⟩,⟨⟨Z577,Z4016,Z577,Z577⟩,Z1281,(R u70 Z1947 70),Z2835⟩,⟨⟨Z745,(R Z4110 u124 124),Z745,Z745⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2154 110),Z3323⟩⟩,⟨⟨⟨Z190,Z3813,Z190,Z190⟩,(R Z977 u148 148),Z1627,(R u110 Z2463 110)⟩,⟨⟨Z434,Z3958,Z434,Z434⟩,(R u71 Z1144 71),Z1803,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R u123 (R u91 Z1355 91) 123),(R u71 Z1991 71),Z2889⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,Z1497,(R (R Z2270 u107 107) u124 124),Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3902,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1005,(R u1 Z1658 1),Z2554⟩,⟨⟨Z468,(R Z3978 u127 127),Z468,Z468⟩,Z1181,Z1849,Z2770⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4058 u53 53),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1393,Z2025,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z821 65),(R (R Z4161 u53 53) u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R u110 Z2356 110),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,(R Z1555 u27 27),(R u43 Z2383 43)⟩,⟨⟨Z315,Z3926,Z315,Z315⟩,(R u6 Z1071 6),Z1721,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4002,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2797⟩,⟨⟨(R u71 Z717 71),Z4095,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u43 Z2076 43) 57),Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z929 91),Z1601,Z2406⟩,⟨⟨(R u1 Z383 1),Z3944,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,(R u43 Z1751 43),Z2659⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),Z1958,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z752,Z4115,Z752,Z752⟩,Z1483,(R u43 Z2181 43),Z3351⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3823,(R u6 Z258 6),(R u6 Z258 6)⟩,Z984,Z1635,(R u110 Z2476 110)⟩,⟨⟨Z443,Z3964,Z443,Z443⟩,(R u71 Z1152 71),(R (R Z1823 u44 44) u164 164),Z2742⟩,⟨⟨(R Z627 u69 69),(R Z4043 u53 53),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 (R u91 Z1366 91) 123),(R u71 Z1999 71),Z2900⟩,⟨⟨Z787,Z4143,Z787,Z787⟩,Z1505,Z2276,Z3413⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3906,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1032,(R u65 Z1673 65),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z474,Z3982,Z474,Z474⟩,Z1189,(R (R Z1875 u5 5) u53 53),(R Z2778 u53 53)⟩,⟨⟨(R u70 Z676 70),(R Z4062 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1402 91),Z2035,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z845,(R Z4165 u124 124),Z845,Z845⟩,Z1525,(R u110 Z2360 110),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,Z858,Z1531,(R u110 Z2366 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3913,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1696,Z2583⟩,⟨⟨(R u91 Z506 91),Z3989,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1198,Z1883,Z2784⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1409 91),Z2048,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3602,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z892,Z1563,(R u43 Z2388 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3933 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),Z1730,(R u51 Z2648 51)⟩,⟨⟨Z558,(R Z4009 u124 124),Z558,Z558⟩,Z1270,(R (R Z1926 u46 46) u166 166),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z727 71),(R Z4101 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2117,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z957,Z1614,Z2435⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3951,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1126 7),(R u51 (R u43 Z1763 43) 51),Z2664⟩,⟨⟨(R Z602 u5 5),(R Z4029 u124 124),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1316 u89 89),(R u7 Z1971 7),Z2869⟩,⟨⟨Z763,Z4121,Z763,Z763⟩,Z1488,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3375⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3868,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z998,Z1640,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,Z1163,Z1833,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4049,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,Z2005,Z2906⟩,⟨⟨(R u1 Z800 1),Z4149,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1511,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1536,(R u110 Z2371 110)⟩,⟨⟨(R u71 Z308 71),Z3917,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),Z1705,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,Z1207,Z1890,Z2788⟩,⟨⟨(R u7 Z700 7),(R Z4087 u124 124),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,Z2059,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z898,(R u91 Z1572 91),(R u43 Z2393 43)⟩,⟨⟨Z368,(R Z3937 u127 127),Z368,Z368⟩,(R u70 Z1095 70),Z1741,(R u51 Z2652 51)⟩,⟨⟨Z574,(R Z4013 u127 127),Z574,Z574⟩,Z1275,(R u70 Z1941 70),(R u51 Z2823 51)⟩,⟨⟨Z735,Z4106,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,(R Z973 u148 148),Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z428,Z3955,Z428,Z428⟩,(R Z1132 u151 151),(R (R Z1798 u107 107) u115 115),Z2686⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z772,(R Z4135 u53 53),Z772,Z772⟩,Z1493,Z2262,Z3382⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3899,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1002,(R u1 Z1650 1),Z2548⟩,⟨⟨Z460,Z3975,Z460,Z460⟩,Z1174,Z1846,Z2766⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,Z2019,Z2910⟩,⟨⟨(R u1 Z808 1),(R Z4158 u53 53),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R u110 Z2311 110),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R u65 Z27 65),(R u65 Z27 65)⟩,Z875,Z1544,(R u110 Z2380 110)⟩,⟨⟨(R u71 Z312 71),Z3923,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1716,(R u51 Z2610 51)⟩,⟨⟨Z535,Z3999,Z535,Z535⟩,Z1214,(R Z1901 u69 69),Z2793⟩,⟨⟨(R u7 Z706 7),Z4091,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u57 Z2070 57),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z919 u27 27),Z1590,Z2398⟩,⟨⟨(R u1 Z377 1),Z3941,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1746,(R u51 Z2656 51)⟩,⟨⟨Z578,Z4018,Z578,Z578⟩,Z1286,(R u110 (R u70 Z1949 70) 110),Z2836⟩,⟨⟨Z746,Z4111,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2156 110),Z3324⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3816,(R u6 Z255 6),(R u6 Z255 6)⟩,Z978,Z1629,(R u110 Z2464 110)⟩,⟨⟨Z437,Z3961,Z437,Z437⟩,(R u71 Z1146 71),Z1806,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,(R u123 (R u91 Z1357 91) 123),(R u71 Z1993 71),Z2890⟩,⟨⟨Z781,(R Z4139 u127 127),Z781,Z781⟩,Z1499,(R (R Z2272 u107 107) u124 124),Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3903,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1027 u5 5) u53 53),(R u1 Z1659 1),Z2560⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,Z1184,Z1850,Z2771⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,Z2028,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z824 65),(R Z4162 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R u110 Z2357 110),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3582,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,(R Z1557 u27 27),Z2384⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3929 u53 53),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1073 6),Z1722,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4005 u53 53),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2803⟩,⟨⟨(R u71 Z720 71),(R Z4097 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z947 u115 115),(R (R Z1609 u64 64) u160 160),Z2410⟩,⟨⟨(R u1 Z385 1),Z3945,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1113 7),(R u51 Z1752 51),Z2660⟩,⟨⟨Z593,Z4024,Z593,Z593⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1962 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,Z1484,(R u43 Z2183 43),Z3352⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3824,(R u6 Z259 6),(R u6 Z259 6)⟩,Z989,Z1636,Z2486⟩,⟨⟨Z446,Z3965,Z446,Z446⟩,(R u71 Z1153 71),(R (R Z1824 u44 44) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 (R u91 Z1367 91) 123),(R u71 Z2000 71),Z2901⟩,⟨⟨Z789,(R Z4144 u124 124),Z789,Z789⟩,Z1506,Z2289,Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3907,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,(R u65 Z1679 65),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u43 Z478 43),Z3983,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1190,(R (R Z1876 u5 5) u53 53),Z2780⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4077,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u91 Z1403 91),Z2038,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z847,(R (R Z4166 u124 124) u127 127),Z847,Z847⟩,Z1526,(R u110 Z2361 110),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,Z860,Z1532,(R u110 Z2367 110)⟩,⟨⟨(R u71 Z301 71),Z3914,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,Z1698,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u91 Z512 91),Z3990,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1200,Z1884,Z2785⟩,⟨⟨(R u7 Z694 7),Z4083,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2049,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3606,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z894,(R u91 Z1565 91),(R u43 Z2389 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3934 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1731,(R u51 Z2649 51)⟩,⟨⟨Z560,(R Z4010 u124 124),Z560,Z560⟩,Z1271,(R u70 Z1935 70),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z729 71),Z4102,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,Z2126,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨Z162,Z3691,Z162,Z162⟩,Z959,Z1616,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z421,Z3952,Z421,Z421⟩,(R u7 Z1127 7),Z1773,Z2665⟩,⟨⟨(R Z605 u5 5),Z4030,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),Z2871⟩,⟨⟨Z766,(R Z4122 u127 127),Z766,Z766⟩,Z1490,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3376⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3895,(R u70 Z271 70),(R u70 Z271 70)⟩,Z999,(R u1 Z1644 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z454,Z3972,Z454,Z454⟩,Z1168,Z1837,Z2753⟩,⟨⟨(R u6 Z644 6),Z4050,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,Z2011,Z2907⟩,⟨⟨(R u1 Z802 1),(R Z4150 u124 124),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R (R Z2302 u61 61) u173 173),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,Z870,Z1537,(R u110 Z2372 110)⟩,⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1056 u69 69),Z1707,(R Z2593 u122 122)⟩,⟨⟨Z529,Z3994,Z529,Z529⟩,Z1210,Z1892,Z2790⟩,⟨⟨(R u7 Z701 7),Z4088,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u124 124),Z2061,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3611,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u51 Z902 51),(R Z1584 u127 127),(R u43 Z2394 43)⟩,⟨⟨(R u1 Z370 1),(R Z3938 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1097 70),Z1742,(R u51 Z2653 51)⟩,⟨⟨Z575,(R Z4014 u127 127),Z575,Z575⟩,Z1277,(R u70 Z1944 70),(R u51 Z2824 51)⟩,⟨⟨Z739,(R Z4108 u53 53),Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3320⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,(R Z975 u148 148),Z1621,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z431,Z3956,Z431,Z431⟩,(R u71 Z1139 71),Z1799,Z2689⟩,⟨⟨Z613,Z4035,Z613,Z613⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,Z1494,Z2264,Z3384⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3900,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1003,(R u1 Z1653 1),Z2551⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,Z1176,Z1847,Z2767⟩,⟨⟨(R u70 Z664 70),Z4055,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,Z2022,Z2911⟩,⟨⟨(R u1 Z811 1),(R (R Z4159 u53 53) u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2317,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1549,(R u110 Z2381 110)⟩,⟨⟨(R u71 Z313 71),Z3924,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),Z1718,(R u51 Z2613 51)⟩,⟨⟨Z538,Z4000,Z538,Z538⟩,(R u57 Z1223 57),Z1905,Z2794⟩,⟨⟨(R Z709 u143 143),Z4093,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1434,(R u57 Z2072 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z925,Z1593,(R u43 Z2399 43)⟩,⟨⟨(R u1 Z379 1),Z3942,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),(R u43 Z1748 43),(R u51 Z2657 51)⟩,⟨⟨Z579,Z4019,Z579,Z579⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z749,(R Z4112 u127 127),Z749,Z749⟩,Z1481,(R u110 Z2161 110),Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3817,(R u6 Z256 6),(R u6 Z256 6)⟩,Z980,Z1630,(R u110 Z2473 110)⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R u71 Z1148 71),Z1812,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,(R u123 (R u91 Z1358 91) 123),(R u71 Z1994 71),Z2892⟩,⟨⟨Z784,Z4140,Z784,Z784⟩,Z1500,(R (R Z2273 u107 107) u124 124),Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3904,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1028 u5 5) u53 53),(R Z1661 u161 161),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z472,Z3980,Z472,Z472⟩,Z1186,Z1851,(R Z2776 u53 53)⟩,⟨⟨(R u70 Z673 70),(R Z4060 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,Z2033,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R u110 Z2358 110),Z3489⟩⟩⟩,⟨⟨⟨⟨Z35,Z3585,Z35,Z35⟩,Z884,(R Z1560 u27 27),Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3930 u53 53),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1074 6),Z1724,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4006 u53 53),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2804⟩,⟨⟨(R u71 Z721 71),Z4098,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u43 Z2080 43) 57),Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z951,(R (R Z1610 u64 64) u160 160),Z2412⟩,⟨⟨(R u65 Z396 65),Z3946,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),(R u51 (R u43 Z1754 43) 51),Z2661⟩,⟨⟨Z596,Z4025,Z596,Z596⟩,Z1306,(R u7 Z1965 7),Z2859⟩,⟨⟨Z758,(R Z4118 u53 53),Z758,Z758⟩,Z1485,(R u43 Z2188 43),Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3825,(R u6 Z261 6),(R u6 Z261 6)⟩,Z990,Z1637,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z448,Z3966,Z448,Z448⟩,(R u71 Z1155 71),(R (R Z1825 u44 44) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,(R Z4045 u124 124),Z633,Z633⟩,(R u123 (R u91 Z1368 91) 123),(R u71 Z2002 71),Z2903⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1508,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3908,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,(R (R Z1687 u105 105) u113 113),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u43 Z481 43),Z3984,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1191,(R (R Z1878 u5 5) u53 53),Z2781⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4078,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u91 Z1404 91),Z2042,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z849,(R Z4167 u127 127),Z849,Z849⟩,Z1528,(R u110 Z2362 110),Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463183 ok2463183)
