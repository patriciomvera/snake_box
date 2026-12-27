import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129454227529) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3277149) (lf 2886000675) (lf 2886000675)) (lf 279256166205636650) (lf 5302214727)) (node (node (lf 918828892453732484) (lf 130307900350637) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 12482723847) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244527) (lf 122060287819926)) (node (node (lf 117108525703317) (lf 7047159865) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 14832803997)) (node (node (lf 2214830107) (lf 3260687) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 15301738596) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 15772475619))) (node (node (node (lf 1597603) (lf 128108407095464) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 8781650092566125297862)) (node (node (lf 1695903) (lf 69826572574823) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 917511) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405487) (lf 14564368585)) (node (node (lf 1253401) (lf 139104060407996) (lf 1253401) (lf 1253401)) (node (lf 4058562945784431853606) (lf 125356405981236) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 97926681079912863791333380) (lf 2089183)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (lf 846777897163571364) (lf 8560262142083443769480) (lf 128108474425541))) (node (node (node (lf 1122439) (lf 130307900137643) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 12080685108) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 6107586579)) (node (node (lf 5570207763) (lf 131407411994831) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 13422362641) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064666533920) (lf 423388398255423514)) (node (node (lf 88520954912905) (lf 140203773386943) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 109964048269376) (lf 62126769446959) (lf 62126769446959)) (lf 8412670172896167501956) (lf 17248805081)) (node (node (lf 6375858207) (lf 3244337) (lf 6375858207) (lf 6375858207)) (lf 3825639449) (lf 129206509461699) (lf 61029808136231))) (node (node (node (lf 237573) (lf 59930565189709) (lf 237573) (lf 237573)) (node (lf 3154436131) (lf 15704563818) (lf 3154436131) (lf 3154436131)) (lf 139100906021021) (lf 121510599237781)) (node (node (lf 46731190509587) (lf 508967238281003088) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 17046683665) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 10404368998033204142098) (lf 3260675) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (lf 15503777987) (lf 1153042465383121056)) (node (node (lf 10625612834976808796176) (lf 3162439) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 3825541145) (lf 14027432139) (lf 8781695141208057757862)))) (node (node (node (node (lf 286739) (lf 57731139051561) (lf 286739) (lf 286739)) (node (lf 3615787041520735256611) (lf 3277151) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279255615845777434) (lf 7449731143)) (node (node (lf 253959) (lf 139104127590573) (lf 253959) (lf 253959)) (node (lf 3837174991453258285064) (lf 13422362631) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4362592287) (lf 135254830006422)) (node (node (lf 7822122132367603810436) (lf 8389492796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1017924579749298371) (lf 139103053717661)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 33538661720085) (lf 15435956326) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035271) (lf 15772442787))) (node (node (node (lf 172037) (lf 59930565173323) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 62127843418185)) (node (node (lf 139273) (lf 69826572574767) (lf 139273) (lf 139273)) (node (lf 128104447385737) (lf 17046683655) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117023) (lf 1794139)) (node (node (lf 48930482233367) (lf 8523726942) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040468655) (lf 138550545711156) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 14967070927)) (node (node (lf 14832607389) (lf 3162407) (lf 14832607389) (lf 14832607389)) (lf 846777897163456660) (lf 58829979623499) (lf 130307766132901))) (node (node (node (lf 1122313) (lf 129207851638955) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 12885991488) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 48933972369429)) (node (node (lf 5570256915) (lf 140203773452495) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 122610245001371)) (node (node (lf 119309428007061) (lf 1153061708313116862) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 126456722931776) (lf 62126769446953) (lf 62126769446953)) (lf 12027628456416746422278) (lf 17248805025)) (node (node (lf 14966595743) (lf 3195197) (lf 14966595743) (lf 14966595743)) (lf 532537) (lf 1053955576194228418) (lf 495453140528185382))) (node (node (node (lf 630813) (lf 68727060930661) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472877) (lf 990910679573102740)) (node (node (lf 46732801155093) (lf 508966138500743216) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 12839492372788570325020)) (node (node (lf 102814874558611) (lf 3178761) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 10805829785) (lf 3342663) (lf 10805829785) (lf 10805829785)) (lf 106115288604825) (lf 14027432133) (lf 1908841)))) (node (node (node (node (lf 1204357) (lf 7047028777) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3309933) (lf 15235063971) (lf 15235063971)) (lf 103916399648939) (lf 14966989007)) (node (node (lf 9961593105864873607174) (lf 1135037413930401964) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 4228341807) (lf 5973385241)) (node (node (lf 2080579607) (lf 141304224653533) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 11275206696) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 270245118056103956) (lf 138554169589866) (lf 270245118056103956) (lf 270245118056103956)) (lf 128107668906181) (lf 59930162520101))) (node (node (node (lf 1220741) (lf 495455339820105802) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 1187845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311931) (lf 14027448525)) (node (node (lf 1187977) (lf 69826438324303) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019871287689390) (lf 51133398278219)) (node (node (lf 3246879172297385738248) (lf 141304358953199) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 2214846487) (lf 3326247) (lf 2214846487) (lf 2214846487)) (lf 4228177943) (lf 12175328513094859710530) (lf 1062977070778040484))) (node (node (node (lf 79791760605864921497911300) (lf 1062978719843958954) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 14228168788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187765) (lf 51133264076821)) (node (node (lf 12013707411) (lf 1076488969238724782) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 15435874321) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 120960977551514)) (node (node (lf 7969822186296669536392) (lf 17249067201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 91882494649641645356941328) (lf 139650862661696) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 113812943986883) (lf 17248788641)) (node (node (lf 12819095703) (lf 3211583) (lf 12819095703) (lf 12819095703)) (lf 35737953542169) (lf 6241755211) (lf 131407277777095))) (node (node (node (lf 1417361) (lf 68727060930605) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 990910679573102740)) (node (node (lf 83418980840616371454885892) (lf 6577340466) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 14832853149)) (node (node (lf 120407194820755) (lf 3195149) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 44535120437257) (lf 6913024035)) (node (node (lf 12953329821) (lf 3342667) (lf 12953329821) (lf 12953329821)) (lf 105565532782744) (lf 15906480325) (lf 57731273498665)))) (node (node (node (node (lf 1335431) (lf 128108474212521) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3244399) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 16040714443)) (node (node (lf 1302663) (lf 62129856929895) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 15435874311) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705567) (lf 14564368537)) (node (node (lf 10268893331) (lf 140754468831452) (lf 10268893331) (lf 10268893331)) (node (lf 7449468971) (lf 105565196386356) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 14967070927)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 103915996995733) (lf 139654889193596) (lf 103915996995733) (lf 103915996995733)) (lf 8560262142083443769540) (lf 486445941139456036))) (node (node (node (lf 73735) (lf 495454789460115498) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 10201636888) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 6107603027)) (node (node (lf 1204243) (lf 110620845065368920025317422) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 423388948615282762)) (node (node (lf 84122774184073) (lf 141304358756543) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 7822338331541218279556) (lf 14967087313)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (lf 34088618868758) (lf 120410282221763) (lf 1062977070777794724))) (node (node (node (lf 7379454313395251101828) (lf 68727060930667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56627600613411) (lf 15301910628) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 396363501956268052)) (node (node (lf 801725406134829203) (lf 62129856946257) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167022243) (lf 917521) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728433) (lf 68725718605909)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 127007486189767) (lf 999920078052524192)) (node (node (lf 1318945) (lf 3195205) (lf 1318945) (lf 1318945)) (lf 3825639449) (lf 7315529805) (lf 128108608413863))) (node (node (node (lf 1679493) (lf 110016824881924623630434348) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 11274616839) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9298010295745849426076) (lf 16577667223)) (node (node (lf 99516339626131) (lf 16510632114) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 10201464856) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 981871590655615122) (lf 3326221) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (lf 3837283095438648967176) (lf 15504023779)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (lf 33539064487979) (lf 5436465227) (lf 7047274569))))) (node (node (node (node (node (lf 286725) (lf 62129454227497) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3342685) (lf 3422871587) (lf 3422871587)) (lf 279256166205636634) (lf 6375989323)) (node (node (lf 253969) (lf 139104127639757) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 12483354682) (lf 31338833158153) (lf 31338833158153)) (lf 35738356244511) (lf 135254830153878)) (node (node (lf 117110136316053) (lf 2072701) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 105564391079976) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 16980353229)) (node (node (lf 1946378261) (lf 3293455) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 119310502125765) (lf 15504007363))) (node (node (node (lf 873787397950718084) (lf 1925227) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 1712209)) (node (node (lf 1695919) (lf 62129856897103) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 1106032) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 14564368537)) (node (node (lf 18143619768341) (lf 1153060608667254972) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 97926681115943859833552900) (lf 1826975)) (node (node (lf 14832378013) (lf 3195173) (lf 14832378013) (lf 14832378013)) (lf 846777897163571348) (lf 8560262142083443753096) (lf 130307497681093))) (node (node (node (lf 1237127) (lf 131407411962059) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 12470404363979179180050)) (node (node (lf 1812127763) (lf 131407411994799) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 13422960712) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064398032928) (lf 122610379350219)) (node (node (lf 101715631349909) (lf 1153061708850118878) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 14967054497)) (node (node (lf 10805829787) (lf 3260721) (lf 10805829787) (lf 10805829787)) (lf 466997) (lf 129207314800843) (lf 495453140528414790))) (node (node (node (lf 368645) (lf 59930565189677) (lf 368645) (lf 368645)) (node (lf 56628003266595) (lf 917509) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 119311307415701)) (node (node (lf 46732801122323) (lf 508967238281003056) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 17046839422) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 10404369013426501156891) (lf 3293443) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 434227) (lf 119860995244116) (lf 434227) (lf 434227)) (lf 15503843527) (lf 1859683)) (node (node (lf 106113677910173) (lf 3211591) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703145) (lf 13758980293) (lf 9076843046387410583718)))) (node (node (node (node (lf 548883) (lf 7584161865) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3318163) (lf 11208532131) (lf 11208532131)) (lf 105016045559987) (lf 7449862223)) (node (node (lf 385055) (lf 1135037413930598604) (lf 385055) (lf 385055)) (node (lf 3837174995301750325256) (lf 13422878792) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 8523358271) (lf 1777753)) (node (node (lf 7822230220957683957892) (lf 8389361724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 270246767524986916) (lf 138553901154406) (lf 270246767524986916) (lf 270246767524986916)) (lf 114912455614601) (lf 8634112179769926238370))) (node (node (node (lf 303109) (lf 59930565173291) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026805) (lf 12396576851988690042896)) (node (node (lf 270353) (lf 69826438324327) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 17046757502) (lf 128104984289417) (lf 128104984289417)) (lf 140200551866543) (lf 52233044189267)) (node (node (lf 48930482233365) (lf 8523726910) (lf 48930482233365) (lf 48930482233365)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 17114587355)) (node (node (lf 8117414157133615939732) (lf 3211559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228325415) (lf 58829979639883) (lf 128108474179749))) (node (node (node (lf 40134926082057) (lf 1071986469458690250) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 13422362629) (lf 125906229502117) (lf 125906229502117)) (lf 95507501207548606221221916) (lf 51132995625029)) (node (node (lf 3025491222364862709779) (lf 140203773452463) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 122060556427466)) (node (node (lf 6789122479188201341064) (lf 1148553160883421374) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 128655746220096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 17248788697)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (lf 466985) (lf 1053962173398221003) (lf 495452590436827174))) (node (node (node (lf 630829) (lf 62129722662989) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 120960776315028)) (node (node (lf 46732801187861) (lf 811091) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 14832853205)) (node (node (lf 120407060603027) (lf 3211529) (lf 120407060603027) (lf 120407060603027)) (node (lf 483379) (lf 14227996756) (lf 483379) (lf 483379)) (lf 40136939708425) (lf 6778806307)) (node (node (lf 12953329823) (lf 3162443) (lf 12953329823) (lf 12953329823)) (lf 105565532881064) (lf 14832771277) (lf 62129454243941)))) (node (node (node (node (lf 1335429) (lf 128108608659657) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 103916399648923) (lf 16040730831)) (node (node (lf 1302673) (lf 9298226494919463764140) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 14630838362) (lf 92919941079177) (lf 92919941079177)) (lf 4228341791) (lf 5973286937)) (node (node (lf 2080563219) (lf 141304224653501) (lf 2080563219) (lf 2080563219)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 1576312102422429726)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 270246767524872212) (lf 139653681234026) (lf 270246767524872212) (lf 270246767524872212)) (lf 128106595131529) (lf 55531981545509))) (node (node (node (lf 1351813) (lf 495455339820105770) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 14027448521)) (node (node (lf 1319057) (lf 69826438324271) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287689374) (lf 51133398278171)) (node (node (lf 3246879176145877778440) (lf 141304358953151) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 125907840344261) (lf 17114587343)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (lf 34088618967078) (lf 113813212455107) (lf 8707908163813707907236))) (node (node (node (lf 110512261243017) (lf 1071985919098699946) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 14630469637) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187757) (lf 51132995510293)) (node (node (lf 10403111059) (lf 1144045712696787118) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 122060489179290)) (node (node (lf 7969822190145161576584) (lf 17249050817) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524526761) (lf 116561655005256) (lf 97318524526761) (lf 97318524526761)) (lf 13490512067) (lf 17248755921)) (node (node (lf 14966579351) (lf 3277119) (lf 14966579351) (lf 14966579351)) (lf 4362543157) (lf 7315497035) (lf 131407277777063))) (node (node (node (lf 1679505) (lf 68726792429645) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 1187975) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401697964) (lf 14967054535)) (node (node (lf 86321931657363) (lf 2023651) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 125354526933016) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 120409073901723) (lf 3244301) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 57729259970569) (lf 7181459523)) (node (node (lf 12953329817) (lf 3178833) (lf 12953329817) (lf 12953329817)) (lf 1531963) (lf 15906611405) (lf 7584161895)))) (node (node (node (node (lf 1597575) (lf 128108541542600) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3285391) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 14966972615)) (node (node (lf 1433735) (lf 69826572574827) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 8523341871) (lf 1777865)) (node (node (lf 10671562903) (lf 140754468831420) (lf 10671562903) (lf 10671562903)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 17114587355)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (lf 99517816152213) (lf 7969930299079227113608) (lf 468429893160960036))) (node (node (node (lf 188423) (lf 131407546245323) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 11274616837) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 5704933443)) (node (node (lf 1543675923) (lf 110621361578709332567638062) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260913) (lf 423388948615282714)) (node (node (lf 101715094462613) (lf 140204310388959) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688749) (lf 12483166266) (lf 62125695688749) (lf 62125695688749)) (lf 8412634141899923931268) (lf 17248805085)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (lf 34088216215574) (lf 129206375243971) (lf 1892455))) (node (node (node (lf 237585) (lf 62129722712141) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 15435874309) (lf 3154452519) (lf 3154452519)) (lf 103916399665309) (lf 414377900465750036)) (node (node (lf 1220629) (lf 62129856946225) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 1187952) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728417) (lf 51133398294557)) (node (node (lf 50031738740763) (lf 3195139) (lf 50031738740763) (lf 50031738740763)) (node (lf 797232803100295312) (lf 128656283091016) (lf 797232803100295312) (lf 797232803100295312)) (lf 15503794375) (lf 1153043565163249824)) (node (node (lf 35736342749209) (lf 3227973) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 6241755205) (lf 131407143297191))) (node (node (node (lf 1417373) (lf 110016824868412175078228012) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 14966907031)) (node (node (lf 117108525670547) (lf 17114783975) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 981886983818403986) (lf 3162383) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (lf 3837319124235667931144) (lf 15772459235)) (node (node (lf 2885984291) (lf 3277139) (lf 2885984291) (lf 2885984291)) (lf 33539064422427) (lf 5436465223) (lf 7047274537))))) (node (node (node (node (node (lf 548869) (lf 7047258185) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 3162463) (lf 6644097059) (lf 6644097059)) (lf 279256166205571098) (lf 7449731147)) (node (node (lf 385041) (lf 139104127639725) (lf 385041) (lf 385041)) (node (lf 2066251531580122365960) (lf 12885426183) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823350956091) (lf 135254427353238)) (node (node (lf 117110136348821) (lf 68726792364093) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 16980353181)) (node (node (lf 4093878299) (lf 3326223) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (lf 128106595147973) (lf 15504007331))) (node (node (node (lf 1089541) (lf 61030211084387) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 3219847) (lf 55528357404707) (lf 55528357404707)) (lf 846779546229620890) (lf 62127843434573)) (node (node (lf 927837191354318982) (lf 62129856897071) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716168319113) (lf 16912449543) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117051) (lf 119311307448473)) (node (node (lf 13745439023113) (lf 2089087) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (lf 828761849185206420) (lf 1663051) (lf 125909316706469))) (node (node (node (lf 1368199) (lf 131407411962027) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 12483338298) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 1744981)) (node (node (lf 3422740499) (lf 140203773485263) (lf 3422740499) (lf 3422740499)) (node (lf 10994736881380318609451) (lf 14227767313) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292766964886405152) (lf 122610379350171)) (node (node (lf 119307817394325) (lf 1153061708850118846) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695672361) (lf 119859653066816) (lf 62125695672361) (lf 62125695672361)) (lf 56629748359235) (lf 17248805073)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (lf 4362543145) (lf 129207314768067) (lf 495453140528414758))) (node (node (node (lf 630789) (lf 68726792478797) (lf 630789) (lf 630789)) (node (lf 6912532515) (lf 1089648) (lf 6912532515) (lf 6912532515)) (lf 106115557138589) (lf 121510330671253)) (node (node (lf 29139004497941) (lf 508967238280806448) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 92369177608216) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 12839352759550854397980)) (node (node (lf 102815008792731) (lf 3326211) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 10805829789) (lf 3227975) (lf 10805829789) (lf 10805829789)) (lf 106115288703129) (lf 14832738507) (lf 9076870068535266164902)))) (node (node (node (node (lf 548899) (lf 7584161833) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3342687) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 14027448523)) (node (node (lf 647199) (lf 1135037413930598572) (lf 647199) (lf 647199)) (node (lf 3837174995301750308872) (lf 14227767303) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956079) (lf 5973385289)) (node (node (lf 1237015) (lf 68726725247036) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 1826911)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 270246767524986900) (lf 139653412798566) (lf 270246767524986900) (lf 270246767524986900)) (lf 128107668906183) (lf 1876069))) (node (node (node (lf 565253) (lf 61030076801099) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 12396716465226540220432)) (node (node (lf 401425) (lf 61030076833871) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 52233044189259)) (node (node (lf 2066179465188917542920) (lf 8523595838) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (lf 4228276263) (lf 58829979607107) (lf 130307497435301))) (node (node (node (lf 79790579942186610048679940) (lf 1071986469458690218) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 13422862408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714830349899919622172) (lf 51132995624981)) (node (node (lf 10134659219) (lf 1144045712696983758) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 122060556427418)) (node (node (lf 7969714099905612644488) (lf 17249067261) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 12885819456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12027736546106405347334) (lf 17248788689)) (node (node (lf 12819095707) (lf 3309885) (lf 12819095707) (lf 12819095707)) (lf 466969) (lf 1679437) (lf 128108608643271))) (node (node (node (lf 9887797121271134814212) (lf 62129722662957) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 118761551593620)) (node (node (lf 83417800140907063963435012) (lf 811059) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 14832853197)) (node (node (lf 120409073885339) (lf 3227913) (lf 120409073885339) (lf 120409073885339)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 44535120453641) (lf 7181492323)) (node (node (lf 106113677893785) (lf 3195211) (lf 106113677893785) (lf 106113677893785)) (lf 105565532881048) (lf 15906513101) (lf 7047274597)))) (node (node (node (node (lf 1597573) (lf 128108608659625) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3162479) (lf 12013854883) (lf 12013854883)) (lf 103916399583387) (lf 13893198023)) (node (node (lf 1433745) (lf 1135037413527748780) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 15301640199) (lf 128104447402149) (lf 128104447402149)) (lf 8523341883) (lf 1777877)) (node (node (lf 10256524826167014998022) (lf 141304224522429) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 1576329145188204574)) (node (node (lf 3394471143134332141588) (lf 3195163) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 103916265447603) (lf 16912449648) (lf 103916265447603) (lf 103916265447603)) (lf 128107668971721) (lf 59930162274341))) (node (node (node (lf 1613957) (lf 495455339819909162) (lf 1613957) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 1187973) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504349) (lf 14027432137)) (node (node (lf 1450129) (lf 69826438291535) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 12080021521) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287591070) (lf 52232909905995)) (node (node (lf 3246879176145877762056) (lf 141304358887647) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 125908377215173) (lf 17114587295)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (lf 34088618967062) (lf 120410416455883) (lf 1044961022799544484))) (node (node (node (lf 6198790635083801870468) (lf 1941613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 414379549934633028)) (node (node (lf 12013723795) (lf 1144045712428351662) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 1810525)) (node (node (lf 7969822190145161560200) (lf 141304291885248) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783085) (lf 119860189937736) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 17248755873)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 5436448837) (lf 135805324288199))) (node (node (node (lf 1286277) (lf 68726792429613) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 10200743943) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9298023808194401697948) (lf 16577716441)) (node (node (lf 99516071190675) (lf 2023603) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 120409073868947) (lf 3260685) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550840499) (lf 128657491050586) (lf 12550840499) (lf 12550840499)) (lf 3837319128084159971396) (lf 7181459491)) (node (node (lf 7084274890716363292816) (lf 3211601) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638710399019) (lf 8707854109071898132676) (lf 62129454243913)))) (node (node (node (node (lf 1335443) (lf 128108541542568) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3309935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 16040714439)) (node (node (lf 1695879) (lf 62129856929871) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 15704342535) (lf 128104447402121) (lf 128104447402121)) (lf 8523341855) (lf 1777817)) (node (node (lf 10671546515) (lf 140754468700348) (lf 10671546515) (lf 10671546515)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 14832345243) (lf 3211553) (lf 14832345243) (lf 14832345243)) (lf 101716973625493) (lf 8560226109437932765320) (lf 486445941139210276))) (node (node (node (lf 319495) (lf 131407546245291) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 11275378728) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 5704933395)) (node (node (lf 1812111379) (lf 110621361574202983892762670) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 35738222010417) (lf 423388948615217178)) (node (node (lf 101715631349911) (lf 140204310388927) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416622121) (lf 138550948364346) (lf 35737416622121) (lf 35737416622121)) (lf 8412670170696942895236) (lf 14967087265)) (node (node (lf 4228112407) (lf 3178801) (lf 4228112407) (lf 4228112407)) (lf 1515577) (lf 129207314784459) (lf 61029808365607))) (node (node (node (lf 368657) (lf 62129722712109) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 414379549934518292)) (node (node (lf 29138736029715) (lf 62129856716849) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 16912449553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197695665) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (node (lf 864788446912544912) (lf 13422690376) (lf 864788446912544912) (lf 864788446912544912)) (lf 13893165251) (lf 1153043565163184288)) (node (node (lf 35736342732825) (lf 3293509) (lf 35736342732825) (lf 35736342732825)) (lf 4362543145) (lf 7315497029) (lf 9076870068535266394310))) (node (node (node (lf 1679517) (lf 139104127639781) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 16577716375)) (node (node (lf 117110136283283) (lf 2089207) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 139648178307096) (lf 11879686309) (lf 11879686309)) (lf 3615931174303144902723) (lf 14832804045)) (node (node (lf 981886983952621714) (lf 3211535) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (lf 3837319128084159971336) (lf 15369789635)) (node (node (lf 3422855203) (lf 3178845) (lf 3422855203) (lf 3422855203)) (lf 34638576115755) (lf 6376005711) (lf 57731273269289))))) (node (node (node (node (node (lf 286727) (lf 7047258153) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3211615) (lf 6644129827) (lf 6644129827)) (lf 270248416591036442) (lf 6375989319)) (node (node (lf 647185) (lf 139104127590605) (lf 647185) (lf 647185)) (node (lf 3837174995301750325284) (lf 12886007872) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4362592303) (lf 1108007568620961942)) (node (node (lf 6641530511650192507012) (lf 8389492828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 6241361947) (lf 3227925) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 128658296356966) (lf 29140480991253) (lf 29140480991253)) (lf 110514274869385) (lf 15772442819))) (node (node (node (lf 73733) (lf 61030211084331) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 855786745484361882) (lf 62127843434569)) (node (node (lf 1187857) (lf 69826572574799) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117039) (lf 14564270233)) (node (node (lf 18143619768329) (lf 69826438225983) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 12080513076) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 17114587295)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (lf 846776247694688404) (lf 50032947060803) (lf 130307766132933))) (node (node (node (lf 1630343) (lf 131407411765419) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 12885426181) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 48933972369477)) (node (node (lf 5570224147) (lf 140203773485231) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 14228267092) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 121510733373595)) (node (node (lf 119307280490633) (lf 1153061708849987774) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (lf 56630151028807) (lf 14966988961)) (node (node (lf 12819112095) (lf 3178813) (lf 12819112095) (lf 12819112095)) (lf 4362543129) (lf 981897982156300482) (lf 468430992672604198))) (node (node (node (lf 368669) (lf 68726792478765) (lf 368669) (lf 368669)) (node (lf 6912598055) (lf 16912449541) (lf 6912598055) (lf 6912598055)) (lf 139101174472885) (lf 120960776315076)) (node (node (lf 46731190542357) (lf 508967238012370992) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 98966247473176) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 12839492372788972978204)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 1646665) (lf 7181475939)) (node (node (lf 106113677910169) (lf 3293511) (lf 106113677910169) (lf 106113677910169)) (lf 101716973658265) (lf 15906480331) (lf 9076870067985174806694)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129453998121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3342691) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 14027448519)) (node (node (lf 647215) (lf 1067481769849749676) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 14228185172) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956063) (lf 48933972287513)) (node (node (lf 1677910035) (lf 68726725247036) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 252230719546621972) (lf 15704391786) (lf 252230719546621972) (lf 252230719546621972)) (lf 128107132035269) (lf 59930162520133))) (node (node (node (lf 1122437) (lf 61030076801067) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 139269) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 114912858317001)) (node (node (lf 663569) (lf 61030076833839) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 10201735192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 52233044189211)) (node (node (lf 3246879176145877778452) (lf 69826371108926) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 2214846491) (lf 3309863) (lf 2214846491) (lf 2214846491)) (lf 3422871575) (lf 12175256455500821782594) (lf 1062977070778040516))) (node (node (node (lf 79791760533807327459983364) (lf 1071986469458493610) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 46734814781461)) (node (node (lf 10403094675) (lf 1144045712696983726) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 7969822190145161576596) (lf 141304359002305) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494649641645491191824) (lf 138551351017536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12027736546106338197510) (lf 14832771233)) (node (node (lf 14966579355) (lf 3162431) (lf 14966579355) (lf 14966579355)) (lf 35737953542185) (lf 5167996997) (lf 135805726957799))) (node (node (node (lf 1286289) (lf 68727060930637) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 120960574849172)) (node (node (lf 83418980732527781374738436) (lf 679987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 16980353243)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (lf 48933166964745) (lf 6913024067)) (node (node (lf 10805813401) (lf 3293515) (lf 10805813401) (lf 10805813401)) (lf 101716906541208) (lf 14832738501) (lf 57731273498697)))) (node (node (node (node (lf 1204359) (lf 128108608430249) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3211631) (lf 15235080355) (lf 15235080355)) (lf 105015911276715) (lf 14966972619)) (node (node (lf 1695889) (lf 1957999) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 15301927012) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705583) (lf 14564368585)) (node (node (lf 87421443301523) (lf 139104127525053) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 1827035)) (node (node (lf 10805813403) (lf 3244315) (lf 10805813403) (lf 10805813403)) (node (lf 103915996995749) (lf 17046683760) (lf 103915996995749) (lf 103915996995749)) (lf 128107132035209) (lf 486445941139456068))) (node (node (node (lf 1105927) (lf 486447590205374506) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608580) (lf 10200743941) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 68723570860085) (lf 941365585509941392)) (node (node (lf 1712273) (lf 69826438291503) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 12080783412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1144019321196232862) (lf 52232909905947)) (node (node (lf 88520954929301) (lf 141304358887615) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 14967087321)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (lf 30789681332246) (lf 129206509478091) (lf 1062975421309026468))) (node (node (node (lf 7379382255801213173892) (lf 62129722712165) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 15301640197) (lf 2751782947) (lf 2751782947)) (lf 139101174472891) (lf 414379549934632980)) (node (node (lf 12013756563) (lf 62129856946281) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 106115557105825) (lf 51133398294605)) (node (node (lf 1269787) (lf 3162371) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 125357748158536) (lf 106114751783081) (lf 106114751783081)) (lf 13893181639) (lf 1153043565163249872)) (node (node (lf 8191210140627843104918) (lf 3178821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825639465) (lf 6241787981) (lf 135805324288167))) (node (node (node (lf 1417349) (lf 110016382146554406048989228) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 10201653272) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298023808194401632412) (lf 16577667271)) (node (node (lf 117108257235091) (lf 1859763) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 128653061865496) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 837756402579759250) (lf 3293453) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148170915) (lf 14630649946) (lf 12148170915) (lf 12148170915)) (lf 3246987285079943315464) (lf 106993846205060452603936802)) (node (node (lf 1335331) (lf 3244369) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 1695823) (lf 62129454243881)))) (node (node (node (node (lf 1597587) (lf 128108541313192) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 16040845519)) (node (node (lf 1433759) (lf 62129856929839) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 96114251527134608856825886) (lf 14564270233)) (node (node (lf 711652314142883974) (lf 1153060608667254972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 97926090784102505085681668) (lf 1827023)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (lf 103915996881045) (lf 8560262138234951729288) (lf 130307766132963))) (node (node (node (lf 581639) (lf 130307900334251) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 12080021509) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 6107586627)) (node (node (lf 3422724115) (lf 140203773485287) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 12886089792) (lf 58827831861283) (lf 58827831861283)) (lf 292768064666533936) (lf 414381199000682522)) (node (node (lf 119309428007063) (lf 140204310257855) (lf 119309428007063) (lf 119309428007063)) (node (lf 62125695688745) (lf 139650460008506) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172895966150788) (lf 14967054545)) (node (node (lf 6375596055) (lf 3211569) (lf 6375596055) (lf 6375596055)) (lf 4362543157) (lf 120410416439491) (lf 56631493189671))) (node (node (node (lf 630801) (lf 68726792478821) (lf 630801) (lf 630801)) (node (lf 6912548903) (lf 15704342533) (lf 6912548903) (lf 6912548903)) (lf 139100906021037) (lf 121510599237829)) (node (node (lf 46730922074131) (lf 62129722499121) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 3227907) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864788446778294416) (lf 138551887888456) (lf 864788446778294416) (lf 864788446778294416)) (lf 127007486173379) (lf 1153043564894748832)) (node (node (lf 10625473221738958618640) (lf 3342661) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4362543129) (lf 7315628109) (lf 9076870068535266394278))) (node (node (node (lf 1679533) (lf 130307900350669) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 12080701492) (lf 26940786663433) (lf 26940786663433)) (lf 4362592315) (lf 135254830153926)) (node (node (lf 99516339658901) (lf 2023655) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 98967321215016) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 16980353237)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 837768498751226002) (lf 128658162139236) (lf 837768498751226002) (lf 837768498751226002)) (lf 3837319128084159954952) (lf 15369789603)) (node (node (lf 6644080675) (lf 3195229) (lf 6644080675) (lf 6644080675)) (lf 2287666513556575436826) (lf 7449747535) (lf 7584161893))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x299c4a98a63196a291a670c065146e04345188a29004a040c0a8866d0d0a161c02c4c9f80ca28dc0868c9f149e1a345258cdf80a6054c3a4868299bb122c4954cc18ec609543ef4cb980ca28dc1f28a4707ce28ec5318cb58056009c4068c58995718e401680290db2196a64fc065146e0434081866b0e761a0a63bc7810fb9318e195827898bf122c4964c5986920a32625ccb914b5274e4c08a1b13a528be12a87c8939328944e44a2798be290a502c485125926163bd88f880cb01941ec8c7c850b17f465a4065821a327c51f811100ca26141e68029004e281447f88fd14b629ac09a81d9079a291c0888061145e0a146258c62940b043464f8065140a29ac1e68029004e04d40ec8c59149e1c840168029004e289c66f4a05947e01940138029079a327c0868111130a291c09a81d900c228bc142892b125a182c0f0899b12b228143898c3719b90a16015802708fa0ec424a8a4308a2139c272833907c60a124c2c98511fe23f452d8a6b091632aa636ca23140926161e6802d0052009c09a81d9130a29ac3908c5919be293c513c69b0cba292c36a86890eba150c3118576930b0f342458c6d18ee23bc5278c37130901960328a2698e30dd45f54a27948e289c4a88a6a98ab0dd422883a0944f0f345238a3f144e23d447f8a5b19560ec424a8c71148628ec22883e3074231541248cb9989e295a513c02700520f3464f8135022204340308a2f005a289c0f0899b14c625644bd8cb9125624a424d809118ea181c2fe869b198132e65178a27197101960888c9f021a3384533806500c228bc0168029144e25345358a63091624b4495860b114222a452d809111fe25ec63b8959149e27f432e8c370dcd33861e6802d0052009c67086950d361d045278a4b0cb230dc477898514d623f43448a630a86202c2bd4985945e289c245892b125a0ecc3058713063a28344b3c09112ce2612670c9030972255466fc8fd18b232c66588a4e99bb31dc5274cdb886e100a66cc8f71099335e4778658996713fc2b24cad88ae247264fc10d193e29ac3498a4b0d22293c3458a63196623fc6568a5b07621fcc45087c9125233562a18cd38e1a1a02659cc351966156c4508a5a99a322d44944ccf98fa28fa666c5350f5d332e4508cc98eca1f0a663c7650f8d33163998cc39192250a660c577149532fe2ad87dc997b22dc4954c558fd21fe43f68c5499770cc40524cb9914e22a40484cb78a861f0a65ac5ff125132ce63f8682996330dc5298caf8e2e1a0a656c8ff14b632ae62b8a6299531bf4653c5310ccd32961b583b29327288c4c94ca38e1a24b2650c3750841327e47e869118b2293a64ec1d50969326e496860b1255326639980a4992f02440b0897d132b28944ca4c9588fa24b2649c46712390a161428a3a992311742104c8f8fe632363b687c4991714dc0404c898862242a643c7290b861b4a642c52b0ccd320e4448080990323f462c4c559496315452b4c7f8e1a24a2638c7fb18e130de0168029186d31f6015802918f70d8c1c74c79894a2eea63bc92d0d2a31d6386868298b31a5462c4c7398ba28fa638c02b004e0a22637c72d0d11318e5178a27125a24ac3058c6298db00b40148659149e1a54341870d0e4224b45354c6b8d2a1a0a634c5c50da5319e01580290725319637586cc98c722dc0484c6188d2020262fc36518bb00ac014838e98b7253448d4c598e421a0a62bc8a11255313e3b28c4e98ab28a40128249074223dc1bc83770f6a14a40114c5390d2295a628c0911897312c4bd4c4f805a00ac3cd4c4d8e561a22625c95913360782624c5470f8526b651089ac988f156c61a4c458a6a168a621c87d123531062ad87e2987f00ac013828c987b25fc4f2ca2113c930ee3b688f0987322ac4954c378c72196261ac6970d0930ce4a8869b0e421d7a618c94f185f119c48d4c2d933226e650d89b898570d9421b838a9853146c3cd4c278eca1e62612c86f10e201b2611c63911e130362f28c0c98430c341604c1f8f6a1ec42f88538982718746094c1d919618740524c1b85b2214a60cc76710ae20ca60bc21f074d30563b3885f1061304e19a80a498231e140114c0f82da05d40b98c0f00460b3416980810b6a0292607c16d02e616e42df808105920292606c5e71231302e20986cc98131dfc47c4c078672238a602c8570f2d300e44c88e09803036c32b4bff843e0e2a5fec38b17f7087c3db4bf991fa12b439a894a97ef036c1c74bf582ea1b325f9c4a308412fc612f83b297df038c1c64bed91f62fae3c088f897d3256c0074be781c6195a5e3c00f045e2f1a5f2c6f901012f8e2308bc097c30dec1be802297bf213442983070bce02025eec33104392f6e46388c501492f664be8bd780da2f564ae897097a722643e24bd192b2038c5e7c957001d2f363c385c510a12f2e3c3878900452f260078bc780da255c511896e978b1ffc3cc4bc392f6288c4f94bc1910a220c0404bbf8b862ef639786ca97770dd42288420977312544954bb790d22ed622089089767156c33f45518aa216fc2844bb184ca099c5d7c00f0122256c512897c975b25f40484bab86d623c25d4c5030a02212a5d3c2490f692e9659187f3164d2e8e5b387f316d52e861de83a1173f0f0c1e48b18973b2e745be87f317012e763f687ff17112e6e0bb80110101) (ReplayFast.packedGroup 6 0xe8c1d38bcb84920fc2422cdd31b2a0254049807100de252c6ee841f08422f2c0bc801d108a23e25e5c175179623e26eec6d506ea2adc4a6895115be34a455f4ddb821a0ed26ecc5c5179a10743694dd79a4a2b5a608c8690f2d2f2e04b809514e628d46088bcb11a1375647e86829ba7245456f8dd18852373e36a890a908b211416e4dcd90aa1ec26e5cabf1a522ada6e4c25f076d365639d87211b2a2b7c571870d0daa02d4059892d18be11f455f8d3909cd371e46a884a9b8b02cc05883bd07860f3455b8aaf0d32370e08181549b8321a44834d958dfe36526dfc8990eda1f0a60dc789183536f61b1838a9b77215448d4db988fa25126dbc47d11c6225c4a24db581fa0e9a6d9c249103d0fae1f5810307e136c6285866c9b5f08b46134dad8a16166a6cac7211b2936ae116879a9b53092415b4ce599ca212a6d3c8550f2d36962ad8ad2987b152461e80909b4722844944da181d20e3a6cfc25f0f893666116838a9b2b2b8c6cc8ab719c22afc1b1871715961cec6ca8ac70e1a1b5405a80b31b3e245c64a84e69a571a446954d9f8c721c3435c88f1125216943b1882d112e212c56b4d9d9142226c5698ad71b371e044254d998e763654571870d016a02cc62f892d157e11f423384e69b2f324455d4d9580e601bc38b870a9b2710ac2014d9186c623c2608ca73146a1e0c6084d8f845a0e4a6c6c25f1b170d241454d8981b603a41d18ab69a7f1d9c69f4d878692238a6c2c51b0ca9360e44d89289b031d9c42b87989aff20146144d7d97562aea6bdc429124135e647e88f89aef1bbc48e4d758c72195a6b9c5c90da5313647e8c4c9ae322ac3e14d6f86d60ed26b6c8ab0f8935ae44b87c49ad314643cb4d678e1a1b2a6b2c37311e1358e42a89209ac3217c4844d5f84be1f1a6aec63b0c7a2f226adc47f076935661bb8379004521863b388611aaf14743cb4d55850204d26a9c06f146a0e841d48379021135465378a31014e037c0738bc89a5b34b456b8d4f95b62fa63b388570ffe1e5a4adca2512b525764ae851517d12f665ec80909a9b242456f4d2d979e146c6964d4b86c60ed26a4c8ab19b9351e072838c9a8b10ac2604d4384aa1f126a0c3d306ca10ac1c54d3f90ae34d269ec70d0d9934ee4b7806c9a7310a44854d37886e242a69ac8051a4534ce4958d3188fa107a5e7c695158d25664ac8bce9a5f217c4834d2d8d362b0a695c0e90cad34a6220890a9a4f03a41c64d2590b2241a691c51b0f2d348604888b91306282c50e4d1f8d121a0c34d85649a3b1b7436f806c93d7288c4f544758a02178c29f447388ea01ec2394d1b81aa047a630c46b18c134662f685e90f5d345668a8d178e06221c48c4d1599063442689c1f10e0a1d6a688c91912361c146304d0f981a171a686c943128e12a46094d0b8be6020438288929a1317bc29c4d078bde14fa67fccfd110e222467f4d0594ba2964681c7790f6933fe5f2808108d6247267ec919123611a45f24cf987aa012c09a4be58df62f9267bc55d0a1133a61f481f302a5333e23383a2996b15643ee4c9f999e292c65a8a3b1022327c0328a37021a00b4013857b0a8634145278c3714a61c5c3444ccf996a28ec1e58cfc993f1a2c67f8a47196a019451b810d146228a40128c9f149601643468a4f03e633a40a983e5199d327e65a8a3b079633dc3458cff148e32d451d8c9f00ca28dc086802d005600a40138cf9149e32bc0f98a530c72196c14486d50eb61c343908a6b076224b267cccf7021a311c67c8a5a99ff340c65a8a3b19fe292c4088065146e043401680270af6150c6828a4f186e294c344870d0e56317c5354d058d321a12681c025145228c465a8cff00b2292c51d83dd00ca28dc086868b0d1a293c3418c7d147e040c335873d02993406121802299fb019451b810d0d3e33f267fc065146e1a7c65a8a3b07ba043467eccf719f2296c67dc55b0d0933e665a8a3b0056009c12f828899ef32d451d880d14c533d608186a3029d32d60328a370d3a32d451f83c3196a333a670c70d18bd32d60868caf14a633845258cb5149e1a3461b4cb580ca28dc1f38cb499e714a43da4ce199c233c651f83c318f933b61ac82b699c3019451b810d00a60f9c34f815101ea054c0f48ced0fd23382676cced0b421d1c3434ced946228a401285570aa60294011823b19bf09ac1594c9f993e337c6754ce78d3a054a66fccdf19ce28fa66fc065146e1a746768cdf021a33cc3428a4b0a8633d452d856119e2292c01287e9100a295c3bc8249183d33d63fc8cf099e7327c1de8065146e0434029815302a203d43428065146e014c64f83bd146228a401285570aa6008c11d83c9148e137c0f382ad04d60292678c02d004e15ea677c897125533b664f83bd00ca28dc08686990d06339c51f81030e92053a673c3c3193d337e64f8ceb19ce293c3468a4b0d16327c1de8065146e043466f4ceb879628ea674c3bd00ca28dc086815302a207cc0818a4707a628fa673c10d0d161a0c64f83bd00ca28dc3a4814f02060f0c51f4ce5912e24a264fcc9f199d338e12a87e699c3206440b8c4a99631bfc29a8670993f32c464f4cb984aa0eca658c0650d3a28da64fccb9193e04346588065146e32d60868103029e19ac39e868299570c0c0404c9f9972043464f8a3b19c2293c6578a531956)) (q (ReplayFast.packedGroup 6 0x2abc56380b50166024c51a8a7300e60f346928ad70f02241c4858dc110aa10a45678e29188a14e455b836301d234a41c78abf043e13ac3d9881507dd38a647f801f0ac2047c3444e25917e2f2a710c80b107e3654049806f0daa349456b8e23159e1dec7128ab71c4223d41ba8379188a05dc6344e218f76025404b8e2111f138961e680b501660d8c0748d37071a2aec2148441157e139c23e84a518ae2b8a711c76510d2348a6e5c8971099211670f8adf1b2a1b54711884515a623fc33f85611a4a2b5c3c08dcb0786311455b4e198a3619726e5cd2515ae1e0447f810d146a29cc4858429188a2adc69b836315760ed45f0847d083e386416c81190045311651a8a731ab223e2422ce23021a387c56f8c45107e365436a8e250cfe38a45718e2d1b96225c4a58bcb08fa0ed41b58845157538b66ca80b701660f2455f89510ebd372e2a187bb012629cc69287c30f922b5c3b1876504aa097c4838acf156621546e58e2b9a3623e26e5c0b5016229cc04b81191c560f9c1f48dca9c570ad41568819049208f42b288f91bb20dfa714c543016a02cc450890b0f9224ac5dc842904be11f42458abb1566386455f8e2787d21382712c7bb1c3e2b7c04a809711e623d4710c8fd1c41388e70f8adf1b2a025404b868311e623d447f88fd15a6388646a8ae3114220fc36a8d25120e242c4958bb915ae2154214847d1576212c36384209c3f1bbc41f4e1d89c2386e23e892a9c33024c5398e17823e346c707c0d3084136965f088f89b3b11f42614c4590163694561483f9b2a02dc059806f00e620fc622870b0ebe37f44a9891115b62b8c55f848b1256025c03988a11b3a2b4c2e38e0b91fe382a704c6650299311637f8c449bff23fc5d94de5845a0e3a6ebc37f11f137162a1867e9b53376c3414d9d912e3672680c26d0fbd31166228acf15be1b546e08ada97d723fc5f54c45907e365405b80b30daa37fc56f875f1c1e20fc6ff806f00e61c2c56f8d95016602d404a8a35012e1b544928da915a6311455b8d29120e242c55f885508522b6c46a88a11a4a24ac56b847d0ef6212c27085c7003e1404282866d0d0204ec0834c458daa36546d48ad31bca2b7c05b80b1146a29cc6eb88f311ea3714483890b10aa10a46228ac30a6a166c33687b70aa603f46804c4595a636546228e090cca040c3db8aaf043e0924559825f1c23012c1444e098cda1eac1d34c4595a628d45398c450f5e1ec4340852f043e09241218ab30046097c08c828900962aba6f2c7e90ff238226ebcda90cfe1a0c6f284ff1bad379653980970aca14d46ebcde50cd936a649280b701661d7c56f88ff0cfe1a0c2a1855b1586375c55b8da90fd220544aa8e111565375e47f867f0ac2375a706c48b1a95375e51a8a731a6e2aec5f08adb130a375a6d4c925016a02c456d89551c1a384455983e31b51384670880b30162379433681550a162abc70ac6931c27012c2bd4e1187ca3794557866d0d26012c285857a988b29cc04b8c4519661eba707cae312a2211455f8c89157538363f4880b1c1331145614dff9bfe2b6a6d2c0b701621fa43f98da50b4137fe41f8d95016e02cc6fe8e09122237fc41f8d9515c6254c55f8cdd012e01cc44d88a115ae2b4c3bd88ff1096171c705c5610cfd382641f8d951c0b02dc059875e988b02dc0588c449bff381441f8d95016e02cc6ff89110ebd381604a80970ef61de44684dff95b6225c41f8acb1b2a02dc05980b10daa37fc56986ff158e18e43af8953157e38142858e091c0e2b0c2ad85a09c13204c5618e078d1a1952702c7af0f6e1fa44098815043e2b0c559868d07ba0d2432a88e71c0715c41464dff907e365405b80b3012a025c3dd88d51bfb25343af4dfb86f223e26f5c7c31bd3150c6bec8fd0cfd20fe565806f00e61b54345874b0d2a1a6c34e8ac70e162b0c31c8dfb159e20fc3a586d50d161a54563869b15861a745578d950c720f346fd8acf1bfa23f44a38de9012a025c56d8dff122e21f456b88d10ef234ac55b86550cae142c28b850d01b638045598d7d00960a3410f87b5074e1f446f586889afb0d241a28abf1aa212943ba8d7c9c031de412488150f6937fe34e8aaf0d2a2b1c6ff8d2b156d37fe48d80950126119c22e84ae9bfb18e404a809711a6235443e877b11fe34ac55b8dfd0a1619526c4c485125520fe5618de91b2a20fc5e5c8fd128520fe55786390daa195c0738ac30caa145c2858d2b156e2b8c41f88f311ea23fc5698d89122e2f2c56d8d9788fa315a6c4c7af1a3f36cc3db4bcb81b62abc05a80b31b120e9c2738bca907f2b8c6ca8a3514e6025c6ff876311ee1de43be877f11e2347c01180d3107e0dac6cb4dff94de02d405980a7146237fc56b8dfd10aa245c56d889b1b06238c495870f03820c4423e809109ce25f455f8a25068e25c40364dff90fa37f648d87b7072e23e26fdc68b1b0937e61b2838c9bef1d9c3cc4df5902a1eba6f9c7c711da0eca4bfc97f012137c63ba88f09bdf22ac4944ded892a24b241fc8f7012a024c03884b5096e115c212891b107e0b726f5c09314e6346a6f4c80b15b5379e47e89469bcb024c539810301fa047a422c845094a2afc49986d515be2b6c6e08acf1a4a34a456b8ab70ef6378e1ba88f89bc3007c0ba8d72908b23f44224ddf90aa377636a89069ba7) (ReplayFast.packedGroup 6 0x3b1e42a886916da115c48d4ec588ae398c48f4ec390ae2da26e6cdcd11c53b06067819902153afe4718ebd8bfe23a275dc2150426107a750c2dd083d3a2617b841e99a722fc4a54c998396108233ec8971295160e2c18b670ab6205c47f867d0ef23a343f187dd163a0954137889706c60f0c49a8e9316de0edc0868c7f0d1124d65478ac7076e0434344893518fe2dba33ec58316ce156c47f867d0d361a1233ec67d158e2a3c2c18b67102e3a4c5b78b6511fe156c5288cd306ae2dac7448ea116da3a7c44b889b1931334e2ad881711fe138c2748cd308a2114c0e2811f003a1a6c128867f055e1c7c13780a48cfb2a3c2c18b670ab6205c47f8ac70cfa0d5c5b58ebb0d121c3449a8b6f18fe360c44b8c9998ee2da249ac93519313aee33e84d906ae160c5b388ff102e156c547810d1d122bbc1e68e0f023e072c21088f706c21f8c75cc255076d3a265478ac70d3e014c08d85a1014a184433f467d96ca160c5b388ff0ab619f44a98e8916d53ade44b8c7e9d132db4434869b12121a1c214874909c119f65638a8f0b062d9c6698e890cfa2daa744c4571d1119f65478b6d10d219f2744cc0f09c1334e47f88170ab61a7c02982b50b4209bc342867f02361844052467d981e3a14270458384f62b145278a8d158e294433e8cd30f1a20647468b1d06c60f0c2c18e9316de3aa427184e506720d645b588a111c6239c42a86231d122bbc7538eb592362db2753c3c311423ac41b1892b093a126c7534eb184ca1dc43e24e8990321a7c02981ed1d12168a754cac714a210a422b845508a60e2c5b68081043e14cc4848bdb90aa1ee22c1c5671d620ce45b5858316de228447188e70bb21ece5b78ac5151a24a449582850c56070424d8bc28b072dac26f835710322a3c5638a5111fa253c7548b6d10aa21645b4877b193224d45ed86890d06075c0b785530b06008c11e87b2993323f464c4eb192a22dac4a98b6f11422b1c5288b6d0d3624a43868eb10852115426d84531216020436a8eb38c6a1d62758c4e103d639f65288a8f0d3639f4563841f0d02150c2ab87c3014a1db416b8b6893a7228c452809113a6127a669cb6519a63a4c5b78b6b1d5f228474f8b6d08ae138c19c8dbb11c53a4e47e8e9299a719f46694bc397860242756cb650eca228473882551d5e0ce475688e29d5f2d94157821f0f323ab64348eab92a62db2754c8fd06720d5c471889719332fe464c894a99a72d945b5895116de228466585430d36334a74ec2d9083d334e6698b6e9cfb23d473e4cd399a624a273ecbe10aa61a125fbc5ed0b3519f613d8a8f158a293c5468ac714a2043433e878d10323a3458e83631d2a2dbc5fb83c3076a0edc24e849b04aa099473e8aef1d422db474e833916d63a9e45088e311ce21c4142809112fa2894752c9711346309411980e5071d3a7627182af17ff10a45ff4e7d9032046c34f805302320ad41598357047a029401185571cf92fde40c8e9516de3a3458e8363021a2fdc57783c1076e095474e8b6b151e29444508c0f1c1e138408f83390396238c210885511ee3a8a5fbce8d163a206434f805307860d8c1db8255056a0acc26f821f17ee0552751cbe10a521eba74ec42909b23a72746c24918a919f65478b651d2a2dbc33e8e8d1d422db45b588a11d3d3a8622b84e51c1e071408f4e9f90d2238c48483390852138a33ecb651d2a19f45b54e9d8716087c1574c0f838a136c70b467d96de1d945478ac714a222847388ccb12560eb42a1895316da21a46e089091d2e23c449486d50d5610a447a867d16c6107c2108c0f0d95383e1be8e0e9d2f24a434d8e8f8e1a19fa746cb6b0232014c08d8b651d2a2dbc5638a511d1a23d474b8b6d08ae107c2108e8f10aa215c4908b69033a0b445f281789d1f22847474e9796de228474b4e8d9d2a3a345b74e9b8aa619fa746cb650d3e3a3274cc8a118fd3a5e4348e8e9d2b23f44a88e938e42251a747c7650f32238c3e2821f1d1d3a46395894a9d1f0ce412a82ac9d1b2284745c9290e1a19fc2a18cca9d1314cc0404e878daa3492742c42912113a0e43489089d031a6c2cc4e7f8b82142273ec5290b3d39ee0b484209cf314cc3d74e77884e107c0cd8bde9ceb0ef41e18b1d08a21382446c85511d1222e445807f1119278651189e09ce71e643ce87690a3d39c63b288a10f8939be4018d869cdb0dac24a84029cd701f403d888e9cd31b3436583070336303404044b38ef215643f144b18966027c2584e67865e0b72732c7090e0e0202731c7030e0a0202730c07d00fe11c272fc7ed0f8d39761d283a1034a042272dcb3908622d2a60fcc1f1cb300d43da4e5786d6395623f83b29ca70d8447c4e51847a1ec265dc0451975393e01880350cd939360e886889baf007c0108dd69c971d943b38b869c93288c4bd4e478a021722722c031006a19ba721c3c9076928565118a149c830d941c54e3f869223a271ec7eb0f2d356651a8a731ab136ae3b287f11b5537fe34b8dfe9c771db44558d9e9c7303f41d14e3786c60f0c1da4d73821a1a2241fc83f15b5211600f80d31ae520fe41f86eb107e1bbc4224e359142226c569878115ad38ce12482ac9c63024c0378e2f81ae05da6ecc87d1bb138b6074865c9c43146c2ba4845958e21146ca86d515be1d2c34d869d15862abc7108ad311fe))) (q (q (ReplayFast.packedGroup 6 0xd8c47188e11d9e189c048897b144626f41a582eb05d20e2a4becbc1123525de168841e8f670d8c3d9429b9d4e0a6c4b8cb6b1d4e0aac1d88b53158a293c5468ac714a23abc58e8c0f12ee0ce41ac88e711c6189c42a8ea307860d8c495849b093a02444be8a2512e22f546124bff8322242a4bbcc0f1d5e2c741e1836305560ec413d8a8f158a293c5638a5109c613a4214845703e62db402b8e9f17fe24245b28977102a3ac45b34c0f9d4e0aac5638a5111362da473e8359181e2db422b8e6309ca247c0f88bc0981f39f41ac83571d4e22845b382ab1d5a21a45b28815181d3ab64508a8f158e2944484842909ca07c40f580811d5a029273ecea711422d9c44d8b690f02225c15584e311fe39f2757cea705562a3c5638a5108a23a3427184e516ca0ce41ab835903e207ac05280811d5e3ab44718e9f10aa3ad2756cb670c62225c44d8b690b6e1c7c2b186209c9339240484eab85f60b72753cb6f05563a4a751cec516d90aae1558b6a9d2f0bc41c54d1d8892242a4b7c31f063a0eca155cd1d07622d4c15583e915de0f8c58e8363077a12e413d8ac5149e2a344a98b6d05361ece495849b093a1ecc4388e0f184a25bc4b88a23144a25ec4df80910696189c4734e0f81ca11241c6429b951e294444b88a11136303c5b38b69053623fc3c087e70ac2369268ec95116dd301e1b183c317ab112448586ab83220e32155c2ab1d55137e0528be117a90aae4a88b6f055609ec5628a4f151a29446078c0711e623d447f8b670d560ce426f84d90842238c42a886916ca3a343d88b1d1d820a847538aef18c71a740aa46ab855625445b78c0f04f6318c214845109b62c7473a836312121aac4944c63980e23fc5b388f512a22dbc15583b1151e2b1c52884e1083e07cc02b82b7056a3ab411e8c62980f0aac4a88b6f181e0ec45a9827b151e2b145278a8d180e21a44388b651d1a2c741b183c3125624a424d849d0d56385c19c88e70c4e02444be8981144a286c4b88a09184a1c4c2248d1d12151aae386886916ca21545628a4f158e2944214845508a6242c4bb838b01021b540ff821f11e21ee435585e30d962d8a603c2ab12a22dbc6078c07151e3a1470b4c0f951e2b1c52888971142226c5b38b6911fe1e043ee87df0ac61584137826d014a008c39181eb02de04740eb42ab85563aaa5eace9708410aae75188f511e625445b783b116a612e413d8a8f158a293c56388ff16ce206c450878d1d1a2c741b183c31d6224ac494849b0e1a1ecc42a885916d225dc2148bd50672137c1558e0e92ef21c4485838b071a08cc0c889a712ee30925eac4e1083e1d540f981eb05ae303c05286810c3a185442547b3921223843d98449088e18a45ea4ec780da25de50589769d4725445b78ea31d8e0ce426f84d90556383c40a8b6510d2238a707c3b104f62b145278a8d14a22d9c40d878d1d1a2c747538aef0d3a33a40aa8e0f11ce24a408586230e1a3b2e0d387589d8f25445b78ea304f62a3c5628a4f1c2e10a422884db163a39d41b1890912160e2c1c6886910e206445b28c25102a25cc5b38a211d6226941194ea3951e2b1c52888971142226c5b38b690f0239f470b8357052e1f9c2b18561014a2f8473b842105b23a5e0b780229cfb2b1c528845517be104447c4e1789c21d243aa81f3181e1a0a6e6c8550f6d31de5b489dd90b224223d9c8e31212111c1a543b18f663a4c5b783b116ce156c47f8c771d2d160e6b983b687630ec45b58c7704f6159c2c183bd07d20f8c58e87b31d262dbc1b18ed513ba2d9440c8dcd1c2e139a6e6c8f306720a7c6e64e17951e07ac494870d1c2e39f24eec765199639c476382670f2e13bc4ee43b187622daa747c1f109cd3a2e4848b6c99331d945b243b198ee09ec2b38583077a0fa457783e3163a1ecc7498b6f06c62a3c5628a4f151a29447588c991daa1a6c7688e8f1d161f0c5b2876f0eda20644958b6907623a8c7658b6d03b23a9c19c84e69dab10a422b8b6d121221a45b288191d5132662c183bd07c62c741b183e90f663a4c5b78c770d162a3c5288e8b16ca206475489290e1a1a0c33f8e0f0aa6047c5f08c989d1f150c74789289da331fc76c4c778f663a4c5b78ed516ce205c47f8c769d9704cc097805101ba25ac4adc95b001d277625c8ac5149e3b1c6138797045e238c470834b0baa271428f8a0b13b93a9647e8944926b037406547b39d962d9440c8583077a0f8c58e83e915de159c25c827b1da224d447f88fd16ce254c3d98b6a926b160c1f48aef07c62c741de8ecb16ca2064768836304f624d45b3895116d6159c25c89530f653a8e3bd887d1d4626123d9cb6f1d620d8c5628a4f151a2db4753892b06221ecc4388ea5069628944df47b396da23843d989069db30edc3e4810d0a861a1a49ac8190ab61de43f1825504de24d2752c8711d493b4676c895116de31de63b8b6a9d973b2c2b388fd1db63b445b54edb9d963b6647e8b6f11fe3b5e5b38ed591422daa769c34b17ab01b45ea89be9d973b2c5b54cd999b2107a4edca2113b53b2e765856712a22dbc63b8ed192a62db443488e11b821ece2eb87b298ef225c450889b16ce2da42ad8c769d9f0c4418783b29d97205c7658b669d9b0b5c20f4ecb96d625445b78ccb1142150c74b4bff89c62ffc15b4ec99cc624724ecca2513b1) (ReplayFast.packedGroup 6 0x19a2740c07d02ed366601980310751345602380450fcd332e4258a9711292a4e1068a92955708b46154aa7874a0e8c181824e954734ec0d88e48953f0d941e78d98953711fc1e284be952f212c17d885295270bdc1264a8f86d62a2e23f83c517e12a1e1158c2695070d8c7514a7f92a6345253dc7eb1995008e532802294ef294453d4a73949229da534ca6914e529c65368a70945329845144a25949a2892511ca411445288651c8a209437297450d4a0f94b2283a505ca3d141527fe52289fe93f729544fd40a5946a02924f7ca3513dd27b651989ec808300bc0204037945600da4eac02513a928b61918e8080b300bc02c4055805e015202bc02f00ad013e054804e809b02a4026405181520142027c039009d013601c804c80a300e402840a5945a029200dc01b0149006600c80a4802f005c05240239546008a53dca8f004529de543802294e72a9c0114a719556008a514ca9f004528965458022944729fc0114a2194ee008a50dca9b0045283e54b8022941729ec01149ff9506008a4fdca93004527be539802293db29c4011409b8136008a04cc0990045011e0238022808b011401140418082008a01bc037004527565148022813b027401140438086008a036c9d500d9003e4ea800e936327544d84091941602424b1ca0b12c5279e50589ee939f282c4f34975943625d24b2ca1b12c9258650d89609387286c4e1495f9442257a4d2ca211349263e510898e930f28844c3496d944225b24daca2513fd26ce51289ec935328944da49a3944a268a4c5ca23139d260e51189b29303288c4d449799446262a3bbca0f0eed190e4fd86428123260c048497593020242036c97900d925ce4b9806c92cb25d4036400f92ca003a4b1c963001d25864b0800e92bf257c0074ea78ece308a4e9c8a113a52ec601e8bb09c471fd47114e29803638a2686c0471a19255e01589569cbf1d9472f43b18ef60ec2738c7eb1ce132461ba8c909b5f1fc46d74d1392a6344a60ec0471839045601d8114869f02b41a7434d815a0d321a8c0ad06a1078605581e083bf02ac0ef40ef805203ba078c02901e10d2e056834a846b00ac11a4231805608c211bc02b046d08ce015823284d300f41344549807e15222a7c03f0a9d153601f854c8a9700fc2a54521805a148228fc02d0a3d148e01685228c5702bc315404f804e013a026c027009918b6057862c80a3009c02840ed805203b2740c0b51d013a361f18e8c9967011c6594d09806a3422683c0351a0d346e0218d1a988f23fc6234565808e159229ec0350a79016602080588c6f02dc31b41078062041a084c0310211042e018810a86b702d41ad435f816a0d7a0fac0b303e90156020805480af010402b4c2185c23082609c0471825047e021811e84ef011413b4273808a09ca29cc0350a710d7605a835c84a700cc1294275808a09d213cc04504f114fe01a853e8a7700d429d4541806a1502128c03304a1093e019824e849b00cc1264e478bc6391a23ac03508e9255e3b2876f0ee2003c119895714462682751c8ed06da08c43cc4e8185ea0d7273ec77b10fe1ec273ac07f08f538ae02981528537226c4954291852223fc14d4da58b861b2a6cbc5c310a131de317859a984b1ca43654be18ac61f9a4bdc1ed09d50a465b58291094a2dbc23e892b052212945b7889b16d20a6c14884a516de2a3c56384a10946029423e892d0ac61c343c08a8f0cfe1a2434e8e2a92e3170c3c088c110950a6e5b38291094a2dbc6cb8b6a85230a445a9897b05350a4614d829109bf2f845b242918522114c5638a5108aa0204299829108a62b1c5288455010239f414d87e90c6a12ce2ad8e80853f31dc5b5429189be39f44b8829b0fd22a3c5638a511b4a0a441ab8359053e2dac3ff8b651d9212ca148cac7151e25c473e84df09ce30941488da4984b232c6124e1791fe156c3444da5958e0a6c3f48e7d09be2a3c52884e309ca0d5c1ac8b6b0ffe2d940f881eb0102029429986350ab23a02612c8c911f602940e4894689bf137c14d84d909b639d45f08b6508a22c741b187e91d512f863ff8b6a907b1a6c33f44df9cfa0a6c5b587ff16ca1de44b887e9151e2b1c528895112a60a4470b835706b2137c47a8c250966107c41e823d1d55137e26f84b38ef2309441e8ea2852339f447f829b16d61ffc5b28e7d12e21fa45478ac714a21de45f08c25107a234c25982911b4a14a4681483d910220f443f88c11d4e108a5f0c333065e1f8c20f855517c1385e73e8a8f11fe385a757c49b12553a8e3bc8c251d46340a26fc779047a0a3c26f87e29d5b014c0aa4c258f5e1ec46128533048e020265fc8ff197d3a9e052816501013a8e29988909cf721043684c258f5e1ec4294823d17c239ec01149718536309414d8ac714a225c422b845508a602045d18b6d08521fa45b587ff16ca31dc3bc83b092e339f414d8b6b0ffe2d943bc8a51151e1fa456388ff0fbe09bc4b84e9f91fe23e273ecba3053536ee47d8944984b2d4c4bdc80b16d525c63ef87dd1d76137e2ac855509bd1ece29987b8876321fc42585e30f5d0aae0e7842085372dac1d88b5312e20fa457783e3163a0ef475382ab097209ec5628a4f151a2b1c528829b0f662db422b897b16d225f40f8870509ce247c19c8c0f90aa238a4bdcac5151a360c49581c11b76)) (q (ReplayFast.packedGroup 6 0x41b621c906b90e22422834c9a31022012c784810f0af608d4287895aa0cf0c4c18e828aa0cb0a2c14482e9069d418e3c08cbea0c3158c344505f8ee209643e250258f0221f4409902510994176333905b8a0241662f1853aa0af3db4591505593b22f5c1158e72999b204c666505392da25ca828c8ff0d3e2eca7d2c21f1f493e9e7d388f0a09f18e432a504d8ee6257a825c38d2093036c33750478d2e199a822c0bb0229410e3bc881ea0833f5c5d6503f8eca2e3281ec6990cd540ee188828aa0731bd433550378d2e3f8280cd01903bd3f9e1038fe69fb33b1c4dd843706ca3f62817c3d51a4d3f666158fd9205d40d629a866ca0670d1443888e2a06300a401583909f430ae444b88a9058626ec7638ad51f422b42817c40704420b0a816cfbd11e13f5e1ea8d471fad3cfe2158f3ea057150c2844ef59dea1b42814c6150b91406e80d86caa04f0be4426502595261ec2811c98305854086314885b11c1407e15c8400a03b1aec2e886c0a037073c368501992ea267a80bc199019e041a7afc57d1ebe15fa80ac25f1949404e37a8e450cce19ac36686cb01b6066406781770a02178c1c680a1012610a42e48bc112411aae1b286aaa02323fc341500f902632fa64bc365071a100c20080e30376325a806c97514121c4a805c87d12411aae21a86aaa013177c5eb5007975a26a4161500585861022801c221071d400643e87b69a8f0d9421a8d469fff0ae44264ffd887224241738400867f22a419f4ffb90ea2a1a79dc36b1e753fe655b8017003600645114ff788061abc4964ccd8ef233327fac1b7018605827f9c7650fe21e6a7ecc1b91fb13fc6372896514013fbe2ef86e5140610cc0364fed8032282a7f5c21d013e09da7f4c2ff02fe11e27f3c82b05853f96014802700ca04c27f1c5350f713f8629a86669fbf39042198fdd84422f227edc52f0ccd3f661b28433071a259405e899902c13f5e2198bd68c87002400686429fab264c69d4fd3905e0b0a7e8c3d706ca10dc69b89091ee239047c9838d0bbe0884071864d1a7625cc4af88f11326260c3b981611f9f0b0c2034fc19c923f045d64fcd8ece2c927e5cb2711422c8a7e4cb2511362c9a7e3c0e702693f1648e891b11122f927e1c51b0af53f0669d851112b525767df88f10f360dc44ae4fbf8ed61da44ad4fbd8c7618f44ad4fbb8ef61ec27dcc21305b531d60868c749f6f11fc5a84cfb8d3e33ea7dac51b0cb13ece05480ad05193ec60ab86cc9013146c404865511d630a27d7c313063a0a1a7d6c4f511e13eae48f86cd08523ea25f3c63d17cd144631d85110ca93ea60ab84029e530ed44b78f2902293e9e32a87631f4b142c3db4fa3885224727d0c78110993e7e28d879c9f3b22845a44c2d82c230b41614f9b94b221f4530889b14c93e665c0889b16fd3e5e5a5889b16993e563c482cf10993e4e1b284351f2303ac1c64f8f8036005c0224f8d80960a2a7c5c77b11021eda7c4c04b0afd3e1e2b087e69f0b21f456b8d8315b53e0e1168e409f0308b43ce4f7f972a22845c54c978632325a734c91d1cd224627bec6171c8d3dee3b78771175d3de624b8f77916624aa7bac89b17713dce19c88e69ee30f5c219c36508653dbe1c7864f91d6193c3cd4f6d91422ee27b5c63b0c7a25627b4cf5911e23d9e320895e9ecb18145ec4f6394922afc5a5891b123a1c245e04f6190f201b45094f5f89de153a7aecad115322f627adc81116ad3d663b98f578c7e23c27aac3650eda23c4320863f1eaa1f14457897f12be0afc11082089eab097412c8bae9ea710ac1c64f518d32199a7a7c7b50f5e0c141264f4d869212fa491c667124614dc630443388663d2e114838a9e8f21f47a38e6512313d26320863f02b62eba7a3c8890ef6246c18182f90f6e2134428852f0c32343a7a2c38d1e8710a44914f41892a2fc279fc349079e12fa79ec987132d3cee24a83b49e7314bc284433f867e239a79bc499092e2f6279ac76711e13cce0ae8bc89e63030c3604d1193ae1c243838bc11a213cbe565801b002e00644fd454b89f617ec32b865501c615a42ea854a9e5b1d943b38b73117e2dd2795c36511e1275e48c891d08d62f022a5c52113ae27844ac87710a953ca64c7897e9e4f303428485f10bde2462792c51d0ca93c8e3b288f09e3f3c7c790c3dd07a62bfa78fcb0307ae2c6278ec3cb07862bfa54fc42b153d3c6e165884e9e331ccc39a801a9e2f184430d85a09e2b3bec28386849e270b6473b4f1196722d2c23f84029e1f041423283a29e1b0f341e58ae49e17073c0bc4f0987c2012c1464f07970a201c58a4f05865e0ccc10e4f0384e21f9a780c0a30c2e3bfe4298a9705b53bf630d86170a113bee02380430d0935b63b68d6c9ddf37b47774ef39de62e4c42f8b849df32e4c5cb8b8d1def22644184ef5839e05da779cb931dd62e12778ce4b10be1e5a777cc5f16593bb65148a0f1dd71d9c3cb4ed99db22e3c42f8b809cb300cc72c4ee9970a2c545c687651abd3b9e3c48ee586ee23e2771c78711f13b86298859a9dbf1e0c3ee4edd86ee23e410883a09db70e8c1d48377049d016605880589db321644348b7e9dab05dc3684ed1804208642e388529d931e1c3c480229d8b19b40d386669d8314042958cca9d6b34dc483886916413aa63ef87e70b1a2082751c031006a) (ReplayFast.packedGroup 6 0x12fa83bc1f30eb540961e88d26a03f183431b5007860e11c27d5c58509fe14ea6d4c6eb0cd53146382891c95971d6c3b086110c6d248e1168d808c9f24a46c188a1170d10ce1b2843316262ac453c8b110c9e2c0c242842b125a421c4958c9b112e226c4508b0f161a1e044918b0b10fa407c426492388560d946a084010806089c11781bb200d193e2198b1114f228f451d8ab315622c4c1b2895315962c146f6870d0c9e2c1c346908718a22c2c28d8be9161e248c584870f0e2218e45d688f10cb2038c7df4c5192a628f4559908d18a12b2e2198b1312a62c4451e8ab306ca37b4386869b1a2642245848acb161636a45838639212a3cd45874e0593e618aa6d4c953147a2acc6888c519eea2c3a565c69b1a2628f45598a7e93af275c382909494ab1c8c38f8f8e92bb360c587443392ba31444ae8da906ca12e4565843316be37b41eb870d21062bec0f9869d0eb61d7c2f58495076a329431b810d04be183c5c588ff0d0d10ce2198dec92471bbc4eb464f8dfe1a544918d130eb61d5c658866703e6041c2f4801f0a7510ce7ba83d7101a409483c8e0508662ee41eb8e05101a427483c90871ee20d9462e89270c16193c388909920ed193e702870d06ca193c52c8a5114aa146c3778fab10aa3e0284ec039007a2a541168288a0ef0f5c40690791ee20d9462e8b65151a3e0c5d6843517ae21ac28c8f808c9f38141eb870d0c9e1a3484e907716e1427638690972111193e84b908916c510ce1b28c5d15122d5c5a9822d211e0e3c327843311e138161eb8e04a04b1c3484b83d7210e3dc47ba9024a13702bc05688e6a12f02cc05b883f0eb94096386909706ca31747b1902516b62a7456a8b690e1e1c4484cc68d1f26422a84bc6ff212e02cc05b875ca12f3d8c5308922a10f125c842c8a91255248e34a89231a26320e4438c82a0f33ecc1168acca0ef08b47c1851b101210a47c086d510aa247a812cf6316ea298467f5013836207827bcc19f0ec1248e37f89229ec742343bd887d006600d43db4e058dfe41da6cacd951c0919c6018803514a21bfc3384d95816602dc6ca876095970d945ca8b5d07ae37b43868acb170208b41c78f630d3a1a5457c80e916d53d8e1eb8365045a0e3c06d881114ca2b6c56c8a63154242245bb8cb116d61a344048c290dae10ce3b4876b086532c637f866a95970f5c5ae8f7114ca2b6c56c8a631542423467f8b8f16ee1c3c3888acb0d161a7434a8af916d6351c7bc908a95972b6c532870d202525766d4895d07ae2b2c5ca9087169d2b2e1eb8cb107ae4214843880d148e2af45428f71125a24a46c188971142229c5a58b49204a2d1c7c18429086a3d8c79b908f168525766d48ded159625726b8c76d1ae12b2e5659078a01f23fc33f4acb87ae3dc41b28c5d101a159c5658f93201e425c116908f1f660e3c5eb80e90c9e25ac478804f0ed21dac144803d0865425e3868a59159e1a6c68990951eea2dfa84ac9d712fa11a473150898dde39a2807cacb06ca1c341f9900f0c7223c43b1869b1c0a422401980351cb21edc409887d14ba1db453050898e1a4222807c69b201e3814809500f9a26004452a86ef21261b340f5817695970f5c406870d159608b47c184291eaa2b1c528869b1a2625f46c08b689eab1bfc48e4acba12a0d9462e870d07e62d9454a8acd1bfe2b2c8078b7d0e1e1c447aa50958e1a41f45638a5121131a6c809cd1314fd2b2e35086ff20261d5c52a8acb0c6a42224aec70d172a0f5c5318aa10972159c1b28f71212a2dac84b8b81045a201c1c780e90c9e038c4ae896b137e013c1468289061e0d3a84bc69b1a26299456d8a7ea12b1bfc83e90471bfe2e042858dab1711424e37787170eb54246315806d13f12f4636086b902ba056436b8bc888670d942198f93071e2f4469d508f8a3a21ac7c0508d988611ac53f508998c2247283bd00f1f463e0a807cb7f14b22b3c68850058ef2403a6d4d077200a31461eb8ded211231443868365092a41fc4958aeb11422d2434e88ff1b51422e4ba8bad14121c4c31c8bd720f7145c820c6d70ca9314684483d706ca20342198c5d1a8e41ec64d892b20fe22844548abd150a2d045a4869311fe41046288b42a0f720342428abd150a2d040258693210241ea844c3d706ca2a845318ad9169a121421584331a820e342018401193624ac11081bb017a060c18c809112ea2eb44ad89bb13320b0c7ac8160a10f121483f5085940a2d32802c3650972254c5528add172a2d7c1eb84331bda420c24a83b5194a2ee412b8c9b037e0c7444d80911e5226ec0619004a1070f5c219880d14ce2b74552804b0d26351c840907b1256315c4548b8b11fe41045b68c5181d233e40da8c50a083012c38686950cfe1a0c2a1810d0afa04cc31481b52081420614286070af941ee4938f370c5223842ee8f88a0ef37b483d895507ae32c665884951256225c44d88a120fe2d2c83b8b48a0ff10ac7a6507d8d361bfc7f050138d42404a658c36515422b645a683d7090a10ac658838d0806100464d892b098206240dd8319203132c61eb8b4d08563e0c5c08365071a40bc06d8b6b0d4232c283dc953172a41e61eb84951256225c44d88a117222e2c83bc78111fe156c3f38255194941d60748658a0e71a843758fe097671a6c5d950718876242a837c34511d1)))) (q (q (q (ReplayFast.packedGroup 6 0x1b644fd86d50d9a05cc20e84190d9628cc4848447004a064c3708bd7133a2ed453988f500f22884866915701d21a2430a85c9014a45d40989013026945b600880150026458c4ff837514460f0c88e8a5122ca008c48386d913f61b543668173083a1064365890908522ed45398bef11ea01e48b6916f14424334074917103b204d434486150b9202948bad1750d361a0a8bac015149a15940258a3d118609bc8b9c357066d45c6273875d0672188c474516f83e61d6c3ae86a7203d45b634591570eb607cc51c516791ea12944a8871b128d458e8b183f322ca0054009801111ea01d448389090daa10c47228a7314a21b644fd916714da254438d89470d9a12a40bb5163a2ca0ef44848429086e458a8b0c9531239456e21b8908a2af00540098011006a00c4345869122ad444634e8a388e9344443664163802a004c0088163077a0f241e18a7314823664214910b14d24594484416382c6043c51c810d11ea00c4017869d029a1a0c0f9870d0e42456c524416386c2447452881630e920ed20b1c0150026004488e8a5106c223dc01a8031005e00cc1da83b708fa058c34586910d1a28e45128e9314da122c24a8a7313fe07cc1ba815514460fa40718a0b071e08b412f8a5914ba204c3da416386c200540098011076a11f488e8a510c7a3a4c5368495093a27fc1ba8a2301c6032c32c838f071a0614177842917ce28cc00a8013004a004436a85db1a7624744c98a690db2058a88ec0150026004401a80310cde1b5437f916114d1396600a80130022204c40c911d14352fbe00a80130022008c47b87e90ffe39623a4c015002600443a48a6d06c225444a68a4914d211fc4ff8375144611045f75161a2ca241a3a4c36122c229241e4848b076a23d4018802f021a043c51c869d0d061d240a65161802a004c008895314d2459448389090daa10a47228a5122c21b644fd87171c8a294431e88f506c21b340ab80cb021a043c8b5ca3922d31a743415167802a004c0089165120e1b547228a510dc224240c9802306c228cc5158025092a3ff46f6908719360ed45eb81bf1759459600a80130022008c47b9117806a00cc88b51639b3229028b0c0e301be290451c83e51b31457e4b78baca2bb08bc21e838aa2b7317c5365159893625bc49551578cda29da8aac2d71099454e7228a76a2a31c34777412983b20434018802f0d1604a40a68a38a29f122c1d9514d912e33728a5cf690b5d1e3e3c78906a293296400a80130022298442f8767120e3bb48a3c64b11e1451647891438f2619628a0cf81045a44fe329838e8f1f23c43c786549cb3396452c513d9b9624aa897d12f14ed44ee694912f14d144e60f984eaa26f201c1168798a26b07540e78422a26707440a5513183b21302897c03500621bfc337512d8e1a37b2895cf6b2253268411851278ed21dac4ac512591ea1c8486a51238e6a1ccc25380a4a2431da43b58bc895370d2454d511f94b2435c50d511d84be282a88dc31f17b1446628e85151791445e42a8869222b1edc52c511391823bfa888c6170da1443e0e684aea21b29041ba89fea217004c008910988ce115c1bf51078d2a19aa882c22f1bed440e440887f0101224e03e807b11251ff63fe87c6a20311b423780809957246c48c87b1035232aa87fc45f08c2399404085f1123143f617d8424a1f7108417c8426a1f3070c3ac50f7862a080416050f5994210941968eaaa1e709243d850f18692203447350ef8ec642ce8598796a0ab18ac82a89f4a1db11140ee84c4a1d70ed486284891c9143a64848907088a110c2eb9090a1cf1e64872c8ed071507260e481f4a1c70924440887f07420e940d28080978f089c5e350e1888e437e43a8908a1b71dac1b388f0a1af1d943f588a121ae1f0a86cc03f21b5435e45089290c0e436401f892b21ae07043f5876510d2426c4b389e90f2e181c86ec4ef0a91436e5eb90c8a1b322843f5876510d223842b48796a1af0c6c73850d59a1a19fa869c8f1076a0ecc3b7810f02222ec2868c4370719433e1f28c54a19b072c08f50cb8f061e1451450c98c0e431e0e08baca18b0ed418d83b6a18703741b4838c991719ac33681a91915430640c80530b3d42fe5c98b8d17a71db45e950bd8f521eac2fa4eff91ee3bfa85dc531208d42e600c801b008542de0f98154a16b1c3c6684f8387ae3e0a859c50b0ccd42c605780a90afe2b02857c70f125142b611688071bed42ae31c86baa15303340834f898d263e22853c1f309c9422638b9088a14b1bfc3758b789f9f10cc7b88b11092a3f3a851d0a108013f3e7e7892d14f228ec558843706ca34dc83686e10dc62f5c2019087193606ec5d650a183f60b8c1614fcf94762ac47e7892ca13f1ffc585509981d204ba818c1ff04653f3e21b83651a6e24248368fcf080621bc0c38ff09fdf03a40984fd990d223a27b8c4331e6f37b47b88f369f9f10dc1b28d370d5e100a7d0c86911c13dc621b836507ae203469b890920da40c41c590870d562154437885904423dc4200892b11423e827b8c6ab06ca10dc8188927213634ec7ec89830d5e3f3a79bc43706ca2a845318ad907ae3e0c7b88d3712121aac2ef8ec7142221dc79b8fd18802209c4954f379a6e10dc48485df07ae1aac24c84971e6e1c3c7e88feea12b1b7436f8f36a11b1aac69b50838682) (ReplayFast.packedGroup 6 0x3fc2722c031005e42da03cce45224601e286ac3a5098e0e9a7a1c4f10b5d01e64a880789d4b0b5c052407980f23a92722c07912a22f2a6f3c9651396112a6ccc6890d2e1592682c7e9006a00cc3ff87f31a0933966818a5c97371b2c4fd493b90aa3d0a491c803124501e603c88fd126f1cd42548951128d01e644b893701460cbc46388cb1276339400a80110026286c0118a610eda1fcc03c85c91b3232dc5cd4d99806a00c400a80130022366453b8e4f0e6e19ba49dc937094e232c00a88c700261e2c092893b11f1366600a8013002218e48b1493b926224ec6f34ce5802a004c0088a1b14c2339461d4d57824a00c40198467074d339600a801300220dac6ab84a513fd2e6e4a8812500ee01d401a8079002200cc5cd8177094a251c20f88f308ae22443db4b9b91fa339249bc0a50c3e24dc5cd4d57824a0054009801106d60d8c4ff8a411a1b114420f4b9b92a2379a49bc0a5118a01e403b88c9002a004c53080111436186430e861f146a01d42528937127a29145cd836b1876339651a80150026004436989fb0c7229dc86a86890d32047a62dc32906b5137640b8a2482c70f64693412589ba0054009801111ea0d8451a8d9919ca39141da810d02c629cc344840b024a29b25f7c0150026004436a86ef1aea27ea205c94f1a19049667283611b3239141da810d18b633941b08015002600446cc8e45076a043447a86830d161a242a184dd02c629cc8858bef024244744a9869b14a2246c48e8a4d0daa102c092857b1256146c7cd440b802a004c0088a5109ba442c51091570cae18e44fd837f92a635da0b1c3611b3239141da810d19ca058c1bf840b0982077462dd1691471102e00a8013002244321cac4c3031612fa0b1c361002a004c008802317de36648b6917b19ca39141da916b223a29441d9825509ba23dc5198a2b006a00bc019839511c223a48bf833906922eb451e82b102c629643db881510fa286c44c8a6082c70e540b18bef145600947df8d56872b00540098011004623dc01a803310aa21ac88a437f86c20054009801100462fbc6cc916d22f6339472283b522d645941d9825509ba23d45198a2b005e00940198d3b1c92316c19c8349147a0ab48bf88e110aa4604536894d128e246c205839506fd4606672917f1c8a24aa8bfc4dd002a004c008802311ea225c4538a6d22fb25344a14c5ba2da391400a80130022366426e8bef0046239c47484bf114e21542148c5b14d945ee1a0896f11cd45b600a80130022366488e8a5122ca12e41b08e4507660ed426e8bef004623dc5198a2b006a0094019917b06824524130916d098612fc42a85d9149a04a4214818b0f6e248469d8a590daa3dac6c2517b99ca0d8400a80130022366472283b522d644745289165021a008c47a8a331456009434191690d161a6c5108a4d0c52189c5d68bd703ba039c2608135032615c432e516991ea45a28b5c10d11ea04448b551798d3e1a0a886c42f087e44328b6c25500ee00bc019830b04b6099c1ae8a3d14ba205c15851659c8a005400980111b32008c1a39165097d459e07586569c8b391453684dd19ca23d423e894d128d391623e80150026004424d848b092a127453989ff06ea288c722911d14ed391600a80130022366426e802311ee28cc51580350066459c4538bad1c92391452c8f9b0f6d391600a80130022058c0118361146628ac0128e451f7e21b443588f11a763ef40758227071d459e26e910b22ce254c48d5167802a004c008916d0daa13745f7802310aa2444471833922ce1bbc0f989fb144245c631c8d2a9cb3005400980111cb145b626e910b22c1396672c88131ada286a722c16317de0d84515802522f9339600a80130022137401188f70e1a1c845368d83145245c4722891122da3392722c4dd00260054008917914e6442c38680230e4229b46c18a2902c62fbc1b08a33145600947228a511242402c42a8a5922f6126c24a849d13fe0dd45118929114e2eb48becfbf11e21e641138fbca2f71c34390892d14d945e63908ce114d945de62f8a48a2e31c343908a6d125a0054009801109ba1c34011872114da360c514917110fa296442a816317de0d845198a2b004a126c24a849d13fe0dd45119177114e2eb44bf8fbf11e21e643cb84f3044e257a8bbc72118fe29b28b8c0150026004438680230e4229b46c18a2909ba23dc48d8919221645b4524884b0916225c497516d802a01e430b86c30b8d366626e8015002600441de83c9078629cc520910b1b31459e26e910b09cd459600a8013002210b421e910ca2c71cac4fd5149868225bc47144dd802200540098a6922c627fc1ba8a23223a29440119165146628ac0128bb5120e242453981930dc21b642238bd713f6459c536914909ba1c34494892d1152229c24e8bac89bb004400a801322c627fc8b2837514462ed4539911d14a2241c36c89fb0daa1b34365817322e207cc2e180a509ba1a9c8bb44dd80260054008802322ca458c4ff837514460f0c5da8a7322e207cc8b689070daa447452886d913f61b3420e841917de0d84018802f02aa05343ac84dd021a188c1db88e104aa225c19b5149802a004c0088a6917de0d8447b8077006a01e401988910f6e45228bbc0790c6e45d634e8758a2e3004400a801322c627fc1ba8a23078644745289165120e)) (q (ReplayFast.packedGroup 6 0x28cc51588f11256326c1d9910d0f7a25fc1028a35935a09a2393c33509691a1e5308a390d3a23f4390894d1286251c393833517b61a1c09e811b1aee1d7a343c69d146a00c4017814d0d0e07a46094bdb94c228e434e836300f229241df8031005e376c0a8472780f229240928075002a004c008847d08fe251c4a289ff0e4a1c9c38d8bdaa2830b5c2558426a2771b64694512f888212fa7eec2291fb93e4621f8f909a8b0efc23f8d44814b0cbc05288c505b93e6e3b28a1a94c30d8c03c8a49077e0054009801114c21b547cd8a691aae454a888c94d1d253e6e0088015002601e452483bf14c21b541b19111085200c448e8921129a21540118a6d1a0a122c8a49123220e29440748691071e3e6c88eca33145640b64968c9b20193e6e8168f9b125544461b18031002a004c0088d27220e29da70cc95b2191298600a8013002238645288a6122e227ea530c0110026005403c8a49077e0d8c70c8a511aae29a4377869101d204846938be70cae10a421e843f11d618ec32e838f0e2e1b3436590cd0b4a2984512869b195e23f447f8a6d1436008c785c48b18ad29865198a2b004a10cc28b8a5912e6402c4af892114c207ec42a88369cb301e48bb4e19802a004c0088079227629226bbc6130149355e2208d2697b73c2c052832f084d2e6e434890e88671a3c70c407988660494018803300f2290422883a6926b226c60c467190be3bb203cc07914da10cc00a801300222f6c505867114b224d45cd8a6899cb22c47244b9b87860d8c5198a2b006a00540098025002200cc8868b9b14ba340c3bc88130f6e29340118855228a241c48486d508924474453896f175a2f5c370915297370f0c5cd8363146600d400a8013004a0044019825f076635b424d8a290ef61edc42a89071212008c22484471142238449487c90bae43625cdc03500662e6a49ac01500260044505867114b200d4019893517371fa43fd8ce4926b0d8c00a80130022282c338893514b22e6c42a8d769737296422b8d571aee2e6c4784d77806a00cc3dc87b70ef61de45308e59103d2e6e52c80150026004443e8f9b1222298441889290b4a1ad43868b9a9aaf29640928c43123629847cd883312560ae4698493594b2115c092807700ea00d4009801100661d8c3db887d1f3624ac23e841f08420b744a98d77013e05e2338c3f3126a19c44f989c7045a201c1e1836309720e3c1c5818f089a01ac17582f3051a3e0400a80130022008c47482850ae218aa338c01100260054534822d07860d8c5158025071e0e2c6ab8a39222244dc3b5876912b2038c3385115925218143605111831e12e4519802505e611344e68ec710d629926abc3c306c608b41c7801500260044074912e926b08b440383c306c60fcc25c8a33004a43841c7838b08923a945eb8d3b12e626fc4c989db221a355c07480dd02be24d447591370f3621a4279851f1e123b3c1a7510d893a0ed40df892c9d4b21cc7c08e458bb6241a6abcd571c893a8e05e815e9c8b37045324d5794720f0c1168363100e0e2c2248429071e43840928a33145600c40178015002600940088905226e45047c087670ed61da453b85db145225645eb80bb076a431423e8bad083e10842fb82d703e61a8c05281cb029924d61b18a2b004a23c486d876912b2043c49a4bdba22a01e45368d571c8a1a5403c8a6d1aae44542198e4517b60f0c36a827b06c604945198015002600940088a510dc21b6437189fb0d3a28848918d2701d21c5c2148447120a0e3c36586cd1a7625cc2d28173134a08cc0fc81ff03f60ecc478883708fa4434514841f0bee3a925edc3c30d162f6c526836321c21a5452886e322ae4442722cbdb149a005400980111c8a28847518a64a2af28cc51580250dc203a41c7851b1a76089c7b586589d470d8c1e191231c1e1b545198a2b004a45147518a510dc2349c5eb8905223a229c8af5145888e41aa891c49d223f04441da511d901628cc5158025125224ac47081c10936189c3148bd897b70054009801100461a6c5ed88171032447a5edc035005e005400980110066168c2cf86230ab6286c86b88a10fe629645ed88e09c8b0fa472251159aae00d400a8013002200cc0118dc114b234944838a2910aa3fde3bd87b69aaf10cc00a80130022355c51080110026005453484571fed44365198a2b004a3dac72481f903f6126c767896f06413fde0088013002a29a44a98ff6a16f11344e5c965139540b631c91449fef005400980111aee24744fd86d50dfe45c45284d5787d24432219c079148a3fdc2198a3914da0054009801114d207cc0098011002a355c51183c3092a0dac018802f076a043434e814c8ce3004400a801314ee1a8c3384433802a004c0088a69225e0044009801514d2355c00a80130022288c5368495006a00cc0118c57205a10cc52e8a59102a340a816c0e9079a12541b58a33145600941c78ded1256326c1da83b303f206fc4b7810f175a3efc8164ff7948a01e47fb8a4114da42dc1de83cd1472443634e8e44a16f12541b58a33145624ac6f68c9b076a0ecc4b781bf012226ec85b510b8dc2241a85bc36b092a3ff40928031002a004c0088033074a0e9c1f184291416242420082571fa20b0a7fbca6d078610dc24a836b146628ac01289091a6e3ff44958ded19363fdc35585df192e) (ReplayFast.packedGroup 6 0x1fa43cb8f810eca282c40b8a1aa3131d147cd5183a306004447a8efaa3071bfc88380110dfe44247cd89ef190606943a0891c9f37004402188f5008e1a227c1c01111ea23dc02280470a1616443cb87e31f350d76008878d0dfe4424022809b008227bc48e8429060e461c2688d1117822f8c511825114e60d740d289ff230619bc7c185910562282a8c3c307111e39ac29886670cde1a948bdc399020d442637f8921221229cc8bd9106a30b178c2e3435d85fe0d728c1c66b22f710a41b080db0732288c1e9838ca2cb225c3f3514b90d2309a863c89717713da617b82da922f00448bd412592a60044233809b024a245c1f1835b0602246a48bc011024a119c04d89ef1926246c26883010be60d6c040888f034e09241d4412588ce24740088467024a13ac4f78f6912fa246c64185f3111e0c141d083a911ea245c0a28efa922f1bfc08441258022119c4f78f6912fa28a448b847d004600dc4f689d5077a0f8c1f28a0b1442246c42a8c83024a283c53884a513fe0dac3b3880d11e21e643cb84f3194a0ed413e822304b6044406388e312be22744bf4f69802227bc03d8e6319253bb62338eec922f119c27389171ddb068c48e49178022119c04d809d13de25f448d8c83141e245c5388c930e7a25244a388fb11a138ce1e18dbc9a670f8c7194c218bfa431a48bc0231452226c42a803713da27543b387ff1b0624ac0e088e1050a1e643cb88311832238c0fd85d509e20c5c4b38091175a25fc4f889bb12b616bc61083731ed10496268891706ea27fc24a81251451245e008891709a228a442a89ef006e27b44ea87051906283c01187670ffe226c4708eed0f3230644188d83125634cc14285d503f60c5c27881c113fe259c4bf83fd13e2452a268c01113de22148b28e6309a1459600889ef110a398c00889ef23062f02268c01114e2215443e888513de2f04011846f123a1344539916519b913464a784d0a2cb00444f78bc122ca460e2379181929a24728bfc78111f61f9a8b2c0110046225c022804722ca29c28bdc8971142345450d44d194e2004450787ff008a011c26889ff1772225c8b2c8a11436457e3c084dd91fe1f9a268c46f06ea13441f1824f074e069c0cc891d099e3242268c01106ea11bc507804500820e8c62a8f0f034e066410f824f14ee2474648879d184e134428d8a1b09ba0ad24ebc01113ad34ce008809b1d5634ca8aac94d12312f1e28e8515178d386618d8e18a22f09747d787c493af254c4eb50998456088c5e45001844e0d9c1c74dcd87b24262682c781118645525f7c8bf12892f6e43a8443121129b64a6894494cb10f4117839294bb1594344419582b20774073819494b31114528c6df12152936388892c81cb112407283929493435c0114a458db21952520c50f0ed21e6a51ec7170d9528ce2478bd894571b2c4fdc61f1095237e0d981b51259049e2868658824b0a6c011407983e6138203ac7631b9900d60f5875880630c6c0184033840607e41c54031861e12fa017c77b200100460088a64804b0dbc00ac63d11e1004e4d689c080230054009801122be0054009801100f2292488b802f0d162f6c03a8a41024a00d4018803322ca34141d283a7148a10a41b583b5097e13041a48a3d07ce288409181270d2a1a6c5288a4d004a29747008a590a3645b446f857e804b00bc3458bdb002a004c0088079149201d45209165148a0dac88b83b5024a00c401983a5074e10a425f8349147a0f9c510869514a213040918bef0d36293408781dd068e329413280250c72315c20189fb14da055c38d86cc804b00bc3458a331456009432b86590bb645de2868bc8a2db146c69a88eb0cb145ae08682550771445e03a8a41024a00c40198e4f14ca0054009801100f2292403a8a4108fe27fc8b28a69121200540098011222d00be532802f0022004c00a807514820dac4ff916522bf457c5345165824a00c4019916388ba0e9a727c429074d00be03c8a49005e122c5368011002a004c727894d14d2008c8afc015002600448af911790b221a488b8a290ef629628afc075148204940188033223b3a141d34e4f805e01e4524848b14da11f4749402f805e2f6e03c83c9149104a636c890a805f0ed41d98255021a01d4520807914920494018802f002a004c0088033074a0e9c21484c1097e07640d8812906723b3c0a68a2107e2048c13d82b11c9e294488e8a6917de393c5288125002a004c008915f13f618e45ed88f114da1d8c6bc515f806a00cc38b8caf21261a043ac88f311fe244c2c487b71035447600880150026455c4fd8caf11fa447453651578c721b6432b4f4b887a3d2a8a9c4ab083d44c621e838b1cb30ba425f4d778d3219b2530c36314730efc6ad468792e602964d2823280ef181c3e1407580ee01d41c080790d0e11ec72c8a6d11fa1c845308a39226235dc03c8a49024a01dc00a8013002211f423f89ff083e02944a551318d3a00c401781e9023605326bbc36300f229241df8011002600543438a6914c228e46ed84410d3a00c40178d769cb301e45248011002600543438a690882298451c869d06c60efc018802f09160ed40868d77a2620532343c68714da35dc3868e589aef01e4524868714da122c5308a3900220054009869d06c60efc01183b5021a005400980110d0623fc62b8a1a97b7))) (q (q (ReplayFast.packedGroup 6 0x1bc5698073212e02d48f780b70162168c3e6859a9a5b01bc5698781212e47fa037d097159e02d45638e351a5a01bc56f883f0ec61a6c5618d3510aa45546d74e359a5a47e43908dae9a4f0e940668e5c99af0f6469380e919ad34b63869097159e1fb43dd80b5158e01bc56f883f11e61d8c04b91eb158634d442a8919124210a428386890cfe34b43c487870d3a254c71a89ef155e2afc3e187c507be15142a390d08a0f141c2b24e3580de2b7c41f915515b638d457151f9907e02dc0598758a3d720fc34d91eaa3ef0bb425f51f590aa236c4908429097d02d684b883f11e601cc8fb850323ce47e433591f50f1227bc0668c35212e2b3c04b8095012620fc8fc866b23ee140c8fa878913de03f47fc87630f022b4c3f6850b0f3608b4559807104a201cc8f380b50162150c2c28e5f04aa0ac28facad723ee142c84b91f4a3f301cc84b920323ef20fc8f6c6950ccd36be6d78adaa12f2b6c3bc8ad30ef62b5c0378adf212e25344a98ae31a922afa84bd09723c647da868c0b9014e28c408c8aaf176212240ed84c09b5f47b4571406f907e01ba6ccc175084901be05b80b323f201bc3ac4d5f81b6455a037c093012a025c8fc807300de1dec3be85c90d963cbc5e786d90ef62b5c6928ada80df1a2c8fc80950126025c8fd91ff0f021e243c389ef1abe0ef40378ff91b322b1c6d78aaf01d2455c7978bf515760d948684daf91e61a7c08c8a5c9b33025c8ff87891b5e1e1c4f791f90cde03346cc52058dba241a6ccc7870f0223cc6cc4daf959e47ec3b1850b24021e5a037c68b23fe1e1c3c489ef23f601cc6d7806f0cde480e34b91e680df1e1c3c489ef159e1e045698daf1abe23dc0388ac700de093c1d38429121248064348ada80df36bc8fc890311ee0254049807100de025c1f19201043e0e9c214847717ea04a47974d5f959e1e0456987870f1227bc47b8d5f1b5e0e9410f9201a2962b6a6d7d1f9012a024c04b80db019e03f43668ac722ae3cba6afcacf0f022b4c3c3878913de02e44118763012a024c03880971ff209446d7887310ea480455983d7155608b43cd911717fe480c2778d5ea40728c4053897314de480c12c895e97ff11245ff8392a40729bc0538a3112e634ec4af898306ce0b141045201816a02c404a8279055936be3c08ad30f0e1e244f780b923f21d8c53780b50162029c04a80931462025c48387990f2e36bc11782270a16176c55982ad04aa1f1c27789591a761b8c36f8ac71e5e19bc06786cca3ff34b456751fd90be1e628fdcacf0ffe2b6a8fccadb0e4247de571870d23d947d66a78acea3e71b6469251f18db2241a8f7c5030a7d47b671a8928a3d702dc059870d0eb147a60ba86d0a3cf140c29d51e58a0646328f1c721212d4786220838ca0070d9c801492f893622a449747e591e61f928efc3e1009604c26f2c3d71bc94776081866aa3b71e6c476838ea3b321fc296884b0c3a14228ebc815112947562358bc0a3a711748e8c375083d2fbe47d8beea39f215c4184d858d1a361282ccba920b1473659f8e3b1671472e0d38d092393007c08451c785b221428dfc3a5074206948df51c586ea0e848e1c45908b602028e0c3770efe0e941d087b10f6a06942f891bf860e02028dec967143d2f763c4883b060a2f7473b51bb89560b5c463894b11e62132842c311210946e6483890b10de10ec69d51b791ea108421381a905f202028dac50d0ca60e4c1c682f103fa0da45e451b3866a12dc05088d2a36317cc0d480809ecf18fc7b351af832e05da8d6c71f0c4146ae35c90ab125a18140dc80bd03060c7c4ba897f175a26644af8fbf02be46a61b888f0a34f2f04237891ca34b19bc3d683a6a3471a5433f51a184de1f7a8cfc8731ad146763759106a33724ac64d88df06262eb272acb4f1caa2cf28ccc3790f0223d41bb8d1506ea3bfc2f385010a0a1f9c1398e01112945b6346916ca32f040c1d15195805a00ac3ce5193804a0db44af519180da284c43b518f8f2243928c5c8f512961a240e8811e99c712545dc83b3112e338a8c4c0fd020a05e2510caaf0032006c00b8a20a30f0d8c1df83b2a3072264592517b8b223422884c34717b143fe3c088bf197d004600890fea20300448804a558022295285cc0112171320e0088c82a2070044881497d802225f2688c0111a2142260089088a1c700448714cab802232aa645c011191539a60088e689f8b00447e24cfd802233f27c7c0111f1d3d1e0088f469e270044789409b8022026a04cc0110131010e0088042813b004404e40458022011277dc0111df5011e00880469a2b004468a4f1580223c52732c0111cc9398e0088e629cef004473b4e5d80223972685c0111a1533fe0088cfe94ff004453f4c61802231825f2c01117c90206008808097bf00445ef4bc180222f025f1c01117c53e6e44b88309f0706a40ce842286bb00448c18a0f008a011c47a88f71f361f8c50d918b22f61fb4884885500820d747c191890b393e6e008918b23061bfc88489ef1f3624748bd85910cde06945e09186a2f71bfc7cd891d2316460c88486a3231a19bc0d2917aa31b17c429d4f9ba3161d047cd518b8022460c50786ff221227bc333850b23162f040118be91451462e00891090dfe199c2f891830a76142c3358a0f10aa011c0208105034a288c48e91890b42) (ReplayFast.packedGroup 6 0x3cbc34e8e34814f01c434e892f2402446c55f8e1f15c601c46ac8adf016e02cc05880950126025c56d883f0eb23e943868f2f0db2195c06d80a702a924be900911b157e356456f8e1f15c601c405b80b3012a024c04b868b15b620fc34687591f4a2b0c3868f2f0db218e46d680a794de029c04a80931462025c1de83e51ff20d8c886890b228a1ae4494892f08923d926d6c0b7016602c40aa815301b619ec6d6865aa403356456f86e1120e356456f886f15b5446e038869d2235478e22291b58dc6242a8d5c6e10a2e195288dce1f15c602dc059883f19c21d62884c15502a603340854e1f9c3e01c284bc3c9077141ae1a091089c6321c41a388e29c3f1a746d9c0b7016620fc6d7c7210eb1354e3d787b7054e207a6a8c6b9120e169442a884a8f1f1e3c2904d4f88fa33ba6a6c8a91d5d32f6221906a98b303a41c94c4590e22424569c2eb11c52b3e12183a6956f123465e4ab3901e2abe02583db18b102d628587ae80e32abc03880b5159d0cee43491f0816b1a446ac8adf14de029c04a80931462025c05a870d0e421c5c5718f2f0db218e432b8655125214548d540b5907e356456f80b701661d6434d8ac32402146c4028d3522da2424483879d0ed21dac37082ef1aa101c65578691107e356456f8a6f016e02cc0538095012628c404b80710d361d6438687210e2e2b8c79786d90c72195c07386550252241c85586b9125224b42e78db280e32abc3228d4d1aa601c45618adb10162b0c0498095012e387c5598f2f156e2b8c6ac8adf06763fe405a8909121621bc3719096816b356456f914501d2024c04a80971e5e1a4441f8a6f014e28c4224843715761b343658175016a2b4c482885910de195c56b8d3b1ed617146a74ad39ab22b7c0538a31120e2b4c370806d141902d603789291b06225c56b884d0b8a02d2569cdaf1b9a1c4c56b81c105350cee6ac8adf0126025404b8f2f107e19146228909120e064c3708e3111fe483c5698dcd18ae070419d4e3180de38c43664ab7a236387c41f8d5915be01bc47e8951157e1b348da8ab71c6323e41ba8e30a36b1a4453780a71462110466b8d29176a145c37191b49567356456f86390db21a44037865701d22adc32a8129120e142c28b850d05e61ebc3db8d510fd2087c1248ab300960a24102820311e1387e3488d5915be29bc0538095012628c404b870d0e421c5c70f8ae2a2371a4441f8d5915be29bc05b80b3014e02540498a31012e36543ae91e30d361c3438b8ae31586387e79786d90c72195c07386550252241c85586b9125224b428b8db385e606e4302911a9a9b10a40388aaf107e356456f8645016e02cc04a8093012e387c6a6812912163cbc37186e10e2e1d6434d8ac3212e2adc56d8c45907e01bc039885915ae1b2c2e28539188a1ebc3db88ff1b65425e3488a6f014e28c48da8cd69a9b10a46a6407180e210a442a8d4d9ab2353270fc3cd155d01c642a883f1ab22b7c05b80b3012a024c04b80711c3e1d72038c07115b5387e38b91f11e5d01c6557885500e201cc6ac88911c3e1a4441f8adf00de02540498097212e3fe407491571e5e1c5c36686cb0b8a483447c920f91fe23f45698da315c5483606b8e3106f627ba84bcd5915be01bc84b8abf12aa23f447c8375157647ee2188908a1a304241d350979ab22b7c03780950126025c4a88ae3120e24a436c88a11e5e2b4c38b88ff1c5231126a9caaf077a0f641f08ab7156609246a94e1f816620fc05b870d0eb21a6c561880b0d22356456f8a6f014e28c46e68daf15c6254455f83df1c3e1c545068967068243b447488e30c520c7c0368f85888612fa70fc1c1037e06d409781330982036c074804b08622adc5598abb04920dd41d34daf816620fc05b870d0eb21a6c561880b1b9a356456f80950126025c48386e30db21b84797833b240636ba6e6c5fd0c1623826d7c69100de02540498097038206fc0da892b11422b4c47f8c451b9a3fe219dca6f014e28c43898a07141a2f5c4b3833b1152238a6acc0b70166025404980971c3e3e144a9894d15b6425c55f8ae30e1a1d64345869d0d2a1a6c5578ac71586356456790d11e5e1c3c3888daf10fa47ea6d7cdaf124147fe44d8d889b5f0f7c0378a6f014e28c42148daf156e117455d8485210e130490684be9ab33e1456d8953157e253457180b31c3e02dc84b870d0eb21a2c34e8aaf0d362b0c4058695158e0f7c53780a71462146c6ac91ff0852335c55b845d157612148438c9b098212fc0da920d83ba0d1c8454d598a362abc0498855122634d48b6879d0eca036c074821f15a62adc1d38e291ab1482e8a18da0a40717143654f85a3c62b8c9018855016e02cc70f875d0e1a36547c28acf0d3a1a5434d8aaf158e2b0c8b680e9156e324c62f8abe9f0b478c5719203016e02cc70f875d0e1a3e12904c051026936de6db84bea40f0d2426252039c3e24628ffce1f1241434684b8953157e2b8c56d90d123f747ac56b51f98b4a1b2a8f5c89b19b943463548e1f157e2b8c53780a7201610a41e4848b097e13041a081b519ba182c806509792a62afc6b1cae30916358a7d2c0b7016638d638b87589b5f1a440748cd71f4a0e4a6b1c92d15c5353e0fb89ee9a5b11746b140b585b227ba037d097159e02d4563806f15a61e0456b8d2d1586146c6a74d2d9a5a)) (q (ReplayFast.packedGroup 6 0x1bc84450e380de438a655c06f1955322e0378c8a9cd301bc7344fc580de3f1267ec06f19f93d1e0378f469e2701bc789401980de006200bc06f002d006e037801a9e3301bc78c4e6580de3992731c06f1cc539de0378e769a1701bc6854cff80de33fa53fc06f14fd31860378c6097cb01bc5f24c1d80de307202ac06f00a9015e0378056982701bc609408180de02025efc06f17bd2f060378bc097c701bc5f1530385e6379a980c63b0c7a2ec297fc7ed045e309c179838aa5fb01bc7c780170036006402387e0a5f71d943f68796a5f301bc37b86f301014bde1d2823b008547f63b391fca5eb0c0c12852f380de440448d92f1860a0e9a977c5f10be619ba976c06f049243cc3da85f1237d4bae5cb848b16994ba647683b6a5cf23cc95e50238792408a2f5c75b0ebe17ac31b52e580de1c847498bcb095a304c6be51c380de470a971c303035211da970c307060a0ea276dc0ff07ca3b6a070c9f313ea27dc7248bd704c603844af52df88fe408a96ec06f1782213296dc67f0d121a7c08f4fed80de006c7f652d98c324b5e3698c4d0d964b560ce9266a5a71a0c968c0cd023d4b3e255841f065e252a155c1d505554b3647a88f70fc63b7c965c33304e54b26335866f0d4214ea963c06f0dfa1c0404044d180de005c00d84d0a58b2144425832f05b54b0e0378019002e006c4ff52c19096213c3c492bf865a0b6a8d3c06f234e246295ec06f0a6a3f843d787b51d8a17cc18280808ffb097c3fe52bb8c2a14142e352b98042170416e52b780de16f404086f102ce1b32620c81718814ad61be837b14454ace465894aa5631d6c3ae869b0c6d499e0e59266a55f067c0fa52ad90b22c92955c1d52539388634688051c414aa640987dea54f0b4442652a598ae2c9a951c19f0eb14a862ab867ea53f22ac592529d839a1b3294dc43102514a6602982aca52f26044d0529586d6308a949c25f04ca08c2948c76d10614a3e2218347097d4a3631485190ae94a2e0f9875ea51343dc4c18d3aa04710c41b58c8923f641b465284030802177c0c388591a7600c410090229d471afc35c81bb1d454a1e25484a71ff14a163b38d34a5073bac5925281823a026293fc1d101b149f624a836b077549ee08b8098a35f072c06991aea4f3435c593527784da0aca93ac8ab016d181649689290d720c7c3028d20a4e709c410e527186d62c5a937c5e50b9149b60e884aea4d71b4c365819d02ed49a659d88691669499e0698176a49b01bc4a3924d128549964348b211a522d1a931cb2724c334a45a6525f8fde1fac5ae50b980de005c85c4e3d8eca38f28c1cb2723062c8a92ec1190216055292dc11b0d05496639988c51285495e4638944a4ab0cd4468525380de006400d801714d149462cf85a10bd214fa927c85510963b62926c1d11825479602982b6a2970ccc7c7c06f1f1d41a6032906899c70dac671454b91d6152a7b8c27b1ee13f3e4928fce8b671e1c2d94ef190463bc2882c7eb22953c564319104919f23cc78a47e580de066404047e18fca1f82466c8cd0146233a834c03b20d14156057905497a318e45e8519391da464a66bc69119ad3dc64928f70a13300ac84c4bc780562f1a8ecc7fb1b3d3f3e1c08fce8b6716cc8ec40a78a06029a768c8f71da13d7652d8f5ca39f1d9c8e74d5787a2355a7a5c3cf1e95423e401908e950f1fc45434f018c3e3c02784c8111e113fee3f88ffa998b23f46624c21815e3082864c03f219133ee47f8cfa9e071e1478151c78f12471a8bfc8bf22fd3f9e34a8cb085cf0b9c7f34f398efa3ce27dcc32b1f7102ce30a80b28f471e8c8f24f69841a3da2866c0d32199432e3c090caa497167c30785a2a49301bc00c80170036286a923c06f0032005c00d8a72996b32d4922c06f002e006c00c8d14997701bc65d4f8f80323e3a921c04f0519490612687b6a47f142c3dc523d86d630ea91dc495194948e600e82431cb948de2208dbd877e36f291ac0db0cb948ce12f9186a46310a4719522f86f623e2916c0dd071d48ae72386caa453012c1ed828c820f0074083522791d6195a912c01f02ed488e5eb8c20a44310c454d521f820648761f383a4a4371a6408352198492485e1f183a0a42b23ec47c52138916461a908c2ef05d60a1a907cf9f050215fa906c20d049d480622e89209397272c2274cb7996e166a8dec21f0cba036c1d4511b85b2213286fc103074d3e960868c4c9ecb1a943354ec1803a042a6b7c47f1add387e1ba8d789b6713042628311069936b642f8ddc9b2b253c6494d8193c215226b1c363076d35660888132979f34ec087895881631dac0584ae3a37a22f256fc85711c12b6e3ff8d8095af22dc495831b125d2b1e21c90de9587007c0834abf8ae204d255dc2eb069929be247892c946325ac02749ef849e0e82497c7650f8920fe4368d3a816f1d943f88d9e816714142b240b183f21e62049c18d098101ce220807186c60e32037c06f107e02dc05980710eb21c346d98d6280e301c45e7406f81262afc4a88ae315b620fc0388ac700de02dc05986950eb23e9438689291b06483c44b8ad71bda2aec03988f8812f1b7c36e8bd680e720fc0388ac71ab201bc04b80731da20df433389ef014f14bc760409591aa2132049c071158e1a546ca4071814e01c405b80b3012a024c04b8639107e) (q (ReplayFast.packedGroup 6 0x507e8fd8b50a83b008429c807d0bc63b5676a941b83aa07343674ed5803a3b52a0cc66b280f06640bb49339266501ca0bc0a12823028c25b53fb8fd24feaa03d4071266028400e872f0d961d242da861502ee0664a0894158b2219aaa09c36519b55046010853b0efe19ac6268d790d32346aa03c9330146028401094070b6a185430b85390b2235f425b540f96d21db45b3540d972a2e445898b8b28172264a04c76d23b1501e49980a101462ef425b540598c22482a01cc57172950062c885850cfd4ffe38693fb925a4fea8cbc3e5232d4ff661c8b8aa7f73bcc5cc53f992564fde5bf88ab16f94fc65cb8b891ada2e3a9f6ce4b16fe1db45be493392660dec05093ed0efe1eac9f887490a6a14dc20d840f02da23e410e80810fae4f2418493f586b2207a9f8c72927e24fb29f9d1c7119a18829f8c7ab0efe0dec051802111f21b2c36688ff0b6a106c29c821d103209da9f6c93327da1d2420d840f27e21b2401085b50a7605b49f98080a15b2e3c5888b81215a2c9a9f9c0a3014237fc40e84b504720d6418453f18e92103c49089330a16471c36593efa7be1c3423e87e9125a3bca9f6c47518494fae5ca8b9115b62e0a9f4c3a1074e0f9c08453e78ece1e6a9f0c923160d24ce1bd93e10efe1eac49987490a6a14dc20d840f02da485440f821d01020a5c1844933a7c21eac3bf872f06f6028c4998cc327ce206413b821d08361b329f3c0210a72178c36553e586c60eca499c77f06f624cc47c53e18e5e4f84661881b27c7163c2c88756998723ec66153e18e5e008449986cb0b6a185423a853b0d4219fa9efcb9517222fa45c153dd964e2c949edcbe916414f662308080922f245c450889b2196286a9d6c09b01320274481892511a6159c44b86eb125624a423e870d0d96211c2de86370eae255463286eb1b5206649d6817709b607cc20f8375202d4f5e47f8684a7ab238c4708909120e18a40c993d385d63fc29e8c5d71fe14f3e04e809b05ba28a403f889b0b92434e63f86ca9ef7434c478849b1ef54f365248a0ea79707440e58426a7930cc425a53c797161b645b953c58fda24ba9e1c49109262eb29e0c24907c60ea29dfc8990eda1fcc3e14c5186ee0dec5958437167d29fe4a98c5114fd4ef612e88af0f894eee391871f26db00649b653b98bd217bc3b0516386ea458a9dbc7491c8e1b429dad33b074d4ece37a83c30852412c29b8c6116a235141c68a3901b6048c6d486a315f93f1637a8fc5123221f4641819b034a1d243688e470cdd4ec60409333266d4ebe11d9276a75b1d6433385e90c6d4eae2f79332a75323e41bb8379008d4e9e47b83a4a6e71de41369372a74b1de43ee87e7102a09ca9d1c779102a4e8611e8c1ea73f142c700539d86f20ddc9bb539b8d3247729ccc699271e040c33585ef1cca44049cbc24507514e566be86830ac6046c85c53938fce1f843bc8820a72321a48fd4f338ef220543ef415982b23cca7a6c3dd1e994e3e0818d76a68f156c9a3538d866209ca9c4c73527114e2e6ff8c470e6a1ccc85c53898e663e3a9c3c77910264af29c2c0db220d11ae48e846b19054a8634b92a0a70727146d953818e821cec333537f8e4a45f29b3d3670cdd4df61ab82ac9e33006c2ae8f18a6f721645da537990b2456a9bbc561008d4dbe348868d15d94dae9b5936ea6eb452c3f15373902a1f8a9b8c8571cdd4dbe0ea861f066a4db600b801b14e14dae30f81d5066a00629b4ce5906860a327e3c1dd1f8d4d9e2858be8a6cb230c46090b8a6c726944b95361901a21646c3535f8ac2158c00b8046a6bb06840fa52fda5fa49143e68688a6b721644715359901a2c329abcc8908064d5636a8fb0a6a7069c0845351918a252a9a7c0810a6e199a9a6c07d033e18dc3ac534b8f0a1e0c0214e5d9cba042403d824e9c230f84708534985fa0d6a9a3c8170fc14d1635192c70cd54d0e46488cb21714d0612591bf0f6d3c6678c8688a67f155c34052b78e3a4ada897c1f9062a0b8c897533d87d207cc0a7533b86f20ddc5385339864a0d6a10dc84f1096086c16d4ce59166339299bc0ff07454cd636c86bea66711942318080a52f1b34365816d0b7a02028cdc441006212fc1c5913104fa44be134929704654026220912f09822ed469482ed23360634804533188be25da8c0c6ff23014cbe1e683c915d507263b081c90ead4cb640688e0a657324c685c3051a154ca611e87b4a64f08ec1d050958862121464491fb098212fc36e86df23ee2f5c8cd4097a10e025c84a9325914e42ba84ac49920da425472491b8812f421c836892d19361c447248bad012e46e2811c47f20454c8e21889dca6430b5400c531f8dfe455298ec8cb12894c6e6418920a63310940e68178a62f07d43ac531588aa114c040531392424c46230930f88be0202986c5a917b14c2e22f8e6487d70e841f583a69a4324ac64d8d20a3ef0bcc8fb4e5985de3962984c3c506da095c8a7530788364afa7b2c0f71ec94c169828b0b0ff62df2982c7ed100e2c328eacb83100e2c4a037c06f23a92f760378bdca36301bc8d851b780de46da8dfc06f237d471603791c4a38301bc8e0440b80de102a4ebc06f13ad00460378010a20301bc8804a5580de2952641c06f1905440e037910292fb01bc4be4d1180de34427b1c06f1ec544960379124a113) (ReplayFast.packedGroup 6 0x1d8c3f393ec8e931d2437584b09b4b02840e68e470da51d26258850b08ea341c00f87490da61caca104d4f803e30163a486d29493508c483493fa7da24cea11890718091d260ce81cd02ed12c623e893309621d2452487a1284a353c29792ab127e36948cd93fe9b4b24fca128bf5252e1b3404e82d1083221344c287cf11a924fe6d28941127e213420bc41711f1369694b86cd05a21064426893d13091036805845f08c2103404085e310a1353e2588a490f4250943a4893308fa353c6d281d523363d9429493fe9ecb36940ea8749096229243d094251a9e24cc23e94671ec936966a784b114921e84a128749126611f49018bf50d964a7404e8a7128ce204c9248c570045353e52487a10e9212c46a78941127e213420b89849a9f1d24258893324062fd4a244cefa3860e9a524cda519de4aac3a48a491a9e466c258893308fa4b0429393fea5834aac23e905b1ecb4b0430f801b28b936963958a489a9f33bc9558749096224cc19a94251b4a4b04479905b0b2216147b2866b25a230d2524d2ab0e9212c4499920317ea4a5c366809b141e0274168840f1242494c9b58a711a9e21343c08a492491353e6a78a70a6d724cc258874917ea480c04d809d25561b34207892124a61fa4901809b25560274022804722fe49243b2850b1822008a677c749096211f423a86cb25822504677936aa583213c20d86d09b4b0cd45d4809a8e931d24960852f12664aac25887a1284a3694780847d28ae517600b93fea8af4b0495584b10e921e84499852f0e563696a1284b71b4a51260219415808e3132960c4b10e921e84a12893325823c040ea801700361c3423e872b28ad4b0625887490f42509449992031d0216442c2929d1b4a416602186809b4b369400b4e81a8ce512429c4749a8ba24cc2588e81255651ac960801f002e1d2430f9439282a4162960c70d126612c474092ab258211f4a36852728ad51b682d86d102ee01f403d91e725894b0649984b11d024aac38d946aa0b34164960853aa8d71b2c366905b28725052a2ec93309623a0419a9425287e2ea482c88f3013616442c2866b019a30d2a2ccb3f1bf22caaa0dc3cd15e53a0623a941b287e3a043658f010c3e47bc960c07f25813a0623a8e80a89301fc962543f866a3c6c96053ff994629c2338ca290046282ca218a1a896324cc25887ab0ce250fc9ff87a108fa516486a870d23365124a2bc92d14e150fe051832d064e391c8f486d10136103c0b6852d28ad466e00b861723d143565fa84cb0d952ef6019919a8ce32ef4338943f123136d699983791b693f4661c8b3706ca10dc7e8915a8ce351749ff84b70146391c5de84b10f5611f433888f50d961b44386943921aa24b49bccb3f26f22e628e6cb37239a2c02338c7170ce151a646992448ce312c43d089330ce15186a308b3c9f933f2459554678bc6140429c5465966e228459d4cb3a17232cc3445463967a2e64a30cb131ee22ca2a2fc92b167e4de65c98b9726f22caaa2ec4b112661e84a2cc8fd28b1516e99983a6a8b31cac3385457861202025dec71717794ff65c893fd173128de7f28a36a8ab2ce442c8b3aa8772e4c42c8b96a7ff0284723941a9b270d946c953fb969630e45a44bbd8d9a1b2c0e68e471273028c257467191f21b3436580d7099512c62588933276e05d426586cb081e2484955847d0a164fec3f484ab177a006c33844cb9c8e140404e44b1a8764aac9ff8921276e2464a1c84cb2072164482d86cb127212c294fd29f1645514e1e1838ca8970f0c59553ffa89650ec23e850b27f64ffaa28d439276d512e395944aa89f2ce459a8be9167551361f383a2a89750ec9ffd3b7039a50e436585e30a024ffaa24c7290035511e00b8022a88b28a45078be9004519c69298a290ce2283aa21c25f17a54fee38693faa8830f245a154218e1a5082740c6d10036005c740853ea87f132c490543d8336499aa1dc4750d961c6c386850b284311f4a105439819e501aa1ac0d3219a501c0aa4c0597062e446028b94a8673b64484541996b61a345b44a9f953e2c4a77ac58f0bd2150223bc07d00fe11da76ac58509fe14f2499c9332556006476a9419286a3bd2a0cc77f0f5650c2a01cb4708822c8277aced5276e103c49089331c8e1b2c38692ab003212ac23e850b27f53b564998ef525560064196833528661dfc3d5884d2832391c9db86cb1daa055c0cd892119760064196877f043a23d419a86731e060ddc1b0847d0e561c34a1c8b9928062e2aa1cc92d167e336c595543786922d1aa0cc01d28324edaa11ced928462e0aa19d433286b1e24a125433813e3bd4010801d276e05dca03807d27ff505429d4ef59266008477a93ff0efe1eaca169431003205cc0ea86cf1c8e16f416c8539109a204c46a543186f60cc4a17c2d3043950b625584ad00314ffe77a89330a1611d49ff86caa8472e4442b8b94a7ff075400c84ab27fe248420786d0a84324b4a0ecb8517262fa45cb53ff8fd211f48e393fe9deb008400e941d0f4214fc23a807d1dea1b2aa0ec933283a16142c894210f56204c40c94231c8e509400c81d5284a0064a15c1d10d0150a65f88ae4a84f2cc40b18ae8a84b0cd4196884ca84711f4365870d03aa006465d832d043a0d841bb872b125a2c5459583d7162a2fc45c65421804214fc23a807d1da9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a406d81a508f20be442688972a2624a4a25551392520e345955511984a1594a1e550f9212242c2ef8ff110e20bc47198b26a8d71aac7f8543d8e2e1a54a1e4e81a8ce14e4740884b10a2536c03e801d28d6028446a550d8b22161423bc717287911ce87c87a108e611dc4b894f91d3d54267778a6b167e542c5cb54f991ea0ddc1bc948129f153ce9a283f088ef11dc91590f90f561e84a8494f30a71542e8118b50a9e711cc23b8c25299a53cc1bb837929f3026ca7c54f3a9e603f48ce5509a456541e4aa9506a87b1b34a1e8680aa0f1c5c9f154cd984a1c74a6686cc984b170c61254f3a8ae4c8417c94f2a8af21348a5945711a9541638e8034aa072e2461d8b8eaa0310040dc8160a9ff015c1f682ac85db239c17688e0a9db101c2018317058548aea7f87310d9a103c87c922b0396334c05094ed0a6a1594626522b8e62028491554ffa9da1c6c36694fda8724672a61c01702d6530c04054fb88822cb2a7cc0192586494c923802313aa27b48114f11a9d250844ee8f10a9ef100c203847f0922124c15f8a47150a2ebaa7ac07b02d653ce04d82daa9e32b145278b6b16864b7c59854efa8ce3a04a6d8018a9db1cac47e86cb2802519aa13d427162d53ae9b18230a9d311fc5a654e78cb2064432a54e5a4e223c2a1bd437161534569228f031a29538e23a8a3ca9c3033402154df88fe2d0a81cd0390e822462a55d4ab283953761f183a4a8d705dc990861f0d9d43e649f946b0e3a4fd436685910b1e43e2a35c71728d55286a6d85bd2946213416594a0a9b7212c1978850a8d724fc365946b08e953665dc8b34a9af4f344508ded16754f366f68b36a07f005c9e64c11970a40fc60853cda4a6492400c93cd26d95356135821ca9a7514c59354cf802e533aa68d4a30135533e92992490032283c011886925f508e611c821ca99b027c46a949ca997526462b54c9813e2352a63c4cf1035531659d8d37164d530e46382cb1099334e47d8cd2a95b1caca5654c1919609bc3f354bfa84624249ef54ad929652b436554bd892a2ce2a5dc245074152e638b867ea96f25543ae81c303e952d686b8b4ca967508448454b18e1a5074a57c41b125152b630c8e46a95737b4a2754a9967e2d441b5847f07fd529e2458b2ca94b10dc20354a38f124c84426549d82ce05c4a4e8080a943020416d80fb0135527e365949b0da152767ca80989517286c5398a0b151627fa938c36324e140e69db90392937073ca1c5499892a2cf2455c8ab1771525e1b584951cda2ee479d910d1ffa326c21d896f00762f62a4ac695195d524e59a8485168d4fd682d853b0bde1b2a9f7cb39090a2d2a80ac22d1651369600b8176927f1bac683472f967a2c4c5a783cb08fe4052267c5910b0a50a2266c22d27cd12c623f8b468837106c450889b170d106e5c488ab171d103e266893f0a521eac26793ef1b4a140c28084b10bde1bc4040872f081d106619683270611103e38b86d30836103c20c830911f20c9c47f93f509691cbe39786d3083235e2a1fcb4b258321645a6493f899e13349f784b10daa142c49f86f525814fbe281850110a250945d4841b0da60754a1f493f89621bbc26784cd1b4a12c42f785410b2213fc36a850b0fd24fbc807893ea7df4fbc397c4ab0e5e006aa48c3c31641523e1688850899b12c437584cc98232e145cb8c11173152365c98b971a4a2e626d2c1d51b49522647f88f906fa0dec77d5487a19a1a02a37c72b2852304c5e554298e5635f2677c37519dd1336258917b099e17bc2858d071a121e843d585930b1e204c40c94870de202042669109a84a0b4442688510b862352266c6ef0de21b5423e948d281a3c74a4494751216241ca37943b125a1c34266942903e64422a14d48f0cba196c34888ef2851523e1c280e9285350a457a548d8dde0dd48e191c50e2e0e9c266895512820fc2a45c1d121715226a3a89071a524feca1d54878e9212c2a3fc2d106113c066928b4c9b2f22646c3494182861d7a3a4c72b28fd133e25887490f42133ca1289410042301478081d50035250625886eb0962250426787490f42509468488131b2e1b0c425861f11a945ee32f917a9b2f34248bd8585285612da4a0c4cf0e921e842588d970d862504425548587420ea41bc8108a9070f2c5f8548191f23b9c1bc80989b2f133c3a487a1284a12c447e88f9180a51fc32f92f90d06074406a8d970085301600f85c5180951fe684917b0b0a35f2267c717099d51f63788080a8ef51dca2a8906a8f723d41bb83791df551e65988b6f1f9e2c72a37cb6928de2dbaa3bcd3728eb2c9c6928b24a8e732ec3f34d4f912e1372267c4cf0a02353c258547192162cf45b68b2915f60d940b1546f98722d9a9fecd3927f951b60d381a9074d4aae99993c0899f12c437584b11a1245ec2c28d7d2555133626684cf0ebd4aae37892aaa8af087404d528b92a24a2aa24cd25145150fe30f801a9b2f0b3c00c87891b2d508621b84311631504606c8098a02b2cf45c5901516254ffe59a8c89168d1d2625885ef1f561d2447e872b0cfe16449ff47498e9212c4a0881d50d8650fc25b54118e9212c42f78fab27fe164433f868111e60744a1284b6a7ff17bc2a0905b0dee197c94e536ba6660e8a960d423120e4f7a955d29d0d02391c0e89410a53b1a0493386d29ecb) (ReplayFast.packedGroup 6 0x1c66129813d0f022fd494b804700860b4442687cf0d1114f620788fb117e3a42129c7d7027a103c12993b702e605d429e94bf102e4fd4136878506f61c6400c94ad05a60a8ca5454bf86f64edc0b6850b104214c40409445859a107c214845f297d14f6285944484a71f5c09e8e890a1614fc29e847500fe205c8f4901b0d96094ca22872906f652b63c2942f04e200623ebc13d081e1e843d59537276e14dc0b9817502da0204a56953511f21f5ca909539859a0872a90d535013a43543869520a95b23eca565537902604f43d0946723d21b2c3958e9f2a6b23d41bd9468aa4323e43eb942f2a42008c6c18a28aa670a5419b5015a02a2c4aa98ca23141e29a40118a0b10d23e02a34c09b013a0264a34504da09a25faa97cb9511362e62a96d52d172e4dec5a8552d9136249c8048b4caa574bac495552989162d22a84cb4926f62e22865c2d9084d3a2609e840f06ea542486585ef0cca4be48e18e8919dd54361ba8451232d4f3e44b892914e1432ea84869521954eb629b8ceea197103c09e95092402543433593cf01fa142ca94905b10424fd480d871b0e3254ac5128a0f14d2008c53893ad17d228a4865884aaa570dd43c2823b04da50baa94c66b279e03f408283750a1614c48e18081083e0b441669444aa1b19ac9e780fd020a0dd440d85312386020420f82d1059a53ec38d90d4a79f03f408283750a6e470c040841f05a20b3486a871b14e24f3c0115509827a103ca8485ef1a0e34248e18813194205d4a864e819d021b2aa54d4a9066d549e04d809d0132533aa92d42f04d640faa91cb99171a2e5c58a8b51172650ec6cb542fa85e0062a90ca71285e4db2a84c13d081e542451e50d186ea114486790d0aa3f471c04e95159096536c46a550d8f560dd440c8533238633bc20f8ca10fca0b441668a0b1452286ca058022aa130dd42f1847523861eac20f8ca119de05d43f282d1059a132a6d5cb35160236ac59b54fb8136027404c903ea7f312549fc50579f9e415c59354c591421f2287cc0a12871371ea6d8a2b1b8d1d2659f8b8d162a2a3c5a844738da2406c717413d88e61bbc87c813d08e6204ca62413d8e9211cc87c813d298b1bac6844dc99142362209ed17b0bde1b543d585850a6a206409e8dc90e2e4ccca7d94010d02069c47a80cd074204ec0844dc9a8c61c5c340810d24e23c74a6295091602372459b55099a6e415c59554fb8bde1c5ca2d88f5280104f62c7858522f61b544aa94fb0e2e04f434081a7019a042409b875ea9f750f4a31413d8b1e16148bd871728021a0447a83a507e204f43af4749881e11cc8bd90f90e9214d447e94291d2218742b2543d92164ecea1094fb162d48ae48589071cb6216481ccb3b19122d32740c67511f111ce740847312425434a8490390d96391c30a943c9d033a0487c8815245611cc490950d0f424ecaa54c7cf11f14ece49084291232254ca54853722024ecca77d49d29de545458054ef9f9e2c6457f84851e994ece59f8b2b06ca4ecaa54c97128ce53bc42588510e3a225c15c86cf02ae52a45dc8b0116765456596848b1e9944f615c913caa1f28147ce8928aa172ce4a898b0eaa0f1974a83890aa9f30c6c3039451838240328cecb2f090a2d023a0c18d098911ce3a08473245653e4a28919ca9f353e4a84d4671479485e99992168ce737b43398b38aa0f10a406d83a6aa0b2b845358b3f172e542c5cc54fd965a2ed458b54f9aa0e53d62c785850b221c5c3ac868103e2499c36654b7972e2e4c5c6940b16294abe957875aa943456c59550d38836434aa4ecb3b1f9e2c9a9e9c85913ba349444d88e311c2064c2eb93d2a7ab2ce47e78b24a55b034c021508da55a2c9a7dbcfb7167d36d659b848516911d0623987409b4b2cfc5cc8b51287647ea3a0c0a11c8e406a339cd83167511ce91590f90f561e842398e81102625c4a8a8537211a3a7c40a8971102618dc3a088f51b6a3c749ea884d294649141958da529424e4c36686730cd54f5646187d12586338c9b64db591ea36d4773933b2752345486389fe9b4b53d404082cb1b49423687c87a10f5648ac2398e81102a25c440995150a6e18dc3a0850b203625c431b86450fd21aa4a82871d256e1a2c35186cd05be52740b888970f9e026447c948106c2518c78e8c7321624234494892b17722cbc5808b1716762ba49ea8d4d1c1e012c43790d90af542361b08c73167e2cac846950e8e8353e4a3194b70e8153e6a7c83ea9d0348ac87c87a12a123a0429b94cd29fa547638b86ccaa1f2e64628950eaa370404335551982024d123a0c9550e821a8c3ab4a2b8b8628aa165c2cb2a2f0d54184551386d63d061e58f40aa131c5ca845511a9ae24a2a84cc2521f248ac29994cd0b0a16443d587a10d9a500434088f501a6010c9909456a96f1c347778ae12a11525e990821c93f7170c4fd4fe996560f4c5a84f9d9f3a2d323a1c3d320111d064aa86cd0eba065ca5b4473a45643e43d0840f0fd211cca888813102a25c4214850b0d5254543228537266618dc93894631e3a31cca4b86cd0e1a544c335868b0e861d0435190b107de543c7f484e8a92f10a448589090bbe49c44b886a902ae066c23c82f9109a230c6d295050d1642c4a878191071a2caca4b8b16aa2b519c80d94eeaa2348ac87c87a12a1a54447405513a4e2)) (q (ReplayFast.packedGroup 6 0xbf41818241253b386c20f837d04ea0cdc2a8801b1fda4a7492445518aa20272a96c13d0f6d53062298ebb2a71136e3ab84db0eb14fce31785b50aae4fcaa5fc5530a1152363ae85950eb51886549862104994ec61f293b0a8fb07440d380d8a8e350f494b4ecda84a3b32a1ec6ed28f95006059868894bb006c85c8a5ca7fb1bac33353fb849633ba96bce49137a0d3a94ece3b14510826110836704b20822919c4cb008e1a228f7c6d30bca470c6508425065a0b728ddd1f7121145ee9fd892b253e45ec61c8ad11532296c8048b8aa2f72b5454e8a5f20122e4285fc4cb11f131be33f89338d3a047a3d0cb8b16262d3c9198b2888f70c0c23d46218606108a265c77d0efe010a129c01b02e61b4a09ec2530bde04f47d583530e2e132c32f900e899704f412985ef1f560d4c38b85410b22403a09ec35304a61e84265865f0a5e522409e44cb86a6204c38b82530bde519c29c801f09fe1b4c0ce84cb24ce05dc47f8c6e89971b4c0b9840fa01e1a747144353a982132c12985ef0a8216447d594292982132c23a82530bde1c5c49986fb0a8216447d5929d2982132c23a82530bde14fc38b89330da62f9477a91ef1f56103c22f948f02e62074466862100360d4c85f493384a617bca6084cb0e2e1bc423a85410b223eac94e82530bde530426591ef08ea1bc4040948f27da1b5428587e91265132e12986ef0995378626784030f5712547db44cf96722cfc59b8d491659132e265813d09fe140438b92d7099604f428087170da6007c129819d02ee0284a60852909fe1eac3d0840f103e54542f7819d02ee070c04092670daa1a04344869d0e9623d48e584cf06b2139ca2d842928e1133ea4684cf27d248aca4c93fc899f50f4a9a44cb8996133c26594c104a617bc207853909fe3a4c3a594288997094c377871704a617bc2078de1010205b40d491b708420dec1be86d3099617148bd8efa9bc31e8438b8253081e46ec2c2858f0a5202544668de10c421b1ca964de1881e094c3d091bb0a52025438b85ef0daa378440c85290b22500482c88f5297e50328ddc40f04a61c5ca6085ef00f6519c29c881f0f42523c466952d02e646ec00f84ff2a761b54a9e51bb89fe01ec2f7931523760d6400d86210e9a1d3c273553da58254d65cc8b95169e3c2c5c552c19216241ca3a953508824b02a9dc7ab19de4714084814902761a02a9bc25f160d54d65928d29169554ce27384e303e60fbaa22ccef06ea0bdca22552388fe2cf2a5fc2cd2a450256a4782d10d8e170ca5f90fb012a108a82cc04720b154c62188b3eaa5b1b4ca5f90fb06fa132aa91cd39083d545e17c8850a99f4c5421150d5865e4352a63cb590d1a2d9aa60c6eb04a552fe1bd82cd084d4a0e9418eeb1f022c3a8ddc7ab0a5a4c548dd8080a96323d420f54ad8bbe242298ec8fb263912c62588b34a9532c741168b06a61f2484295930ea8af23eca605445a386107a659c92d1966360c97551bb8592545a129c2530a0228f286ac32b09b9432e62f8b46a17f0b24a9983089d3b0f241e58b029967317c5a54a2ba03628aca6d801a8faf0dec74e453d8fae1b2438c8a2b0e1a025421382d105ae02040d28cb30a7a466a659ca1b0046368c538409586fa104404d809498171c34a8a86c9084223d4a5642538e2e094a3ebc6d1082a214238cc37b219514f60e980d884a714f4129813d081e142c5fa86cb0d9a4a5c3eb85c302e60b4438c8c0b083e0dec04d94ce98170b440b98bf518160c0c65994570f1253ea659c1732376533a38cc53d027a4a5c16886cd02e61b2c2e18253081e1e843d58719103242fc20f830911ea0d4c65950bf8d96170c3668173252e0b445fa8c0b1af2515a38cc13d0a7a4a5c1688bf5081e1c6420f88f506f63a2602380430d111c6629e813d0d96170c3668173252e0b443d0884d0f562fd41298c0b130a207ca2b893127c514f61298719217e04f429e840f0a1652c474450bf8e32094ca634e8986f6142ca2290d48f9f0d8c0b14719827a14f41298e89081e1c643e7892108be1c5c86a47cf8f420dec3d587cf217e43547be901b29521ca4a1754a984d61ca47c750d58d961b342f1816d010142fe1bd87e9059a54e420f825508a643549f8864f217d43565cf90d5083624aca948c8d279f122c5a550d595c229ac5548b8d16562e4c5cc952d19191f3e3d0837b0f561fa440f85330f9e1c347be86d102da0204166841f08a652bca9147cf86f61b2c3668e4702da028c04082772a711c6609e87a10a7a0dec6bc453d84a604f486a870d1efa47a450d8a290e5637bc5384253827a103c12989711a0a14f41bd82d9003205cc213453d84a614f43c0813d081e1c643eb870d29521e0447a87cf12424cc442584610bc602023ebc13d252e117c490471984a614f438c813d0f021f5c40b905b27ea47a4425870d279d1f5e129853d0e3204f43c08e89081e142c3f488210b2252fc386953111ea1f3c3eb884d0bc611d436482d1010219ac0d28420aa631c34a54d4a92a430df447c54bf97ea54c238cc2530f0204f4207871906f63c4c3e78984a8231c5c94b471984a604f468287810a7a25c420787190e1a1f5c2f186c9297e23d4210842705f2020422a81a52a42074ca0855218e1a4db462f9246a97f2614a56c37d2953008c538891712511f5e8f493cf1095) (ReplayFast.packedGroup 6 0x386a0a8c33724e20cdc58b83c3166e2cec45089290e1a207c23d877b09b2054459882a90f6e3e2c43f92f906be1f9433742a9843e091c1c792f92091054619b8b37167622843f48b17078624ac2458b2d08fa44346a6892915722a0423d86a902a221547fb41518786207c3bd833709b247bc6a987b7043e08f415482a31c660e3c6d089ff0852036c574811909c613843aa815088f70cdc23d87e910323a027fbcdcd20193f4636a8a3c9d031aa47408f8388362ee277cc3c316353a661e18b1c9d03106c5408ab9167a2cbc59d8b3910b22384494945f1cf7189c24e849b201911ee3f4847b28c533de0828cf68c5b259c4fc862c9c3744f420048ab837e22aa511c43706ca100250dc25d207522ae0da81328c5b15ec2be85d50c591e7e0ee8bd88ceb1bac9cd46718fca1b322a8c3cb160113663d3835288f7473423d8b25164638ec57f447b89b211ec5c344d99156542a23dc4951fa10cde04a87a908f621fc881833702da0dd48e1946d1cf6109219bc09508f6440c440887f02da0cdc98a943d252e1b4442085c30b8a533c212913508fa12841bd945c866f215419b943d09ae1c3494b44d7925a24a497588a12a5111ee26b80950f521e9c3cf87e908f6206433a83750aa2224403e85e70be647a426c90d08aa311441ba82fb141627ec25184a104ee54e43388551003519d650d88910bce17cc33a94b694370dd422c82fb083e11f4362ca71296d11ee26b80950f521e9c3cf881f08f622442f385f3147919d6365870d19651366740866688f70dd403f807b2682116417d8cef07ce27ec20f8425021211f447c847b0d8a19d4333447b94e211ec5cc44d7812a1e9c26c8a230fd21e7c40c84d69417114c17d841e89af2334a5b84d70836282c44885e70be6434a505c07f08a60c0417d841f1436533a26cce1b0e1a1364a578b9889b30fcc26c8a0a9c37025470d88910bce17cc3654e1b9446114c04a82fb13f601ec3d38e1b0dd619bc90d86669c37207c511809510aa1fa41488e1b14ce2b745c58b9917222ca45ca841b06c623844948c57187617f40e0930117a5386e04a82fb144621541f98a0b08a6377420d86cb0d9a02cc0b98e1b083e23d4344867f1b331a7468d4a23812a21541f98a230e1a32cc5cc8a0b94162caa538c41b1255288ea9a92c10daa1b2c2d28b9f08f6106c8bd93cf252254a250dc17306f64a721afd2f90d990cde5cc8b51176a2caa14ac01b2172505204ac13d052a0cdc3bd87b723de02545f2900b08c202042de91e92a3d02563bd8303221202548054337852a0cdc1af877d0efe29c4377871717e90d7e19b8295027a1edc10f853d16560d7c1238be5246224821afd4b7066f0cdc14a86ef083636643bf877d14361c3420e4337852a04f43db853d043e106c19b823d048e2f9448c892108521184040835f1446366663f8bf486bf54b42dc874521790cde14a813d0f6e14f420d88cd103e2a4c6cc824104162f9448c892112a611841af80810c6a17d42da8e1b066d36663db853d049a0c0c605c6ef1241286e5148def14350cde1bd8427066e05cc00c49fb86fa366229ed20104962f9214ac13d052a1dec74c8c0b23de29c494489fb0a7a50940ea936c9d331dec1bd91c705b23be42de85c3109a090404088d502da509438c4c0b852a1dec7c189fb2a2a1b0c2e2853d284a0754924919b00323a64011453d93f654542e286c90d8616f438c853d18153e0e09e82951fee1dec8f792892a3e48cc2de85c305b20904426929701022354a128f82a5130df40ba953b17ea1b4c88494250b7a170c040947d002d48ce09e91ef013a026c46a884d05a251c28f7c5c50a12212c30e95149df3471c16c821d0b86213419988d4852b0a545cc91ef0efa1dfc5388b8d17261db4a1d8b971a4a3be436a85a523d147be1f98a0b165604f43f487b704922c545c98b8d172e22643b6943b14d62b8469289dd1df220cc81987c5032617449444a0b97262e345cb88990eda50ec5358ae10fd234944ee91451df220cc0c985d11d8e26ec87b8bd288f72e345c9876d28762e5c69291f91df10a5614a8a0b09b20dd423d4a0b89b20a5409e87b70836386c5054cf7a5f219ba505c24904860dd4a9d824b083633dc36686cb02da02042dc8a0b143650245144cf786ea54ec36a91ef0d8e0dd440f940d121610a420f82dd297e026a14ac29509b223dc23dc41b083a386ca9d441d8efe1df44799232852b106c26c8e1b08f6206409e93f30f6e091c1518295083a2976a1e86cc883b0df41bd88f5119a05b40b9841d01020cdc52e85b919ee006aa96c6cd0d9605b42dc8080a7e711ec466813d2a8254b410f823d05460a54aa38427083e0cdc0ba816d02e610a40408a232a7e4fca511ce331445551e47c953b2a8e552636686d30bca46da52ec09d14b954fe2dc953eaa8f05b404082dd013616e4aa2d43d0d95550e5c88dbf1729550623d813d048e1edaa9fcdcf0d954fce9298a690b7e33da8fcc6d523f111ee20d84d708f623dc9f984d92a7705d45fa90fb28794fce3bf877d0ec6286c8ec8a0a88f711ec26cc70d295d11ee26b813d08f605cc3db8a930c420dec21344d78836386a23dd52d0fd204f440f953b049a0dec549841f084e066c23d8081049a082c549881f119a4fcc00c833709b2135ca9ed43d291954ee549841b119a))) (q (q (ReplayFast.packedGroup 6 0x52326e4cb95169e372459e548d8d3652343ab858908f646bc3664e9b91ea3a6ca3d52338eca45ec62790d715b248cc5a6553b95d22bac6448afa93f702544fd8b471e162e024fdc765012a207440d895506a60dd434d89fb2aa250c453891c3238a33bc23e83e72a763284aa9c16d02115546122823b287a54b45fa94faa8631bb431a8756a07f2dac86b8b6c93f74d044fd8bf5291a1b3494b8c2529f6070c22c8245207e1e24a1887d693f70dd437886ed287a470c12282d113f64fa2aa7cd290daa19a2aa6c6a523b935967b58d6512b1552e28a864b11e20dcc1b88958aa8f0dec2125541865a1082a9fc2c9083d54e69338688aa6b4c5425084e69edf3dbc478551f803a0422a85c3e3048a0ab2a82c98321ed50564b59414a9df10ac1e984be9b6706346d954cb90ea1e641778908a70711049c154bf8c1217fc710549fa33e23ac8d553839a52123c7f88091031a4e0a6aec65d0caa03ac6ae547d83d250e2a36c459048a0dd41d0545f96821a345a1545da9f230e2a0ac04d0afd44e61f49138a7fb1e1c2e28a96a7e72cdc6448b48a4ff0df4a9d927f002d4f663a5867ea7a7440448e472d82ea0df4a9d8c87084e1cb416b80169e271e241bd8f12a77b0df4a9d5379a01228ce2468a32a5f34be494b53418f0e1714a5f533b875a23c2960c0ab015a130a7f6c0171fd94a762fd87c2a5134a2499893d8a523440449050718dc641c2944c421083e05b48da4faf9f5e24ac188831b050d4426884892aa4672b5c72291e317b644247638bd7193627145d6834d243706d4261520d84ba22dc49751ef8bbe1e5a8f4c25f0515473604081f12a7946d61688080a33721543cc4093888a024c4854e4590e6391497d517b807e00f43e351098eca2b5c49381c1125e1f0c01e9108a27b22dc7574f858b7a17d21a1c3431f0944d622491b4a213181c80650d386a6369e35093fc86a71fa42858da706a5434617b920c9467478c51950bd8a8641fe0868680a07715243e34ff78a3a21cc3cb4f7f9b122cd2778c6031e853a068fe8ef11a5e35846b88ad718720bbc2ed819321b139ee0e18cff832e07d25e1c69b0ead1d564948d710c0e35b478a88611872070418d90d9175a03ac8008fbd1b211be66cf8b0a866f4dbc577869316a50546597868d166103861ee83df15c902560a88cff066e054426c8b5101c21dec43e80950f6e2cfc10f8d530553350459540e1866e2e5c5c68151172622643b680e117860aa442a8c830df61d5451e42a9981610a488086f90551303e07e866e85532cfc1b5871705521b32070c33701c220645b08b8d17261db45cb8b51155229ac57087e916563fa46df8bd30a8a151c5e18b3f1a823cac1b2842b03f20e3401880c112b62eb42498de09787054404a8c830df605b4a8e40e1866e2e5c5c68b9311322d443f48b15069203846078337172e2e3444c8b51162a0d2473d8b3f103e159c3b68aa915c205443f48c0b085244042e690f1277a36fc7a685fb0c56120c5e14e7b866e2e5c3f48c0f0129038619b8b51172e2c541a483dd103e159c5c68b930eda22645548a6b15c205443f48b2b21e2238c6df8bd30bb217ec42a885d012a302c59f84291e560d9483f907309f20e34241862b01c22dba6a9ce7b1efd0cde26c81511aa621f43bd87b7066e3a0411e8247258a2f9480585bd0102066c5f2951c9d0313640a88d5310fa1dec3db833713ae3a027bfc24b17ca402a740c87d181610a4a778e7b860621f43bd8243220216f49624e1b966236245a14de186d6364c51c81b701862ec2267c41b099d354e20d833702a2133c67fc95319fd34f65dc8b3a899f2ee426747558b4a20c219bc151012a320c37d816d10fa0cda248cb0f1b3e2e1a19bc41b1a7a24a2154c1571bc105460a88b99066e2cfc26c950509221d543bd82a904920f8c3db835f10fe440c99d92ab0b8a069ca4f42a99656512c1544755aa0a2e645cb8b8d172650ec44c876d26f209241f188310b4a277469284290daa527c1d44491866e054459f836b17322e5c5c68aa914d62b8440f8b1507962fc4249849120da1d544518e49237241cc5b78cf78dc61b8469d4755971a097c1e58b3f06d61fa41db87c90a86043423dc7170d361a021afc2490ef6438c3db415182a20cdc26c87e908f6159c40c875506bd30f607f83a88eab1d5461e8b8b1eda2e5261ecbb929ae182c493889706d63ff461e885522062204483817f19ee354c45088a9161a2d9c1e586e1221a3d726a9cb1129062e2261ec36b0ef647bc3db884d1096386c125824305723da42de84290812026c040815706f203e406c83a3021a0ef479d435f966e2cec580855111424764476835e8eab106c7c18671966e2c04a048b3888f7054419b84d90fd21aa440f824908f61dec3db88550eaa19c45c594cb172919c61248f8b0ef61edc43f8855120e47ec36a8bb929ae3e74386867125551d565408ab9165e2cdc59d88a111c224ac73d892888f71aa47c18b39167a2cec42c8b37165e2ae4521841b1a4a277481093d311c635c4a578a711a9a1b8c17590d882a30cdc3f481510ace206423d458d8d121634341447ba93a49c478e905706bf2a0455c8b37160222848ec825f1a9a4434494876f0f92181c61e42a9a2b630ac42a8bfa82a311ec19b815124e21dec24a892b1f963dfc21b915b10aa) (ReplayFast.packedGroup 6 0x11dc9f6914708361aa46058b8710ae36d2605c09510361a9c605881d08ee451c20d80530e5a535c42b8b4b196e362431a93111671302e3f480951036159c23b93ed228e106c3548c0b10aa325c5c38db597d2238449485d50bfa18ac41889f313d63d0a64bc85508ee535c8a34c0b98161cb223bcfb11f5210a42c2872d012a206c35486a708ee21545e08be3292e535c64b4477812a206c3538fb11f5210a49f185850e5a1aa409e8c172622369c23b8c9795a22a645a48b2316ce36d459b83d306ca0e340758d89125a326c64b447794f6150c23b4fb19f524f8c2c2872d012a206c5c48b270eca0d4c3538fb112262f045f181ef16761d6c386950e9f632d342148c1726222cec24283652a1e100c3868fb09f534f8c2c2872d28a2501c0f7892110aa50c4a6b8b49164636d459b83d308560d941c680db1f5206aaa6bc09510361a9c40e80532919525e0808da8a91b22843f488e10c4632de3f4876511420d4c65b5485977233745964df9885637e2a28c6a915b22a845a68b2707a6501c0bf94311676121421583651b12543c64d8403192e1c340ab8c6516d550c603d9410a80f2f0449053e38dde1cb22c2c72d0b0a119c1bf46fb87c6119c37a8be50df60914a4253ab8d4e0f9c07f81ef1d59305e31a8f848ceb2484a2680ff178116163968095103620743f486ef147a1c5c366858508ea305c88493ec8b0b19d46d3858525f3433423d4c178d361c5c74d86ef0d9a28f423a8c1725f2442634d87171d361bbc3668a3d268216f48809291110a2f043f2816b074e08ec82c4c1797122d3488485bd22024a4442a88850f321f9460b52f9883616948e793cf14e1451e5c48b4d221335245c74c11952e4be2396c0950e5a2e145c6876517322e5c88287e9182221a45358ae10d524424595822f1212241c22483830bb6451c7f85109812a206c38b872d17322e145c68b97220a1d943f48c1110d22aa45358ae1103a0e049d584b922122dbc7fb8909120e0bbc3718de72a9634ea9d5c09510361c5c3968b8517322e5c434881d16a225548fd93e3167e3774a185223870e1e6a643cda3171527ee34f938f13f6149ca3d49fba71e55349d591968e5b1cb404a881d1036321c4fd50d381be032a643cb7d1702228464389289d033a045b24c878d361c5c5c18b7d1702228454a8acd14ae09ec3f486a9190e2c848698af307b2451449581c106c63534707900d244637345b288550dd6319409e90170cd1488e450892b03820f641b18eb11a9a368480682331b9a269c4378ec6a1a72c8434d8a95159a1aa41f481f300a605540a9949101b6046c1b1838d085224ac6a6910d08fa403427085f706ae42e2643c7172212321a740c69115e5321e5be8b81114224ac23e8c8729b20f8c38b84512aa232849de95530751321e49581c108fa0f8c34d8a95159a1aa40f9805302a6536408d8d4d08a2328480690d30bee42e2396c9fb012a206c40e8c8717122e2c43492230e2e3a045918b8b1712241c8ad89290c9e24b436a8b37112e480c23e872c9d031c5c5c58b892212241c494864f125a1b5423e8a3d08ea3a0290bc6230eb1442690b9108a4472e2c5c4886914b62a6456887e90d52241c4848dcd244622a44939407201a498c59152238326238c470892b05d642142eb9222a80f0f8c5c58b8910d2242421489070daa1fa46e6869b0e1a2a6456886a9083622a4612900d147a1b340d681bf036a16f4924910916ce434c57a8691079a443409788ed0ca61e5a869c35703e6014c0aa84e1094250e2643cc8721a652329c1c26b26f9434e6438b9513f6025440d881d14f639c42a1860721a64e0c5944a0380da1b9e50186e6a7072b7455286a908f6043471b826728a1434e3868b9511420f8c5dc8b3d2aa23152643c0951036434c64352178a62369a884c6a10dd63a6c90b8da72aa253d2869c76521a5321e04a881b190e1d941a98929295e24b423e8e81912e4d04a6b872d9e261cb4a7d4c87a07e435c5508a6315b21d944fd8095103620743f486a91d0239145c7835315ae442445a8927190e2c9c8069263837e38da643d0d70eca225c45a89270e1a2a8456c86a90d363a6c9a0900d035a06fc46f9263190e3b261e68af8990f1a6c1f181f300a633a40aa811929c23b2411d93831676501c93e8c8704aa525a9c1cc1b0b865492931c1bf14c62b642b3827b24c62be434888ab025e532c02880e720a5498e34d83e303e6014c67481550232538479d83b91d9208ec59d82551c1b0b6410e49fb92aa025440d881d13f6383438693e324c64e0c6d18b80a707191413d86a9270652366d18b94a707435c56c8a6315422d3459383d3125222d445b8e4520122f6c9c153e38d421bac33a8da90cce04142c781c89c1b1bac9f18da693f71c5c04a89fb1c1a498e5c48b7d17162c8c5db8b489c1b27ec04a8e0d14ae2b3454a8b83168e2c84919c3d309164022706c9fb207e1fa404a881b24c6255440e827b0d521a6c3ab858908f62e7c08684d724662d3c7068b28a4c71b543b286a922f6498c5ca8add114229ec738892b29f224a2931d0d724c527ee4aa8095103620744fd8b8916fa2e2c6e086d5291a50c65fa83750d365544366943102da470c9f449fb92aa025440d89fb2aae2e0c5a395551669555e4fd8955012a206c6e490d716762d34aaacc890daa)) (q (ReplayFast.packedGroup 6 0x23f400a8a5d09b2141c20e88f91c86206496c925501ae3a4a283c0a1013e234220eca5d1c86206400a84d9083a4b6428344d994ba00543f484d911fa2e545c58b9111321db44a187c30a861a24a14874b0d3a433436644d9802a23f47218819002a250c4a58cfd1b3236040e68e4309b2297449986cc9b03390c40c801519fa366406b88f892671b54a4640d781ae1bc43a58e2f285202cc36940d78d961b340598d8101ae24cca144d999c86297420e85078a0e21143444cfd802a254449cc0a112712a2e4ce81de94bb005447e801514ba231c721877b1b32207ca6b934094bb0054721877b1b32207ca6b84d919fa2a2c52e872f10fe22044a891cc99fb136404f8fb11102530a545c0151c861dec6cc881f29ae136454588f514ba21543d4910311021bc43669439032e066ca9e83a712a233f252ec77b0f6e212c4268fb10b7a171417b945d14b92a2e00a8e430ef6366426c89431296254423e9089235e215437894f5240623e4366836101ae3b9c54554f5a9662cec5808b17165a11047a654d7918a170c97c9544a99b1d2c6574d999c8620643bd84d9002a525ca1e9203184a15946cc54c3a87a4adc3654d99a87a23f451e868928524adc6cc88f8908b034c42286d30bca1b3296cc61d25b14d0626c877b2682163447c90b90396047402186d3041e20ec3db5497848e3e2a338c671166e2cec44c8b38a91b241c42a87b7049251da7d8c77b1f615176a5194c301350d7e1f1835e9def1db477b54599572379a97cc5c3152d46be88190889b6b23f46da89469c87005447e8e43103600544a389431b6b0cd46da858d18264b6485c4e43a35e2e2c5c18765002a25445a78b3d10362e2c3f488fd0d3650a43418543021a1f0c44b894b08fa0dac7214fd1a5f248ac2d28fd0a35f005447e91aea8a3295c5668b81166a408c5a351af802a25448d75431838e07440a951af9036005434d858d285216248d786d527ff50c49ff51af8d9a46bc3ac5431920e242c934886908622d32373c6e7069550469388c3aa80b063c32b540187c608ec1d4536b87c64daa9f1c3e307454ede25384a924a54bfe1ac84e0a5f3242472d883111324a5e59d91fb169920f647e85571079482e47e92a0a28f50e43344295802e0a52884c4ad277a0262849c6cd0cde0734a1c50898ef650947d8c84d1ed21eda608c5c318213ea647e8e909f2710c48fd840110aa3ffa7c2c0190036283a70cc36320950ebe3e383af11e1371e5a391fb166936d639581d1039a1b4c6c0c8fd0b1a500267fc4ab1e26026a67ed4b329f9313e00b801b189d28ae3c385c51455313e51c8a68982f23d41d14bc791ea03fca264a738e562f2a51cc9ff191229ca3aac11900851cb6214890b24a516162148457071a0d9459f4477914a24bc18788e286a721ac69d9001071e3dac3ca8658812b038c5e340158e5a3ea404a8477170a2e345cb881b0ace1fa400a8b9310ae22645f488e10baa33f46df401588ee02545c28b8d0eca2aa4570872d10361fa43aa8855178205fc51c8b2b06a6369c5b7858506d2005251cc72d012a206c23b8b85171a1d9440e835322111d5667f8b9716a22e34377813d182e4a445958fe91b4e2dbc5c28aa914d62b843f481210eaa2cfc1b2842b1f264bfca2c80e30b0a21ac5eb899d1a8a28e4605c1b103bd11de3968095103611dc5be8b8111422a5456687e90d52302c5bf89291ae251745e94c0b9816313c7d48b46989f1bbc5be8b811142362459a8cff110a31fc94b4c0b97022df437788a118162d1c6c48b350eaa2214a0847558dde04f460b93128dcf279c4e2459591de3e422c2c7650b09164e5f1891c8b0b309c5e3879688ef02543f486a90b2a21542c98a99171211dc9f6841b170e1e5c47088e3239e360c49585d5050a42147a189b3184111de3f485850b2611dc5c4809510361cb42ca8bc102fe2c8c57a8a5b15322b4442a89030d521b9c5b386a11b52405c38b8c648dcf0f6407486910dce23ac476920a8dcf2f143cb822f0dcd164e3f480951036159c396858508ee165437788550b26106c7c287550836313a3aac7e908363e143b287551b6a4edc2c890170cd5313e627806925f6238453d8cfd8bf632de31584ef1b0227ca2c9c09510361cb42c284770b2a21545e0817f0b26159c3f48cfd189f22846278c2725f6426c4708a7b045e175465b4cfd8eca240c3f486a915b2298c5508af906a6309c97d8da7045e2dac34886e78a3a2f1c03686e717cd164e5938fcb147e2ad42b387e919fa2c743508da70b26523267ec7650f324bec47188e114f614741748cb78bf642422cac4770b0a1cb404a881b0fd204f42ca93ed08364f8c67e8b89196e2e1a6dad0470ea933f620d8da71f0a24842148db512a633f26dac7550836313c84d917b14f639c46da83d90066430c6e38cd70a2a193c70c8a708eab106c3aa8b6a9f0b2c9c65b8b248eab2b645318aa115f22e3c1ec87549b8f2d0c6a48b689b6b2bac6a48af699ff1bbc7d48cfe8b2b4f8c09e84770e5a025440d8db5280a16f47c28dc70da216242ca88f3219a1a127d4c953211136d604a881b27c611dc67fc13d2682305c38b869b299a1b3467f87590b124be26b3c32b042609e265bd1cf1b0616946b34c9782ea027223bc09510361cb423b8c0b92a607cc353909288ef1fa404a881b0ace) (ReplayFast.packedGroup 6 0x57be2dc86d0a1f743ec21355ed86520c943ef55eb96de2e5c5c98b851a7e2d82af4c32b065e1f7aae7d5cf16d5575e8fe95d6abcf2d7444d8b5aabcb3e645c24e7580fa39d2af1c2cd08495786ae68cbb18261f7a93fd54124fd577e19a88d2abbb226c8e755db808a011c3f155d98036006474455d79f3e2d6aaeac3631641574e3f187dd0666234a9bad3751a2957462aa92ccab9f226c5b455cd8fc6452c3ee55cb8c3218543ee55c98fbe18743f155c78a664c42ae2c60f0ebd570e5cb8e2317095706ad88afaa96b56aca5a55bf8eda20caadec1370eb152d6a5a8b48ab771df43bf809aaa132c8ca848b86ab7323d447982d71ced09461828250aa5b2fd416982c92a5a026aadbcb35166e2cfc59d90d7167954d61aa9534ab6b1dec168910310a156cead687af0bce0202ad8caf515f2435c5795577aaee2d22ad7c8df098156b63da83050f5d56ae20d8cdcab1b56345ca558bab162e02ad4c4a5128d569e5cb8869170949e65918b2b165249e459055a580fa01ec44a55a394be2a7456a8bd8ab43295c54a8acd17b1567e2f98890ab3b2ca41b18b2915f60f061e08da08fdf2e2c5c187650fdd48be3bf922eaa83550421244cb8d0619fc08c8553099648bc77d47ef8fde30a2324c649071949be369926f0d99566e23e8c38ab33167c2819250ab2f53f45934d4b877e352aacac2470f61564e33f80b30d9556462f88540ab1f11f415c91d2ab1b2d3c5c88b13113239baac5cb7d168e2c2c5bf8d978fee365aac4c36f12bd094e67f8019285a094a81fd03f16cd48fe42a923eab0f01f403d8890ab0b0dd48e191c50746092c07f80808a7b1dec43e853d2b071edc09e87b0a1f743ec16e5581890e0d04261557f92d234ec027822905191cc639884ad128d45061a088e2a21312b41294cff99fe0df40ba914084a705cc38c809f0e6244242e2825299ff231c16b8cff0f0e1714429557d8a861662abdc92d125211f444b8f12aaf313ac19384e4a07f40fc5b75577a96a2d1aabac249238255ce15b82b3064a09e2ab8c3a104964ec2ab7cff51cd955b64788d392a4955ae2ef83ceaad32d1c8128af2a4af129c92b4a25802e006c00c8a24a3eb47d43cb556791322da2ab2c359048e4792ab1c6a703d21d6aab0c5330101557e30585fd11c90f3e69d897312b22694071838d07220f3c119550b8906364a9ccc86d045e309a8dcd06d23714cd63468e2c881b21f420651df8d26477a708c8111c214bf647f92fc9db7119476d4bdd86f62f7292cc3e72731491631c93349f8b23f492c4f479f8a3d1a539c8bf14e61e045f78cc51a2f23f44a18735248a0cb442994250bce32ec95d87e694ff254c53f8d1718c10d4e4368352a0d31a4c8345055a32a4152a7bc36b29ed43a605790e899672494659527f82ea49fa2a5c03f0a9539ce8ca8e7295074654541493f8e9624fa23bc7eb08ed51665219458a5af02b496b512b805644aa207c561081d53061bd94c0a86b072ca1a539591fe4e5297ed0b925f94d360d3934ca5e701fc9794edb80f63b6a5eec2d917b948363f68ad6a1eb0dd487a4f7187023dc2131c77104c51fc63f8920ca88b01fca22542f86f650ba9d1c02127454a36400928ca59b008496644d18032134267fc8c719fd52e61ac950aa8ef1eeca3b42098ee20822a52c36529494ace34a94b8980b30149014f1991fa3c625d9c8ff17654aa63bc92a8a00723ec9594c4191fe3102776c3d72005134e2698eeca24b254489247ab87e61eaa721c77f1c853bc62e78ef0a7771c849dd52b981464ae27a1c5cf1e85472e33291ca9ec7254c7b152b586ea4ad28c2c501230946c618391b0a3cb0fa48f2555d815602b42624fbb90fa3eea131c8a504c61f12aadc8a3175922be45782671919556605e94ecaaa31dec43e87af2aa21ec23d9c9130f664402aabc5e7111d55568e08249056e0acc1ab8278a383090c8e055538486307aaa8d4672a97536c7b48850aa8b24e44a5493f8e9a168c2d084ff127d40fe81f8b648213033c0cc8108aa7b1fc48fe552586c223bc60083a29b33366459d54fd9642215c59254f996422bfc7378b18a9eb0c1497083a101a204226f0c47f1bc15276a4e8b96a9b30cc413c54d7972a22845cc54cd970222845c254c981425322a61c5f311293b963bf8ee4a91b53645c25477883622645c954478032511aa2ec75728871834a14c5e10c6d48e61bb9238a6ab538455353418a362d8217fc2fd05fe0e9a96ac5bd0dda1b2a7c2c0171f0947be1058044a39b007c08f51af892a2cc285fd3f7170939a61b58f228deb1bd47344fd586061eda7d8ca3d299a3c4636592d50da53a461238308812b03ac04a4e43911209043db4db584961eda6cccb89169a2a3c5884d81990624843db830308e133f64c189a099b72d3456d8b46985b0f245a54a5d8336020206bc0d7002a1bbc4a68e6892673f547fa4845897e130418681af185920f62ed91ee8b1b2c843b28b2289b311fc923441d969a10ac59340d794ba035ca06801501ae207c7218a5d083a23f426c441d883a035c40f8a5d002a19c42c689511b691636a3b86d50d9a055ca1092711e22100a20ec01511fa00547218a5d01ae207c20e84d98d3620f42c68e9b108a42fa20ec7e90ce223f4748847d083a2c945918b2728862bfa20ec36528ee4d5466d40d7802a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f6447e8e9317964be4a10d26b18261864a378c4d0da61a7486647318e3612b40b995490e614f66499871b12a225349ec88fd177e590492995d90e3623f4b2081752d06150c63753d9929a2e545c8813d16da25445a789330e3623ec9ec8b3d177e2ecc877815716be494c0e58171189a4ddc69f8b831dca11fca4a53d9929a24cc5df817302ea494c9dec56318dd40661a4825b2032130a660c8f119820eca8fcd59d16d924ce38d89331fa33a4c19a8bca9f4b216438d8d2523f23bda725c8fb1196250a5dfc8fd0e361b345df93d8926725344a88e4b1f4a24cc9378fd126af297c56a9672a4df2ceca7493569fa32164803876d1fa1400e5278ac520462cc2499cfa511fa027c051871b027a1aa45d99003081e11f4937960302ae32bc626868b0d3a24cc9978a3726ae4ef456a8b3925be2d2a9abc71b16764d5c5a653bd90b22774b0893a922a659542189660a753508458b4fa597222cf45a78b9506d611fc1e493a917161fcc7d253a9969e2cf423f8b91027a2db447e809f01461c6c5d9840f16be49bcb018157189a34fca4a8b8322a71de49d44e4b91fa04f44a68951013e1c6c25595f3277a3ea444b8c6f0a865a0c8a98b6914be2a7456a8b8f16962e1c3f987c30ec623b4725876f0ee2478c7188de3164a1104694956b1769454e4a8894d0e3657cc04f84ab277a31bc2a196831f52225c47e915317121db43e18b9d2c1e56ec6f18b4d027a2dac47e871b164e11041b1816315f24efe34e84caa2a71c6c04f84ab277a31bc2a193bf12a2253438d95f3013e12ac9de8c6f0a865a0ca84837522a55a0e5c88b8b277e2e52637c8fd0e3631bc62651538e3634944ee86d50852454ab40ca4f158a2cc45a1902316d53cf679e80ecacff2db45b48d2516d5576696c89391f5145e608d9178a5f307440e68bbf189949ae00b95d885b7170c47992f910a649ac00e82da99ef41b467b91b8925f2294497567d86d63e4ab3dc21304e559e623f92c0991f2e446478b94acef0f0c593544980365122b3ac161080d537e3c28aa692672cc4a6f8932ace72d2c8118b38ace3036ca2642dd85ee0b72b37c2492cdb0f9c1d049cf939e269ab35c34710ba238a497c267125d59a642e834511c544be8978400accf0dac79a566588fe2ce2b31d65516715986b2b8b4aacbf202c4068b04acbb087cb2dc0db22c5594684f96511701427e406909eacb358745c0880516b9594e00f9652a6af0dac21893569267293c5628b6d16622da45a1843106d60f24049890910ca219c201893307693e966df83b50a863e92b0ec7ff2c39595e5a08d3f168d59565978d3f1669594e2a992da87ff268c11842e1885a12fc17083feac874b048358bd7085a12fab00c42d17ad490e1a49242a893005c00c9448aa4f10a47a64a1992be286223cc4e309d24c549998307034211e2a68d1b109cd41ce4918b469b53205cb004da796ba34d45c04c1d923a307448c4c65ac1e2d644058b88977f590c369472b84de014c15846f5956a41e4558413d8e361cac63286a1027a033c6d44177a5f6594a09ec13d0e36319439590730dea1bac5df920302ee369c28594d11f1e0064023917f2a4d53460e58c8082ef027c463817701361e24a685653a8a22e0ab28c8071621593e589886916210fbe1f784e0a5e346c4978564d970633245c5526b8142170c9354177813e33fc0bb54d180fa01ec66588950b8a5342994c8192651592e1e183cd15cd04f639586eb0e361a8463290730dea1b2c4458da71c8e04f405086330c2a1d5c3ac85a112a2065c0fa81411b51369e6d3872aac930de41d1564797222e5477b8b8aac8b091c15756438c2a141493756418a0e07344a54e2b87d238aaa96c4ab2a7d454ea969152ac7f0bd4270563d9c662ca2b1dc7792429350e44c876d1a8558e6183888eac6f4a4488092f0ac6b1e143ef563397221d9c5c156318aaa1422b17cb270ffe2c82b16cb25164e58ae4ee8b28ac53129c4638948ac4f42e4640562584963e2ab11cdc116ad588642a90f2a00f2e248038b369823253c688472b8e56304437586cb016623f495950778d4641dab07c7f30ff22d72a4ad60f16514fd63bf82410f614bf6641808112420c0c3d8514782060ea2849c3e725d9401e52d8ad11692408c5c54c1d9cd6401a008c0111239304660e8c110e56451c3758cd30f0223ec5df86cd21260734b0a95e0a28f30743958cd31822301447d93f50dd65254632869503a2451a608c8bf0f021cacaf98c1117f24bf2877c72b11f643baa16cb83165244dc5894c1d8e5623eca4a8c652566034c0e585630ac230740239603285a3ea2b0fc7792b96391c3d795872b6558764058b56ac372e543ff8b82ac333c7c1c65617972a2c4c6c38b4eac2b1e9c09e4dc7a8465854a198e5b182a371ab0acb951722473c5c146f5929a1bd2b09c3cb16155846b078bb522b62cb2b07cb3d1b262d3ab06c37b06b9582e229835509c1389e0f38e26ac1320144038b04ac0f09bc7995605a62a107ab01cf110b9249bc03e9266ac0309bc3f0554586ea33bc22c82f7084943be46495449b5b36b487755ff8ef64af226cc4d925851e8e82d87a310a557f6253931ca343230c8d055fbab961414ae64e5d9cba2a9aafcc51b1dd557de4618852abeb329459d55f38956400aaf8c48b169d186e30d861f0fb9) (ReplayFast.packedGroup 6 0x5434f8fa902f20fa402988cd18ee0d5c19882ad297208ec04080430a4a16ec2a98f110a1131de85c84b70aae11441ba842505a20b6404080430a4a31da466c4a72172155c884462f99be1a7c2d08117103227ec08d811907d2014c44590ef008618bc11d8ef51daa11d49c190b9119a1ccc94548cd919a46b2884c7331af943be34f8fa913f6045c2d080151032014c01085531e223e942cd85252666020412294b9083209e27d4c3e901fe07b47564fa59dea14242f0860d0b953c462a9811b0d3e014c47988f70a06594c2cd8611197652e431a93b099bf046c08c869f07d2014c66f862f0aa6166c31a869f07d2341c75681ed1e01341e1f480ff026e3ec2317d47b008608ec9c190b90aae166c31793330741337e08d8119022e1a7c1f4805319be04dc0f68d0721723c04292804304764e0a683c0a31a0e0084292827929720202683d47b25ed337e4fd85a110323b5408d869f07d2014c75680ff1f621494a70823b270642e438f8cde802b010400a4cdf8c6a166c68387588cf308ec1bb846727d1168608d869f0b423c4433c8557217119e634f8f110cf20d5c8f2823b0232154c33d8e888b43045c34f83e900a6040c07f813719be53842d085530b3d337e010823b2382337c00c855724a11686a708525266602041ac8fa4822f1a7c1f48053102e4ebc7d481172172156478885a10b3e040ca7086130a52566465f4117902e0fa402993af0d3e045c0e881e701323ab42aa80ff0b42167c2f48fb1a6664bfc0404fa984de0d5c15a4fa59f2609e415a4f938146027c1ab82b519761382788c3e900a63ab42d0859f03da17a4780d333272e020233cc1f307d2014c0a586791d593b461ec836924593a4e8fe82271e2a1d9c6978d61107a0e0c22488f112e63d9c7f84e538ef2204c3d74e25923217b43b04e23817e063c5e44d6b8c722dea6adc703220133fe341811b24d5325e1ba83a3238a04141828080802707e418782e904d2004c1a54c4d843223dc768884d0bce214a602cb3322b62c7a499c21511ea23dcae487df118620ec80d801881ab35f434287330e6a035402190b9118e3b42421c8c5117e159238dc77b22061edc1258243258a179404042e18ef23a7a16dc1b303620ed2103d5e5291905c65b79341170904f63bd90f2808305c438d8041040e028c462813d05b6250a129c301060e139a103c17100821c6c71282068473092c3d842078e3623f47498fd124d607440e68caf189a1b4c34d80b2808305c402085c3027a1c6c05188c505b61c6c7d8413d8b86231438d8c1b28e21b4c9fe8c96823b006ca2340d7868e0bc44714041929a25440b88253040e01049378b9480831c6c4a8894d04a6035c1708f110b8a043409e8b4f165a2d241b5811d2172231c7d4847d19760c9ca418b03076a0ef45cf932f056a0abc08c823b0081047647e871b039604743668e890daa34dc6e08b191dca2d1a09ec2e1021a0f246b7813d12a2253412982e1021a24cc80183c911fa290c55c8b370fe608e41b0836306da442c8f1884307724a3c12f94eb220a2614a28484391da11f41d68d6b1f5108e61e4871b1e22171408688fd076a0edc23e825504be3ea458088c71086211c96192b70236072c08e8ae90d9a3a246ab874b047251ec58b4933879235bc59e42e191fa1c6c6578c4d0d361d2c9018564840f05c44a8894d04a61c6c66988bf0f0211f41038b3b172a59f45a6420782e2254412982e10e36334c60292d5027a2ecc29c88bf12662cb455e8b43148e2d041b58cf720da260c103885510d242245a34207965a04f45a1871b19a6301423e88fb104652cc48386d50d9a055c0e6910f081232ec18582c3214245fc1038d7f22a62d1a499c78111f6394c170871b19a611f43c088bf1f2604f438d8bb305c2400c1e48cd3180a11f43c088fb12a2290c5408ab902a22cbc40583b3076a4a3c12a810d22fe32bc34e874b15d21b348f18d57021e443c58b942522a6215459a8d35293e4482170c71b1766334c602847d0f0223ec4a68951027a2d3c5b68b3d16be0f241b58e551ab60954086917f195e1a743a58afb0d9a043c0ab910f05c2509442a85430d1a2cf45528a6715ba2d3c2019495085e454c5c18d35251a448214ac81521e5094e67f825322120a52398c9bb058105c638d81710e6224cc96c8bca98df1b54915493382e224cc38d88fd1d264be4935473182e224cc38d873111fa3a4ca108bca977f2194433897282e34f64499895102e22e3c9ab8b8f027a2da45df88fd0e3605d40b9926b277a2e1c637861d0aba18542ab80471f5228f45ad847d0e961a0c711810d16fe38dc7728b2482e32efc4a893d912663c049d48b4d02e23e945a4417190b204f45a18b2d11fa1c6c5d990ef248e072c0b88c4d26ee595c77294b2a7532efc47e89510e364ea4b2095d924d54ea65df88fd12a2240c38d90ef24d64be40e581711f5232bc62688970e964ddc51e85a524de21644848dc708823b949d44f01977e23f44a893d912661c6c0ba817324d631bc30a8a3d0daa3c0438d88fd12662efc0b9926b02ea31bc30a8a3d0daa157402393d9120656745248d291dca2c9aacecc6f0c2a3a1c51e4a298036005c00c8a28aad72c0c1f08aeaaa9321648358e49113e4d6c472880b21d1442e437910aaa13240c524546fa1d238fa9ecc9330e36)) (q (ReplayFast.packedGroup 6 0x253436a80e918163e8c26044f58036005c00c872d13fe0dac48b936d00823cbc34392470792098431c8a392aca27b44ea803711e2195462786bb0d721d8cadd84f5194a16942e79249040a1d943b681591f0a28a416f887d25891cb634392470792098448b936d00823cbc31c827b2aca006c00c801713aa00dc1f9882906c60dbc1b6865701b6195439686bb0d72283c0c184f10a36464c4b08959132e26244b4815f01da01440ed81b7026520a600d8829122e4db40208f2f0c72559400c80170cae036c32a872d141e233e28d96008e5b006c95a8ff90492458c39683a690531a1c92388291a52494a414c91726da0104797863921f6240c48b936d07e61a1c92383c904c2010479786391472559400d8019002e27b44ea80371f22195447886b909ea1dc43b291310b9e57641e745118c7230ea130c0190036005c4148a69122e4db43438261095e4442130d5650d0e491c1e4891726da010479786390cae28e41f98511098212fc0c481b504c20d1c08e4261922e4db40208f2f0c72559432a8687248e0f2451c801b0032005c4f689d5006e233c1308d3b12e6264c7248ea31d9e13c48c948cf922e4db40208f2f0c72006c00c801713da27543018ea31332233c4b28517144914461f980190036005c4148a690a22559448b936d00823cbc31c8687248e19544148a390036006400b95d90a2e58064678a248a2310a448b936d05be2534731891c84c318e432a85110b9e1afc75180bd0376265c4ca895f175a464c13083b2abb3195c0c7865513da275401b89cb1a760d8c8c38be711e2081427a89589053245c9b680411e5e18e434392472aca006c00c801713da275401b91570caa478c644890712160bcc2ee8d3b12e6264c4f58ea309e2180c8c985b1105223c251cc91726da01047978687248e559400d8019002e27b44ea803708fa576492995e314ee18e436c812923c634a451c89070caa10a42218ff90bba328469d84870912055c72490ab0c064912af1c9172c4e4db2aecc91726da53ee23e911097c72f8c67450fba49256ec4784ea18036006400b8ff9256a43ec0bc807b08b63a82935c6dd0d7e174c48349178d0e491c245891693fb27f42ef8d3b0dca0bc462c49178032006c00b80471f1e24ac44b8023122e228447984dd2491416600d8019002e011c7c7915e9df71a7c7154e898d2a3bea343c11d0036006400b8687249223fc744891718ff31fc47f926a9d131a1c92488ff0036006400b93bb1d111a1e00d8019002e1a1c9b693bb11fa3a22343c8cf144a228449287bb101609ec00d8019002e27b44ea8da312561c3482c869d0d2a288453b83cd1d622ee44ff95d924a653ec86b910b1d1a3fe41b18e0f1b42451434355d98036005c00c849b079a202c4f689d5024a3fe453f83631b4203a40b18a0f045e10cc3b28a7b032620f486c48cf8032006c00b804721723e3c34d8681119e1c349dd8c412492368c01155bb91f61d8c00c801b002e011c7c7917f0fc628a440a8767141d442600c801b002e011c7c787e90ffe1fcc7c292490ef223ec3f14be397c64422acec47d230d56668c086ff060e4552770c6351dc1559600c80170036008c3458047217241649eb8efb0e1a492447e8da326d95586a058a289c131cf470455318032006c00b804721724f5c82c8efb24921c3447e936d2a2f368c08e54b380f60b4496e54a791e64a9e44092a6a92b23fc924947b91420472a38c6a31fb53ace37e8eb2a8db04147f34e559caa0dac59e544791fe19ec0e995cca843039c32b53e9885204a28e2c3771a364ddc8e252cba5961f8a9ecc8ef07b20e329dec8f511e60f8c97651a591ea04148d253af8b5622b44185383a36206a43c39382a75346c40d487870f6e4e0e2f785012a2e020266fc52f0cde46c43db48cd87c651b23c7cac900822b821c2c6390252241c32a82f3031e177469d896500da26244ef8a1327061e3c0768385119a337c478478f801602fc3c753838c7219542ee851b0a1a21dc46680ed017e02f447888292489233632a85dd17ce23344ac5357801602f492290ab2683180c2d8471b9bf63b946f18efb0a5e1c6c7ed4e5d885e5802553caa7019a397299fd53116a14be63b38b4a867b0cf42614fb7884a107c0e687268f573edc3d594a6a5ef455c96dc65925b32d7c28d8b82a5ab122c5a2526f969e1b645a1522d8e421d5a2a3c25f0a8e228c3e44df99652036c5a783d31bf22cf2008c6ff00214796483890b0ba6061498151c583a619fa887c6850cfe074c8874fa9a6223ea421051ad86f6578a890d4bb0101443e968811f0cd6007c383853a907f21ac41f5109923a221473150ef971a097c6b14fa986fa58327d2c5450a8e2eba788cc2711c602c4174827d29d53bd638f933e9dab0d8c6114ce99236246422f8e6299bf449c3b98876919b436c1b38df110ed1e7e25f84c1067a1e7a317d5652ac116860408c831cf104de47b8508822f03d409240438d3e010c0298ce880870fa4029869f022e168440c801513f6046408d8fa90c5e119c33c80430aa6337c74d92db199e0e844798137048a0a8c04084e10a4a23347d2859a99bf1a7c08b89fb1f5218bc08c86790086154c233811b00a6337c85c835712a644e266fc0a30c2209e42cd94b90a4a020263bc7211af918be66f862f119b046c08c81170b42) (ReplayFast.packedGroup 6 0x32841bc835d0b823bfaa3dc81507c64b84a24d4c327262252a12c3e325c2078c5e08f0129864e4e2f8866ea6eb241c5cc4bc780fa44045e3536d8bc2212a98ccb7b23e22dba0b3c1670da14be62b08508a57f4c5425184e6a56b07cc77d435383260d4a92fcb6f0db22dea929c25f1cbd49264a98c6109c9491e4038bad12ce2f5c50f88731c8a22e4483911f8bae38fa88bc9512bf9442639987350ab636a400b50fb85ea0d6a05bcb89016e2c42281c503004201fc2f892c4a16f0414040509386d6238447186271d9e4f0c88f8baca1234be45a3505998ea3cea7bccf790391082e10582729ff3040c7f6c6a319613f567dc88529fa30f9c02988190492424c8e095751a0623d41bc85292bb53e8e0208fa3109a212c95f807f25753e8e020887f11024aec95f8852865b0104196942510a621fc95d4f8f807600f46b14f8592520c7c4964f2f99d2320c382846112393b0e3bd887d12321ebc750c5ef1955388e46d84c498ff2474382897c94ef559c5b54a699272251430f8946945317c43334a25814612d24f6c51b15d927560828bc09053497c3e244f58cce19ac2f887e4824b0dd422e931923a504763d48c3c808f1c847e8403788da246a011cb5710ae2d6a00dcec316c9005e00b80190036011c27a8fed006e492408e936d11f6008c88481251f0a1de468a9375112e204c3438a691052491c6c3885522aa253437f8e630e06246c29c8fd4905304947c280190036005c3438a7f14d11a1e01b9249003604749b680170032011c01180411e5e3e3c8bf90b90d0e5122092c11d26da006400b801b00823cbc023803724923e3c8bf8a29217204949298d2f0d0f1b6441444d99ac234bc0c988571cde2274aa4412589ea3fb400c801b002e011c01b92491f1e04749b6917f1452008c42b876722121a1c3cc822b12463fe45f488fb13da27540929247069239bc71f8897113a17549c9856709b20e5484844d98032006c00b8047006e49247c7811d26da45fc020847d1d421362507c6e110ca241a4ffd10b17ad18b61c7838b031e0bcc85b411d823a00dc63f9248823b18b4514889b023918b644b803720b24922268c04b0c5900de27a8fed09de491c1ee87fb09a24db400c801b002e011c4f689d5006e42e412f848b26120ee48a788ed06de317c687892b0f8e1c340df88b7175a1a044ad85450d362892277c9ff0032006c00b84ef13ae29a24ffc4f51fda1fec268936d1c7628a2277ca0f0032006c00b89ff14ee559427a8fed0ff613449b689ed13aa00dc711892b125a326c45b83cb04be520c1dc8a1911da464c1d781bf09de259c32a8a0d1d131b643894e2389a24db4a8b8a0f0032006c00b89ff14ee559427a8fed0ff613449b689ed13aa00dc49381c120be388c1e5825f1b3e343c476876f12ce0edc4af8a0d0176455c3894e2389a2126c9b64a398dc234aa510c25f1a1d283e50784d126da13d47f687fb0036006400b89ed006e097c24d849d1a1e25fa507c4d126da51ec49549ff89ea3fb43fd84d126da006c00c801713da275401b83cb04be343c50788ed06c60dac1b7836d1b3e3fe44ff88b72a1a288451c895f12fe127408883b89473006c00b8019141e13d47f6825f0ff613449b688ed0f8e367c02390b90a8a2894a4a8c34941f13d47f687fb09a24db412f8d0f0796283c00d8019002e27b44ea803711e2520c88687710ede126c4bf8a3912bd343e66888b50c0e1f2251cc4f51fda097c1e583b7021e288434c9530941f283c268936d147252544944a3989ea3fb4268936d143323bc47587fb1b3e249ca414a0f8032006c00b8e8891771fec71d44d1a172006c00c801700823cbc268863910511a1e27a83cb1fd9134600d8019002e28e4507876509a2494c478892509ea3fb44ea80370d0e54f47f991050eca1fec1e5825f1b3e0dbc1b69117198e18242778a1911751a1e00d8019002e28e4507876500823cbc268925311e213d47f68ffb0ff655944f689d5006e088c34386d922ae3fdc32a85150f2a388c48644d18036006400b8a39141e1d942688d911ff1134600d8019002e13d47f68125248e313c42a84d11452365c08e4c4f929a45546ad891a9473313c00c801b002e28e453484f51fda25345f195610045313e0208f2f0036005c00c89ff147229a427a8fed2c4e29dc31c8a8f06d6491c478894f0ec61db46878a2910fa310c23492c49473559427a8fed0032006c00b962714ee0104797863913da275401b86d922ae04a44838655031e0bcc2ee8bd7147227fc1e5825f194a0fdc9e192450c061aea51cc0190036005cb138a7700823cbcab284f51fda1fec0949157031e1b6448382f313aa27b431c86550bba3b1c5088d3b13d6264c4b989db0f1a00dc1f98ea309e2464c2908c3b10ee151c2d8491791fa2612467c8150ef21f8a414cc8114ed1cb61138f6711e11a1eb138a7689eb006400d801709ea578c53b44f5922e4db400c801b002e010479784f50db229a44a686d50c721a1c7fc91a722aa2474514845d220227fc443836b1e6a283a343d5650d0e491c1e4891726da010479784f50db61b5c31c8a3904f6006c00c801713da27541b19187226225cc4d2872d071e19640fc88cf04651cb648b936d00823cbc27a86db0036006400b89d513da1b5c51c8687248e0f241b1913117ae267471b86d914d2))) (q (q (ReplayFast.packedGroup 6 0x2fdc99991010f56303a14cc01f0cf223fc19b868b201e1a140e98baf24a201546088781019a034c1bc870d1a4e0e9ca6e8299268e187c9a180172bbe0cbc21387ab17ee4404607cc0f0d225a045b64c0f925a2bf25fbc6350966142ca554aa791fe1a2c33c8685066e403c0e98aa7175f1de44098c10954f007419b86790d162a9c1828c97175e205c44785f10bda1662553cbf711fe1a2c33c8685019a0de400e900f03a62a9c5d78e6b111607d41d38913236238948804aa786f200741f88aa697ef007c00e88ff0d1619e4342900f03a60cdc60780551926204c64b8ced0be22fda676c0cd06f2516a64bc305049d324e608877924a1304630d95cc981f0de400e83e3013a2ebc445835d902a0d725d7c8ff0d1619e4342900f03a61e049b284dd04de29523d1d1c50f451bee3c088bf1faa45fa33cc55b066d134e69e8b96853b1bec5b84141808a4ccc2f685e72362026c021809d022e440cac88855147a050214bd19514ad050622893330b9a10a4021838104f6050401482971d1659644848add154a2e545af8b8316f24b6459e8d351f3e18e4a7388ed0ed21daca7582e305d2100420388e311d2056c0ae831f0c4e2eba14bc0db0d161e040f98759267a074c9b2867b023223fc38f85091a2905062148e8b00860504021868d12122d7a0a0c1411d1618e44848b7882832424607404587c6050407a804501320ddc99340458ac2050407a809b0086027408b91032b221e041f18297118219e44ea87e704da01142e0813707410a5e0a080f50136010c04e8117220656443c083e309a619e44ea87dd0fce09bc14e8297002e1a74a184c0fa5b62db24eac8f5074119e6182823b112a02642f3850889a7050407a809b0086027408b91032b221e041f1883b1186005c26988f50a120e8411d809889a71e041f184d3074204dca4044d38f020e6c47c42b38946107a150c8c1051f230c00b414187c6027408b8f010bce440c04d80432b220f8cb2483e3280205041d1417d8946005a0a0c6790131045e03e807b08ca03fc9e08894813b0f8c233828f022e02744418bc1110a07b45e380ff27620ea4a00837506f202640a0894f122206ac15084e1260e073425b817d0b8a57da150c35705460a8426981cb0295050627584e506ae0a8c150913309a502761f1828f0086119c04d8141129e0acc97093c10746305ca0095572b220de404e8679a6ee04da159c09b051e010c07f8c832b2203d433c80990282253c1f1811708ce0acc47f93770a12179c7d88d07028a1a1214bc26f052e389c00b42b381ea0f8c1598c55074246cca0b88f526ee13743308cba85670e6c74f4141851e05042338d950be60acc0d393c11cd50ace040835922710506147846707c60acc40a8e6b13aa0dd464985f31e0202041ac84eb09c605040f39417197652e24eac2b3102a0f8c233932b0741045e47b87830f0a045c66742b3851e0acc182824913aa223a159c46707c60ea407f8c930be602041ac82b7028213aa147c95308ce026c1f18c0f051e205463f89d505650a3e47f895308ce026c1f18c930be64d4c1d483a328023c0447b937703461f8c14784ea981f254c23383e306f2333c1d080f9060a02044eac5f31925224e1e68afc8f4723fc1bb93770d091bee3ff8b768cc3075472644d38f02005cafd911286bb1de497642b39cd653d4447409d91ee0ddc1bc9468813702740f185f10be6303c04d87851d3d026e04e81e30be2179c04c87830df5026604c809a855b09a41d941e387c63c3c9999120813b0f8c47b88f506ee0de404e95db0566078c156852f0be2224c78081030736134a156c1e3013a0acc700888a83c7027415988f506f20ddc47b95db07c6078c7008e6b06ba223c780830502060ab21aec5e706b90ab64478359056e0abc02b826f0aaa58c43ee95cb11a601042e541e387c614bc2f88e6b111e3c04182810309a5027647a83e3102e205404e85f11f560ab40f18e6b1e02040c331910e83c727540f142ad902e20542f8853b1116475c05381e30fa6040c02b94b8813b205440b837906ee23d447b866100fe179c2f9866f02060e6c02b835d11160ab409b94810137027404d8016855b205444583e30fb21f44156835723310d761bc837711ee0d7437dd3770a11198640a881706f20dd41bb88f507c64ccc330888b1cd6223c1ae8f0106b2040c02b94b90fb21f4c09b87a31822172c38b86fb2a721b32608d41712a6138a3d1c8f511ee01044a785cb1dfa250a330d333102e0de41bb88f507c6078c08281030102015c1ac94b904de1f6402281370b82005c8f6866103d613840ea867e8567078c1cd837711ea04145e0810301fa1e041f195db09a60acc0408359056e015c2aa963110761f72269c5f10a4e020402b8cec856723d43c091a100fe179c8cc85092c621f6c02b82b283c71e042698c1111ea46840f192ef0f4530461f183a326d646c49c947a387c64b84955889483c7134c1f192e10f0221f45e0806f1106399466783a9182e500464b837906ba3da4337852709fe1e8c3f188c1051e452c0f181ab039a1382269c3e325c23bfc269947b18222f0403788831cca0ea40d58c97054613840e684b69dff20541f192e1118609bca2492e10f0201bc4418e65182e1f9c7d5866e89a72054a1283e3002e2304a3d8bc100de134c66781972802) (ReplayFast.packedGroup 6 0x535c495419da34232d20cbd43d203505ae4709087125230844954019910250f48818a3d0e2e006436685c502d602620b3c5fb0f9100660b38015110250f40ce8041220621fc43e88550ef628f438b8c25256e210436680190fca066c0cb92b112aa162c47a9107126631a410e824318a2188c3ac869b04e1087610e945b2a924ce41f74c69847a5352499d2b112aa4ec434e87590c4618dc62883e91d59162e38b86cd004201047728933219a1a74ac9867f0eb2188c2c5943507d23146a31949d236e49c46288b01166e22849964c519f9e2bfc7a08b2292671a0c344869b0ac909c60108c1f26a64e8410f94a128f249c478e8da11656415c58b416790fa0104440943d033a1aa4881817f10fe21543bd920302ce24cc2e18841107631a400c830b04e21c5c5d988ff09ba1b3431b8ee52c0e1f7c2a181970eb2518c3f487a90d161a7410e836128f2527478e890918a2442c886927f18e63cec5808b2f162e03a48ef4c7398e600ec087949515722c045978b17009636842bd850d1fb952566f68fcf1b9a2ad4806527fa92a2b9a634c93311024ada499c881287a28f20b3d203110250f4881877b184a24cc0b38c69003124ce440943d184a480c95b8841003209c48f6877b2c2a1eb4499821ca4072204a1e927f01321c5c901527f910250f4881816b2a3931a699095f6833b1c5c0ce4bf5843e38ca0ced10302da067469e81a90d990676881816d18d20df44408bf5033a02648d881a724fd06765fa85c30da606740ba80810b6602621bec37b06f957ee0f986a70eb132d600b88c119693bd634d8ef48347068c48d55e391d6241c3258796834717cc27284e303460c0404046fb8f022a5c37d5373a6e64e92aedc467013a246aaecc32726913a5e2238e97121157362149406814f416c053918d10952f2635d86b9030613c45e4534b923a1c244be411982324d2aaced59d0f9a04649eb55c188ca138271cc8f71c725672addcb1909162caa1bcc8f706ee0de2acec7830f0a0262abac07d1cd64a42ab3c5611dbd55860d28303073e11c2aa9c4ad002d55261988276aa8f2c645958fcb19b954f63908bcaaa733f3c59b5531aaee2d3aa8bc1c70bd55376ae08afca9432b9c57e94959f9e2ba2a3dc8c5118e005aa15cd3f16a9505e593941716414e863bf93a085570594155942b08414dde1368c4086f30de49bb92caa61b16ac98650bfa17e1be2a34c70318c151265848639160d443e33f8685221e074c968866ca35f46bc5b75447963e18e458e54258f0657ea7e6cb45090a2cca06cc0d9013109ce7e68b20842f1f843ee821704e512a625484e69d432cfc1b28b2a9ad735ac5b741999d422462092c37508ba458c21280cf03320492a0bcb1b1a7e2c724f3c603058226ec4f380910e223bc29c9c90b0d7610a40ab84229d1717cc8d88e8aa6d707cc353876084071dc447882030f8d27b64f68aeea3ff2c4458091ff161d46765ae8b5b233a0a6a965d2cb0fb94a761bb929c987b0f9c61e535d88ce254c48f4fab88de3eaa08ec11d2205454e2b09152a6a700843bf9552a69f14b43db53438f5e14b4040533d8ef2092414a8c83122630f2995c37706f20262983d30708da11bc64192eea60f253497052ef9cc6455207cc37901f20e9a970c91b123a222473152db81f2026239ac88904711c963928734a53b0dd41bc92c50a020262928c4e509d60c9c1ad437d86fa02628f7d1850c322132078c133026a02ec07847d3804200748f787d30f61406e95b901a94cb29941c7900107260da421f911886a71a4407483d910da494432c8cd711de0d4a928c0e907b240043ca8ed10726064c88c51d78fd6228c94e88e0a38b1d943b5826893ff4a3c8f189fe944b0284512451392b6144c5eb51bf86ea10928dbd4a1167d4666426861910a12f864608be0a2ef213442985e70b8d452e1a48803050d44ce10187eb0eca1b5c36d8f11223244cc3cd4f118fd64e644368f10a267080c1b194eaa2432d745af8b5721ae2d62889c3870cb512d6212841f039a12d27eacdbf16e93eae735891a9eaf12b425580168e6b1cd400b4e8b9d16108277fc8f5236e3a2e505819d0101393607d809887830d8c1e04bf5a4062fd404c4d038ef2340c3d885f1237d389e31c868f22ae19548d580e701be45da69ec2d92a8d349e45b8497125534563b78f5689df12a425384ee899313249ae4d07843a107c12a959c99db14d499440358e4600d2649c78504e23c143ef4c0f8f0615845fbd00f0e3e2a9e9eb9447201d1e8e963934e838b07143ac46798d160a6229fc7b10f5e092c263c53701010bf608287010cd50a6647f877905c237ec3d1429395f21a445b540d39cc61d5c8d389190bda223a066c8ff0cf21a2c342900f03a61c5c390811f066e0a4c40b88ff0d1619e4342801f154e034c1bc801d053223fc3428055201e074c00f80cd06f200745d7870d26aa0e9c1f8821f21a2093c03f82fd0a7e166c30887450e8e005c2e3873909ce0cc448f847d066a24b426e884f172e2e143b1942317890a6647f900f0d0a074c5d7870d11fe0a62152d365109634142db8016853310a447c93550f020fc42638bbb08ce19cca198b9885271a2c33c88ff066e403c34281d3003e03340698379175e1c3460892510f02015414c82a505260e8c9a3861f2686005caef832f084e)) (q (ReplayFast.packedGroup 6 0x2f12796c8a91a9f1234495467b8e1a19ec6a78928870b0e148ab4f1986d2038c1c74f1191d623bc7b74eff935e09a2289cfbf0f321e5c11385129bf31e0c3c294e09be7440c29f4dd98d2e4af26e2c8992b7d366e41a8837113e22748264d078a42196a65ac95126d532c604d90f298b31a6c5fb4bc999621bfc0808fdb19061e8c9fa80f695bf074c9b24acb8d462afe3358fdb01ed2abe31b860f0e3e19fa39ec6fd258e1cec39e9534878b0f1480c479f80522f221edc3db0f3d2a8e0358f1089af249426b492f8eca475a421c3812c3120a63b288288fd7073cb2047e58ffe2b7a3ded32b26a90ebe34683ae8df722fc37d47a18eda4eba2fdc7eb2731162e6ec837c82f71fac4974175917e366a07ec0411e59026607e809882d305a404c416f82de0262079c0f3013103de07b809881eb03d404c410b82ea0262068c0d10131033e0678098817302e404c401f803e042a0bcc01f02f1007600e817a897b00740bc411f803a047a130cb9516262d3c5578b5e84332c2436c8b06833f49bc5a240fb8d2241d207cc62303b21d6206ac881220621fc43e8855172a2e2c3f980fb01aa2db410c80f90d221a3457d8b5f04c2585ca6b820308fa067c3d04261969e4eac5948261097a17ec390858a8bf7231c46295648b1723f44a5847d1a96043434144bd9732535c628892a865b1dec47e832d129509860f7805327561c8c08d8681029a154c07981a50fca3d046fc40f990fa03ec5a78b8b01aa086400c8b7916da18e45ca87f315ba2a9442a80f90dae415c1d786550b1623a44708b5f0a162c4c1a0889729ae228c450881904061c8425e85f904c206b44b38a0d0e2909863bd8261065a35f22fcc6330aae166225ec6390dae19542e786b88407535c47e84bc81f321f45ca8b8b0fe603545b680fb04322d3c00c910302fe215456588fd01f2238c101847d097b1c8433e420390fa2e545c587f310aa03ec47188a3114a440c5a783c915ba2a94533817f098612fc0cf8b29087a2a8c6a5419f91fa21f407d8b4f079200645bc80d516da18e45ca8b8b0fe61dec6f1819f171503e642a887d220605fc00c8b4f172a2b2c56e8aa514ce0d1c76389bb01f2228c835887d11fa00645bc86390e42371443e8b9511fa19f423e8b4f068e0d043f9801916f2208c10182c30bf22cf40ad8405097a067a2fcc3c91be623f43bd87bd11e20d8c6f18b2881f321f45ca8add154a299c881817f169e1e3442a801916f20d1c4b985f920d61fcc470862300da27e44f88acb0c72208c421870d037618ac55f80f903de1d6436a86550bf61afa07cc70d10fa2e541a48b13068e0d0457d83df01f1210e43e8b9515ba2a94533910302fe2d3c3c6885500322de41a389730bf21fcc470862300da27e44f88acb11fa18e4411862b0e422afc4a5847d18b21b543ac81d903de2bec1ef884298b318e432a86b90bf714342d845f98fe623844ed86390c4e37342fc85fb0f861dc43b786c10a42257c05e865895972e543f98b7915ba2a945338b9929ae087485a8cb511c5086643e8b6d169e2e543f9801916f22b745528a67220605fc42a868b04322e64a6b821d216a2384471848f20ae41aa10cc69b10fa2e543f98b6d0d162d3c00c8b7915ba2a94533910302fe21545af83af157e1c8410c4abf912e231c46288e111c6005c31381ad20d5086643e801916f22e543f9868b16be0ebc47e8639169e2b745528a67220605fc42a894b08fa1a7457d83df043223844718627068e41ac0ed88438982210c59480e9157e41d2421ca6715ba2f5c55288550702424c4e5421990fa2d3c57d83df08fa2e543f9884303b6130c26083490431210e43e8b951146229457d847d169e2b745528a67220605fc5d6906b17ae12fc72c8aaf0433086458943af8c7241ea10cc42911fa21f45a7888110fe1dec0cf8bf90956548408f8f1901320df411e8d3d05b21f9468383a71651067e5a78b3d1caa35bc3e087bd075d03e643e8afb11fa252c23e8add154a299c881817f10fe422c0da81bf098204bc21480db01d22ca41248cef074e03e410c918a81ab1a5407d8019220621fc43e877b1d8a14d4297819f11fa35e406a8ee50aca210c77f419f92aa1c04883819f159503ee43e8b8b1102440c43f8c590e021a5488390371fb613d407d81a518e602644a88d3d1732526410e4eff84321ccc9a84219803221fc3bd92bb1f4608644294c5990fa2e2c881901b12a2087443e94d71732006488181f116da2e543f98b7915ba2a94533817f10aa11f477f8afb0d22368c388870f11c2238c19c9085175a415c5eb834505d20bac58991b716520f6462c51b787c6570282bc6390dae175432a4eff88fa21f4a6b8b990032440c0f88b6d172a1fcc5bc8add154a299c0bf88550d3a3bfc5af868d1b461c34388870f11c2238c3118339210a1d6484591b105d20bac27083e52c793bfe43e8b990d3a11f488181f1172a21fc42a94991252238438686230eb23bfc265501b83e22e545c5901b1732535c10e847d0fe621546d1870d11c2238c311833929a21d7280dce951f8a4eda7a0cd3d01313b961be89849bf724a4a879464996b123c8354c7383e22b2a628d5f11731309605d8d62947b2c345a48a9b166d24ce6fd8ee30131210658391f11611162e3fb8e3e87df4f1c5b3427189d65764272421d9732) (q (ReplayFast.packedGroup 6 0x3022455c8ff19f61a7c08d8baf201d169e3c288f887b70d844c2433d87b6551c19e8b2915fe0f6c5918b191e42169c5918b19151e2c5c4a68be32305169e3fd825f1b3e23b4a7d83b2867b2bfc1ed8b2315ce2c64790833d163e0104aa3433d96320cf4386872118be2caa19ec5a70222043c0868b190ff6097c55a8a3f14fa22ac04983b311da0db43e38d9f0a861824340868b067a0d0e34a8b1c867b0d0c36c91571f82048c19e48ab96322ad451f8a7d08fa56ec24388fd1296225c3e48eb10a863e946ed86808b4f1fec12f83b9076e11f4add88ed11fa1c8433e8d9e87b72b9c58c8f2115fe2ad451f8a7d07b622ac5948a73165656ec984909518be29bc64d809306861c34635810d076a0ee4477836f04b625d45d6899917ae256c0af86dd0b4e1afa635c8ff156a28fc53e8e1716360a0c6358b1c94e72c6479083db11562ca45398b17276635bc094810d195f320458e4a7396320f6c4558b2915fe3c843908caf021a29ca657ccaf164a22fc3c08bf91c520df46bc4cafabe623fc57f8caf17f2418400b4caf912e32ba539cb1916521c84af98ab5147e29f48b58b2514e60ed41dc8093068623b412a825b26c2005c0d68bf9261a42347cd536191fe23242b187e70ef22c8469786d926a22c728b5d5f311fe22fc3c08cd317f211f400b83b904aa2f82539cb2508fa2ca458c916b26c2225c5398b26a6c323fc390894aa2d70d245934cafa6c22c9a539c80d26b522ae1ed8b191e422bfc59388ab1632203447f86a915ce2ad451f8a7d129a44443908a73198a011c8be8b25002e225c19a84ad1902385c58b9271163a0cdca238b1b1ade395c47883af0096043c12b87731f8e2564b358d3a91572c645938aff101a23fc1ed8ae71e422ad453e8b2b2b7654d498488971f9222a44538781125a29bc3868091134e22ac58d804b15664da46c5823504aa1e3441087de9157156c70b916b09b90f6e47f8aff16323c8458f8041165654d4add8ae7195e1a2c455878111f20f6c6edc69b16350f6e1b08897156a28fc53e804b1022453c4b7912326d2095426e85430ac215f42bd837d0bfe175458b8bad1cba0f6a455c68b163e01045958f2115fe2ad453e8b25116622c434d8b1b009622aa657cb1f16323c840208b2b2a6a56ec6578b1e915724b4455900c995f23fc0208fc90f0223e465783611bb554d649295bb125554864929546aa3b091c1584935972a24d45c855178f025222a87c6df12e517ae3908d7d2b8a17aaa68c8a52ab5528604092c70eae17a4333548b8142545a19ac33529154ace4a2894309561c927a7cd190c6d3ad627f8f4e9c4f0dac75342838db2389a140caf101d22d8a0b5cb2729422c84434890908763ad4563892524f223fc57f8ab514fa28fc0b582811282025c58f428195fe2c6c322880310d22ad453e8a3f012e2c7c7f892b30bb618a42a1879d11d20a042bc416b964e2c84434890908763ad4563892524f223fc4018ab514fa28fc58e86e123e22f5c58f8717128219fc58d85430d1a146c0b588a9114e3e7c69a857b175a23b4141910ca9432c844348ab514fa28fc34a869b0d3a2c7458d8ae71a6a33dc8b680df224d525680b866ca8cb493464054158db20e129fac6d50eb14a8638f92a0a76f123cad7524da49a19fa6b8c8671bde30e486c8d709a3b1b7c68e5077a58e41da9a8c8ff26a14ebe402857e948b18e428d8a44a7430c9c00b4df186da37c208cc8ff27ae19fc08d811918214e663928948a6ab4d540e584bca6ab4ab40e58178a6a31a542b1867ea67307ac25452f39a7620fc117879ca58717bc29d407799a222d403b451380d6177c2eb85131f02505295bc51b100a1a34475879b1a6a08b411782271ed625a469d85df0bb219742bf80e900994abe46f81e0a4ff0f0c1b1910ca40722d462451d78d4619a2537c71114dd46de3b288f1220a0e0c484513f90aa47c2788c793227d330e3868dfe983b12240ed84c2979f3b9c04c480f901e38fa5e5c0df0cb125062ad8717201d24f63fb8bf111da367a468c77d0131184647687bf076d13be31b80a10c224aba264c2271e22436a0f2c1e5129a011a0f2c1e514fe2cec4a68725099244445e58b3501422ce4609893d0cfe1a6c34a8b2f1a7e2cc2264c94d09922cdc39284ef11a22522264c72511f6330c49b92c283cb2ce45e78941129a079437f907d183907964a68bcf2222011c47e87211286475c5748b3912822c5c34d804116662cc431c91b70d2203a432b86d522aa24743ad8c8303ca13228ebc939095e413446851b7979e2ce44a08b1700822ccc5988639166a1d9c6c8494191fa25343908943112e1a6c0208b33260e3a6c59d80d3166a566401b846d25e61ffc42b8b31060a24741d080db0c721b5432b88e10d22188c4a08ae8979f25345979111008e2f3c9838b3524da3204a27851b16612f3e47e894d0e42250c44b804722222cbc5968b391676202cb359021165a2c5c1e9847d0e4201045998a4315722a049388939095e49b41da8f59038e32042f58b310d3a308c7c88ae90eea2f3a8c5c60b06263922400c80110da08ac7cf508b8c721aec35c935702be02342d8507b848e398a83ac76717894136391811b1c2d406e3719420a033238c472880b0c5528ce8f18a0f1a7628cc672892a97b339149068bd89e8321b421e822f21ca) (ReplayFast.packedGroup 6 0x23c43c8827b1ee22aa4b018b85101a3f7c1c684fb09e6036c7cd83d51c2a2d82064c1870c8a10dc485915b0bbe45144dc8497005603241eb946a8193125c8ad8869086e242c8a289dd0191061e43b808922b621a48a2843713ba242c24b81b916de3dc4064c0c9030e529470981fb014a26da064c02b22b621a421b890b0bbe45144ee89b906ca259476390311332269c4dd88f10466384c0648a228373125c015915b10d210dc48585df228a27744dc8365226a33dc76389931306269c70981b9071a0f5c1198009144707eca8041b9a26a10dc485915b06ca193407188f102c206e45114497886e0224485915b0bbe45144ee89b906ca0e04720839107b200a40c889651d8e26644c489bb1f36193407188f11446512c24b849905ce59d2511ca23282640bc1734877886e0224485915b0bbe45144ee89b906ca04a436f8b6f149e2a344b28ec712e626244dd8f71080e39041c8872d87b23e6a203c43712161b7c8ad85df13720d949b19256811326e421b890306ca0fcc0208bbf22b6242c2ef8f2118ba30ac1c686ab05e225947638999137602240cf812b13ba384c05e840702c204a4a7844078116120c8508a2282572ddc0948b6a81130d940208bbf1e42317421b890b0d5626e48ad85df18560bc40368a1312e619147f8808915422d34203872d10ed022621b8bbf1216010479086ab13720d9462e915b0bbe30ac17886451fe23b1c4dd89a712ca26241c680db13ba21a47cd8e130d660224478869302561e44903963c9c2710dc1b28403294a0c5c8504089977e456c0208f2118560bc421b890b0d560d9462e85df137225944c48ec713760e3432289dd1f3621a47f889a700da277c35988f10f2207fc70981590a4600e40444e13886e01045df8f2122b630ac178890b0d560d9462e85df137225944c48ec713760e3432289dd1f36430cb1489a70f22203443480db09e6384c811963d968e0f545a05629977e456c0208f2118560bc421b890b0d56177c4dc836518ba3b1c4d38791007e13ec7ef4f21886e242c36a890307a60f640cf8aeb0d463c8292bd03111e11a1e4a892570d0d3f1639089512c523f12a32c95111f622fc4154bbfa8ca3f145df468792a220ac49b88c50d0d3f164a888fd1f8a24dc00b4bbf886e0d945df83c3071a036c020890b0daa441c96d546592a2011aa29cb6b10d22d925dfc3c3008210dc4ee8b771542298c6158407937210dc8ad890b0dbe101c5df5385a2b6191443384371ac2242c36a85df13720d9462e8c2b071a1aac8258ff101b62efc2858f590cd6269434586a3080e001c01c8a75011208ca203c5df137210dc1b2840726c623c2203c77510ce101a4a1c72111fa1a54a32482b928a250c2538724880f3d644158406a6c71acc7b381fb294936e6427884b057223cc6dc8400880f0564203472d886e0d941e98d41231e1cb2818c2f126c61e42817c08b02c13f5e7ec8ad89f5b0f4c6948d37871a1b549c249b99a6e1b544dc4d479142239a4dcc3c313722b1421b8365270a0e324dccd37086e0d944dc864d28a526e64dc8365086e1b646a380e328a5351e1b288f122b60214041805b1a8e265c4db816105ce52926a3c36511e2017421b89a50f222aae1e18e408f231e4481849b98db21e3c8ad80850106016c21b836507ae12541c68a232826038c326816111e226644dc82e687ab14d4350866c81130f5421b8365071a036c81790c31556351c7eb8fdf133a2a3454a8089007600fc1ea81331f5a2a2429a81e10d42553a7d6c8110af513ce2798fac9a23254c688470b80fe01ec385562797ae174c2ee96199d46196ab0acee3013158463488afcac1f341400b560d86fa1092b01c3d7162958061e58b14abfb440491a83a697e705cc5f955f1a65623e2448c7af2b5a2242aecc813002957463b591a8a61722743f24341934e08ca190c87d18863b0c01789192752206468442bd868200c4240889f057a0c822c9c59326164d2a5fec8f706c22ff2ae2c7671d8e25cc4dd895f09e2473c41b889f0581164e2c98918aaff25944b9899912be13c47515243845a20341eb92431bb60bac893957ea4873b1c4b989cd12da490c22655c18316063c09a55af96122c7c7b88b32ab2703dc3364d7190ca35c29e3d0d710d24f1c48352db96ea1b645b4439d8ef60e7496d91030f61168e31a85330b4547be3bd8fbb10fa2a4c3d791ef10a13da63bd8fbb10fa552c3d791850a6614a40518f692a8d55961be88f8aab75744995530f8cd6199c0808bc1261d55660818c8a864b0c942704bdf86ea24cc16c8bdf1a79551e42688510c32171a782cf0511a9084e3f1821325950cc620f8fb7096a0cc43ef54fb8ef243caa6bc099074551de3c187850131511e5bb889b16e950be07b814ca6d351dc5c6536197162e5444c8b90a563535c5c5426b814609aca17524188ce45ae13883a09eef12347bb509594de392467290ae991723441258c8b0cda0e8c297932a91a30e9446883a8a0c3238447482e906263b4a7cdc0ef00125562790d1dd173d337e1be963a91a323dc66f932a8ccb399423686648e131dfc46846658e123994641824b0cca0e9c721c8f7265638a629787b68ccb39941258709190619943db8e4311a1376e4368bc498d71c849584a738ab629ca604c07f110e4902539c77911fe204c3f192cb042a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd455c805d010e017c042805b0106065cad183d715ba119c39b847d092a2b846ca894f03451f66af188f08e6f02b405784670e6e246c42a8c2a8e6f253c570829b15b1162e096837515720174043805f010a016c04181972b46162c1eb8add0e6e2af44a78ae11eea2b6239bc12d06ea2ae41e596788b4311fc26143d780ba021c02f808500b6020c0cb83d72b45162e02e808700be021402d8083032e568c56c858b075a2b722c5caad025a4cac13d87370d2616842c54737825a4cac1e588f511ee1cda2d0caad0d1619e42d080cd10421e3e29386668e6f02a40558133021a15843428f270d121cdc9e9437991ea0de237ac12d04f61fa4408858baab62b02096c05d010e017c042805b0106065cad1812d043e162cad0876715b2215c5e245a18d221bfc562458b8b162b04408812d043e0f2c7d9458b95b2204c3bc83cb0de90f5e56c83ad815a02bc406878e825b04b455a83d7075a1fa41709078875b2b641eb880d20f21de437a412d80ba017c0418085010e016c3ec95a1032e0eb456e85a1025a568c6b084290742036c05480ab077a162c09a8abd155a4b040818ac522ae2aaa3ecc3ad15ba0174043805f010a016c04181972b461de43ec8d03077a200a3ecc0ad015e1fa456c878f90b223a22c5c0a901560ef41f2858a875b2b242d080db025a0174043805f010a016c04181972b4602b405480ab0fb256844038767051604d45568103158a22341d083e5157a4b041d6848b18461e3a564c3bd07ba0e842338abc8fb31de406d80a9015604d455680ff19061edc3d8850b0fd2204c85845a18b422ab41f087d88b43168455e83dd1c9e5572555c48b0f1d16861f283a4825b0f2c02e808700be021402d8083032e568c05680a901561f6406d8aab1582354c56e85a12b42201c3b3828b025a2aac560868b015a02ac0818ac512822b2431c88f106d60eb455c84c3219e2af22d0c7790cf2204c07f87350b41354e3ec8aab1582036c34581971aa6040c562894115921b64a8488130ef2200a6a9c0a9015604b655680cd188e04340964aab8d1a1a4c55547d9832e1f6456e83a7111b10a4233955d15791f6602e808700be021402d80832b460e9c21489dd15b11f5636a9508832f23fc0cb458b826a2ab20cbc27b0faa162c0cb888d015202bc6a987d90a8615f42ad8ac08fb31e043ee87d915b1354e3458d53158201643468693158a2ab41f281f31b85354e3458d5318231e04607855b1bfe52046084d538d161e04066855b197e413460893650d0125c605680af1fb122364068ad8832f1f543c08abd07ba065c566880395b21bd605680af101a103410f888d0f61065e0cb8add015a02bc4038fd68b172ad456c805d00be020c042808700b61bd4ad0822d0b151bd656c86f50faa1e0405680af0f62215440688e88fb3225c84d46f595b22ad410f858b87ae10364068fb2832f065c56687810faa21f43d7840d0e6a4a74170453d9f7614f439a887d0f5e552c7b485e328ce3994948453d8a7a354a206c27b0faa065c566878110fa1ebc7dd8ab523de2a4c3548971109a21443c788c30bc63dc400b8ab90dde1c742c5840d2511065e56c88030f1a09ec05680af032e0f2c474909b0dea21543ec891a832f065c4a98abc832f2b64401878d0faa1e0413d80ad015202bc25c83dd2aba10a4474909b0dea3ecc1458855112e087c12a884b109a24843ef87e10bca23d44ea8505257618541d383f1032e03d2515c0ad0156122c26147d58796017402f8083010a021c02d87d52b4223fc3f4827b015a02a437a828b1f66095410f8a2b15b2208470983a708523822709c78106ea4cac55c855522fe338c5704e09815a02bcaae8abd08ce32a67ec8adc9917149c3364adf8f022b7a515c0ad01521fa414582551f661f5413d86f511fe017402f8083010a021c02d95a10f022fac9958a2b0d162b7e2b087e70cfe2b7c3424a2b81b602a40558135155a040c5628c8b10aa1e5432e86590daa18e45158ac899171fa4626c0ad015e30ae4748ad895572b140818aac8fb302ac21484671c462af23eac8ff0faa2b643f48781015a02a43ec8ab507ae0a2c12a916521351f664098ac10fd21e041e587d90d1619e43468ac51bc6040c8ee8fed1572322c36a8add07ca322455e47d995b21e0405680a9015e3ecc2bf821f0a1622343db47d584f6204c02c8ac10fd21f543e887d90a861e04555868b0d1a1a4c5628aad11f215845f08c2b189a083c00c9582985703dc3aa95930cd638248b44aab815202bc2be4a239d6a4b3243bd0850695065e7ca819726411e469958e9e84731dec11c472da656078a355c131036204d227dc3e318a9125e24b86df0dba3b1a24bc90b120e11144398ec6886f0d6404044078d4232a21c8c081258e329a044c69b1281001e04480c9000e2e5a0c3d2fb1719001e21b890b1e6e0f0c35583651372061c01584371216456c2ef903111e20bc476389bb071a19347f883910d66001c546938529d90e460c3915b05e210dc48585df005626e4203950e83734ab4344414b8296053c3538058830f10dc55540c9937210dc1b2915b121627748a285df030e191406486df037239041c8802912ca3b1c4c489bb0e5906e60648437011227748a2890b22b6177c4dc86df00563b1c4dd8e1302ba1acc4d389651312061c322886906ca) (ReplayFast.packedGroup 6 0x28ae5468aad00822a4431c8a890d1a28ac32a4aad80822a440b28a990daa1b645528721129a444448c8e4b198a4f4c00b85ed038e1d72515c1651532142c28d8e01152925164028fc282cb28ac5548aa10fe623f40b2803d007600fc3e387c911da225c4a2847d077526e6391956282cb26e4550895102ca2aa2515c165154126e654283c9137228aa536caa914ab122c84b4a2b807a00ec974917a93731fcc55046f587863e3a2bbcf8f14f90f5e7f182471cc9059601e803f0fe653120a0c8130ef2156c65f85990c262a9a09ec36d2b1104b627889d91366148442f85b0816b016c387871123e204a417986d90c7225fc5d689db136604b40348445226a063c0c280b50cb61afc34684f10b6234bc290412d80b6265431c9626816b016c17986390caa195c2ee818f17ae379c05a87110e1e2eb205ac6bb07ee24b2057c69d251502b65988b3d02522cca055c2d905a205bc0b280a98b760202043c09f09690216932890681071ed427f8c1e80bf1c949ca405d8dc23c92013c05b004e414c028405b80ba017c0418085010e016c05495a101561ffc56c40ab95b2017402f8083010a021c02d80a92b4202b40578a2b11d2225c42a885710d22b5456e80b515a202ac57083d713ae2af2055c13d025a2ac41378255028202b405588fb0aee11f42618ca5157a129455c4577827a4e244a540b580ba017c0418085010e016c05495a11456225c09e82550f7639c45708d67109a23cc3c494d914d902a609e8087010a020c02f805b00ba2b6437a80a91eba1fcc05a8ad50ef6426c44b8d67109902d656c8083010a0174043805b00be02a47ae87f31a8604f2054c6f5027a09540a0812d156209bc1368779052a2ad41b183b7021a02a43458a55202102a656c80a91582202c0968ab10ef21bd440a80b5216102a60968ab10ef21bd414a8ab5028202a40558ccd158a22ac2bb46f595b202b405788550dea2b444dc880b1582239444b90049157156c45549b990aa313237ac85515b202b405786f490071fcc601457988fa4f922bbcaad01d21a4409a43ad8d2e14d4762413d827a04b455880ad010e0214041805f00b602bc02e8c41159215dc556869d03e60eb42bc87e9102a2b646a395a114562b8444d8ad51a2232a22bcc3ad0aee2ab434e8ac9188204b45588c0f0af22b343bc8bc919622b7455a89b929122ae22bccc410aee2ab434e81190a86303c1d6813d1582200c05480af100a15e42858ca31aa61f7a651c7852b250eb6620813d1582200c0968ab1015202bc562868d075a2b3446785430afa202c56c4577988204f45608803028204b455880a9015602bc3498db9027a2b043498ac91882200c0a080a9015602bc34a81350266036c0868c810d0a328c3418ae10a86158c39184950aee005c55c850b0e7a19a2564c13d15822af45648aad0d26370c0a080a9015604cc1eb810d19022b826e1c13d15822af45648aad0d2631044018141025a2ac405480ab015e36e656283ad159a233c09a854301d215dc9cf8ab49593310434e8ac9091611fc5708ab91b3b1c84af99394994732043418ca315c1351e4a885ea9883020c042805d010e016c02f8f5d15b204f456087f90282200c05680ab2136351c44b889915c22b543908fc51296367455e4bc98d462f2209ec12d1562021c042808300be016c02e813d15a23104ad093471aa7225c5158ad8988304f4568812d15621de46204199929a06647294a2b8ffe426a39bc10d1c2d04f639b880302790f5e0a08a2a827b2af40a0812d156202b40578ad90fe6354c56e88e711d20f5c44c885510d204f455a4d538fe602b40578ac908fe122c55c8ae1129a239c44b92b295571c243374737900602b4057873715722b643f988e7112e228457084a512a2251239bc73715ba2b640968ab1015a02bc3f98007156a239c474889910aa21a409ecad5159a206409e47379aa61cdc2148aab18c1354e4a78d529557303456c836b015a02bc3f988e92136215444b88a111322b846dc8ad48e6f02b40578aab15c2253c48d88550e6d33ce40c8249074223dc679932a9aa72b84555cad9015a02bc5554d47815a02bc3fc8d46985711449f14ac982824b02401c803015a021c042808300be016c057805d11fe3d7456c8aab91421fcc473497190324b9a446c42102d305a4040480391fa2b8239bcad90deb1fcc474468f8d4616869a281010f45162e1f490a6881b23d44a9845719d23a2c48e43ad815202bc28d93ae82830f0c1e683c9156a2ab455e812d1562010c56c814115c22b0440580ad015e0eb45668a7f15ba23a442c8fc515a90eb605680af12e223a456e885713ae2b520a0c12d1562010c5608ad91016021c042808300be016c02e83ad1136228456a8ad113ae05043c08add052a25c4ad043ad825a2ac40218ac11016426a0d1c103243e09149a2412d8796020c042805d010e016c02f812d1eba1fec05680a923d1065e074868f19f104b61d68abd03462ad41e5812d11ea23dc02e808700be021402d8083032e568c05680a9015e2b644069079081a087c47488e70516557442a88971136095421587b70fce2b8455c84ff19bd0f5e220955c875b2b640d18ab507960174043805f010a016c04181972b46203483c83ad14fe2b720d1c12d06ea2ae41e580ad0156068c2d08abc8347162c1f286f5025a)) (q (ReplayFast.packedGroup 6 0x254408ec70b24a101e61ba8b011bda1c3474d4019a6560dd4021837f16262c4403c801900fa1bb42dc847280f301e458540198a52006203cc041162a1a9c86b8941161900fe0f9804306ea2c0499583e50c6a18cc9998b11007e3b6c0408079162a04745dc8f75112e4ff4587411d8c6a010c01f8edb01024ccc31981f307ca2c2408e84eb09ca09c41aa83010752005c48d810303aa1c2cab1411d8072016c02183e503e618cc31a933300f22c545888375160228ec4a98097162501e647a8951126e13ac9d084e4807f18cc31a932b11ee29fc2948019007e172c4488589026d00fe1f281f30d4e01e431a8a7f265614a400c804316264ccc01f4079a65614a447b87b70f5e0e6c2cb8154807f23dc42a811d257a210200cc8f72bb21ebc00c88908077010c1f2803f0d1607cc03c8b1302622c440a38b150076250438b8b0d0eb2435c31a8b0b266655c201dc043007e1a2c01d81f3026201e458983e50432132c3ac863526661674ab88b0a8b3b2c4cb2789068997010c584803b160e01e458993e9008600ec01f868b160e01e458981f302622c440a38b1516121c34391871f002e32541f284e106520c8c4ae8c95227e33646f68b0082cb07cc1f2875b13724dac38f8635002e4cccabc414792a21c843ad4131808600ec03c81f307ca04c458a804118662544385863526664942098c04307ca00fc3458b1100f22c4c09889410dda50f4586933321ae2c2c12583a08263010c01d8b07007e1a2c03c8b1307ca2c4458493e90e1607cc0988901028e15440b2828991e60e842658edd049d0596021807916260f9458881f302ca24ac23e84e106720d6c194832326b639dc587416580862c4403c88971142226c5868b0f200a413470b94c3054a4ec20a3cbb911422ecc586413196262c1c38b873b16121c2c9f4925081131c7c391801680f307cc02183e512a6490201fc04300760f9401f8079161605940448b13199e0e8476d80db043e08fc040813117ca501c0a34131808604c42f685f312a64daa044c07900761674021812116160224144459d80862c2c0908b0d0512010458a90d716210a2602d8039160e28ec1444165807e0f940b283a28b33156c9654289961208646e0941482cb03d406d804300f22c2c01f803b07ca0e8410f90d1192e04c45e68147961e2b6c5884131a8922c2458391570cae2c4c36a935c80f3010c01f803b160e0f941d083a30486092c06d80ff01ea4ec458880790aa204c458687f3028e00543d48b092892455c32b8b130daa48020a3c5290efa1ebcad99103161e40ac6df41318a521df440985551a3216640a3859c80f32c442948079162a2ee47ba88a1161e2c3443f8e5280f30dac1f98041289201e4586813118762c3a098c77d10fe16ecaa540798efa204c2aa88fb259500fe01d93330086119c589842912161b5410c81f30c6a1a9c71a403d9bf2537a01dc04307ca1a940819197199e10a49998b130a62373c334403980762a1401f80390dea0f2c1e68a79008629d201cc03f14da00e454a8a2b154a21a45504039951229e40988a7d007e28ac5528079007229d46ee954c80732a2453c8a95007200f44038289043e01e40988a7d007e1a8401d8a8502ca2a6409080550ab6311c6ff8ee10e464ccc546d2d11a360e9a544c03f00f21a845158aa502ca2a6440b8aa115122a5443487ff1f1e29f403c803f0d4228ac5528165153223fc2ad8c1117ee36b454e4a89807e01e40b2938715311bd637a8a7c807f2a24550807914562a9434a86f514fa0bf40b28a9911fe00fc36a8dc11a4a2a5454e87790e3500fe03c880b007200fc333939b0a1629d4349857a95031c7c9a84a6d80f2059454c8a558ef2204c6ec4a2b945600ec53f8a84945701e401d8a85152a344437f8a9d14aa2a8442b8a2a94ab2a543ff8aa0945701e477589458a1647b2098ca95100e427201dcaa100760f2401e8039026115de22e9180807700f401d8577152201045364577879229e42bb894500f20f240b28a99007a00ec84b83b709160d845548bed2c76485454e8a950f061e14550809926cd251603c86a90792059454c803d00761bf49638245212e0edc6b7847d09160d845408aa9238633bc90a8ca10f061e140b79188826320346c5407994562aa403c8a85007a00ec52a4079951a251453a869100f229e45158aa9007a00e401d83cd24fa3e3c1db8131150229f41b080db185525165158aa9007a00ec4a28a55150925165468165153201e453c8aad1512251455a8a94928b1a3401c803f12892ad601d8a2b155200f493e8a8100f229e455a8e8d0aed2ad603c8a7914562aa401e803b24fa0f0c5408e8d14f901e603c880d154101e61e58039007a0a24145833914562aa40b28a99007649f46b183b707722a0453e836108fa122c5428451156a03341f28078956b087c5408a8508a200e401d83a7219e036c0988a74945728ac53c8aa1101a0f2c01e80390076362c1dc8a8508fa3a52515ca8d02ca2a6401c803f0e422ecc544868d14561fa440a8fc3152928ae5468a2b14fa059454c8ab50ac21c845d98a89157a29d41ec8ab8957b1c8447d869d0d06017c3aa88cb04de58d255cc68d007200ec7f74ab582ca2a643908bb315121a3401c803b1afa1a7453a83d91fdd28ae0b28a9914562ac63908bb2955b205c2ad869f0231) (ReplayFast.packedGroup 6 0xa3a09ed2c71452020201cc0390279016e02d8496998b016c8184cbf80b6464265ac05b00725712654c03900b655fa651c05b0072490a64ac03900b64ada289c03900b6144a645c05b27a1313601c805b2829310602d90609867016c6b84c2b80b64bca610c03900b640b260fc03900b64252608c03900b65342601c05b0072366a5f9c05b00724c325f2c05b0072462a5ecc05b00722f623cfc03900b61e7a1c2c03900b60e12519c03900b628ca4f3c03900b6279a551c05b15452f5e02d8e5c97a300e402d913286a700e402d8352907f016c41f49ff80b627fa5e4c05b00723f725d8c03900b63e92532c05b007229925d7c03900b6491a5d6c05b0072424a141c03900b60a0a571c05b00722b8a3a1c05b00721d0a570c03900b644624fec05b13f92b7602d91e495b3016c01c8e928c5b016c31644d18072016c26844d98072016c26c4ad580b653aa568c0392c850f1602d803907892b3602d8cf6879f00e402d83ce9593016c7694ac580b63d82560c05b007248ca55ec03900b641aa55cc0391ac9025602d80390129280e02d8a02956b016c6f34aa980724b5a552c05b1bc12a8601c805b26f12a7601c912a9533016c01c900c952b016c01c8d5c9523016ca7b4a8980b600e46904a8580b600e49e141598072016c0ac4a7d80b600e48044a798072449a53ac03900b63392536c03900b63dea524c05b2045025e02d8039012d28ae02d92de93a7016c98149cb80b64c02302c03900b618124dcc05b139525fe01c8f6692eb00e48c9497380b646e24b3c03900b642624b2c0391841258e02d803921d5258602d90c892bf00e402d8bd092bb016c86c495b80723ef24acc0391ed5255e01c8fbe9283016c7f8493f8072016c7e0481d8072016c79447f18072258a007c039001d1ea601c89608e1700e44ad46f58072016c7a445f98072257a2cfc03912b1167601c805b175913ae01c805b12fd128e02d80391c9111ee01c805b12cd11d601c805b12e9024601c805b01210fde02d896486ff016c763406d80b601b2192c05b12e50b4e02d8bd6851f016c69d42898072255a0cec03900b6274a0b2c05b176104c6b048f5b161504ae5b2868d16ad047696390b7259102de9639106816b4f345c640ad902e1e040ce407991fe2f84147403f87c633ca01ecbb91665005634f80150ab60064390900e80331a7c00a8941209a0f9409889fb0032010c01f84292666114431a803d1c2e136c08686d50bde0504275890b1e762cf201ec94111fe156c5d784eb27ae01e447b803c80f323fc67180ac807f1a7c00a8941026223fc2ad904d13f60064828870d0e3e2ebc00b84eb27ae043401f88f706c224a444b8eb90fcd00fe00a869f0ab64f5c1f2804303e623fc1d18df91252225c3f38f03271a0c9200ac3e503e61a7c4fd8043016a1c5c00a80791d364ccc01f82d308f60e8c1d0813904e2167c49f94e2816b0f9409881f313f61a7c021812b08a20dd408e8951016a1b54385873b007e0a2440e84eb29861ea4766835b09c211f4251892b002e225c2fc8475109502d609883e50256114408e895106ea07cc4fd869f008602d431a80350eb21c3438f8017094205942708b7b173235ac92f8323272502d609883e50256114408e895106ea0fcc0f989fb00865614275903f02ca57ec31183f7016e24ac95880b518ae4f1c5be40b58072298c5888b7717122e043f880b4816f4c141bf8927016e2e021fbc37508a20f94496847d0dea58fc20f41658e1a1c8c38f94af125a005c16b8d30825704c44fd869f0032010c09089b9266604ac1fb803f023a254427595b70b3a42f479d411d826207cc34f89fb00860f9408e816487ef1a7c39c874502c900fe34f8e9b007d04ae4fd813103e630cc4ae89b926661a7c02183e502560fdc38695fb1d361c2c37a412b92ba242c09580ad24be3db41f749b9826207cc4fd869f008618d4619895d13721d6438683f71216544492f43f7aa222c545bd8b3f171a35ac92f86bb06d60fdca4149b9803204c40f986351866257403f869f00860f9409086d50bde242c21492510e763a6c01f881d2afa16724aecb95167a2e2c7b68b9892031fec5c4489186d618e4791484183ce046c0a747a994925032342d3550d091bd699b808085a7010434f801900860f9409085430ab6154c00a932b0c1647042ce8bf305a5182e07a8755029d167602d8039260a3ba42ce836b177237b424a8597221a182c0048f288b3b2cdc59a92531601165e02d803906d62ee46f684951e764564886860b1e52024406380c3137623c4736840905ca3f4a169c37508a2154c2ab8017094255048e882d3021516262858a712839084610880f50efa093a01bc46724a2086401b4323864643ea292cb770db22daa098c953026113ae5bd8b9909972dbc5cb833b170911ce2008409030a3fd21bfc47d124e3dcc2704137a3a20c8c270413188ce010c1f281f306fd01e631a86ed0eb100fe35381f307ca0e841d1824b048603d49d8877d0a4a154c31a85090bca1d6200cc3cb003100ee99586a50261006601d932b06ea010c1f281f30d4e04dc583801908524ccc232846707322c4c0a7926702522c2437695ee80331a9c09b8043007e07cc1f2801900f2254c1bfc91b043313ac1809250826f4cac098c103191501e602186a703e60f9403c8b15196a))) (q (q (ReplayFast.packedGroup 6 0xfbe24482db098108de5b186e30dc2294c481890510b221c44348237187e4b6c1698b7107de1aac7198b1f14922ccc1ba898511fa33745bd4c3f846e21a45b88855024e2c2440a94fb1c662c7a11bcb630dc6294c3708871064a26944348127046e33141198367131f478432688f08d57236c60881b3897e06cc26240a59c621f1419281f9014915ae5b186e30dc2294c4788cc512111496052832487072d8c1e08b630d2203a4529865907060d8c279438381d21a4432b86e30dc20f648a2832513b62694169899d051e0e0c1c690c303fa167a1c1c69101d20f6432b86e30dc21964220838311e23c440ff8521046633e4219d01323bd067e5bb8b6301d20f64477838f043e4f642238e0f0c7a18ec4758a5308662dc4346880b2216067c5e482d3064a142c3258b090bf2241c0fc88550f7220545b987c70f8a15ac3558c10833f0f645b180e90d1a294c32c865d11d623bc31d863d27b21b843718d57071e24142238bc9064a17e40fd852510162d8c37086e314a601b44f882d3137e0a3c481819f1882189c2d7883725b63f145bd887711c622a44bad27f094510ce346851b0cb210cc3718c948e8313ac1b7898f02290c7612f9096824f049c1ee83490772203418f8c3f0daa0c7481990f11b0e0a3c1698623120a26744fa84c503b206cc0ef906112521d0492f86d912ea189c5aa87210d361d624bac975094541864fa89650bfa25d618d8f8d0c551d061ee8349101a0ee418e8d87120a13140d9831f187e40cc169899d03be07649ad92db051e43c4481892924be188c23e86d50e421d64669869b07de2d4c313804b1436128a1dcc4450e810c7640683dd063e0d2461f848906390c7e437911e863b0c7c23e831d094632f4147431d9206228c453889d07de497c96d872119a5049e1ee8349101a12fc9478395098624146c38e3f0bae17fc0938a4f16c651bc14782d3064a28544ce831d0116237c0d881b5035e0b6c1dc88ef0072097c36085ad1179049e1ee880d069212fc4828d871c7e17fc2eb844109860e5494786d914a651bc16983250d1a26744c3831d03b60b6c477836f12ea03b4093431d869220340ef9053063a3e32545c2d31515414e46c85ff1212128c221828ea0a3077c26241478d3a07cc0a3504390e248444844f8d87c23e327adc0c9012e2c7a3dacaf116660f3424a836b0a03448c610403d9d1a09249de90f325da1ed442a85f126564aac294852f2392140427f810900ae472caaa86d11eb63b7cac38897117e410c01e91af12562dba821cb3d17722e6201ed31923e200f2818cd71274d40be47a882aa05b0d8c862502b81222712811d311201641ec7dd497b87d225ea806d23b04ae165a804c7ed23ee39646134fe3848e3f8a7faca6f216a128a7f8cb2501d22bda7f7c7850f0603d4a6f4fed81760ed200fc01f0ea909dea0b8b2484eb09d413b954906663c4a7efc02d0052196a7eec5b11d453ae675c85209fb32c6c0748aec9faf142c91a4fd3817a060c0af4cf399e6380429993329f87421c6104f7995864632277cf790bd213ba7e0c8f1106220cc1b885ad0b520aec66649b78bf226da7dfc16f08413ece7d981de9f7b29e43cd4fb388ea267a4fcc62b00da27e27d2d2c70cd13e6e0208781117e1f7c3ee85590aaa45dc195c32b2cf53e562a18cc88abf00842af88fb27493e3e3be8e1e959f1df428087ae86ef0ddc5674f7b935216727b8c59f13413dae07180eb19993bfe3f88efe9ed3388446c8d349ecf0f245a64f6187ca451a73fc55d1cfd3d6e233809d12413d2676c8bb49e7321a48db4f378eca3642794c37f13893c9e4bf88f08397070c0e581529e4b215c6e24f2388820e4c87280db0f36142caa74f2196f6122c1ee8b770692130c0da8cdd1152229c54c493d914224f2781c80714a6247448d8c7f1cc621545ba830505f6361c71f8d3f10c22274092862b166627d45eb8a9a9dbb229c2ce4edb9d9e2b22763c5051d8d3b4e3bd8b749d8f1574a8a4d0d86ea34326adc89f17e525f68d38d5b12f93b160f4927b02990d7e1af853703c536be0e481f51b5e25525f2cbe5051d09861308afa9d7301b44ef4eb58e1a403a749c9eb051d39761bf8a1110f50f5e42b8b46875b206481b83ad19060f5a727c733241537ce3bd8df28b4f0ddc2d34e4987ce4e5a3e6c8ff0f9a3922725c0990cd539269ce88f892232444a8d8bc09c83119c8b04419883254fa71ac52f06f938563c196309c2726cc2ce4e098ac23ce2702c10307ce092446843bb821a0eea6fcc6d5220d379e341934d21513786180951c9b871d540a64dbf8f6e410c3dc4db98d264e3c57d4db5820a1c246da80809b5b128c7024d9baac21eda68dc1d31a3535b620482e508050c3e3c48850800b1fcc00288a11b9a24a2002cd830fe60c3c62b81c108f627c42ce88a11dee56fc484890703260b942e886ad05a600142d7430f9142238c1878d6c9b17228484288e29ae31df43bf80f49ad708a42238e329acb08ec27d4187830e2e126aec1931281354e85f8b7c9a870f0c5924d3b970a4f145c64d31a2fa444446388c52aa534861e1838a9a33219c432828e99ef1d543414ce58486433a66cc5f909d51ea63d48998999f2fc41444c9999322d9a235c46b12312b7635d86b91bda2b72666c59f051d30a628d8c290f2e0bc456a44978946) (ReplayFast.packedGroup 6 0x2c245aa8cf387c633ca697c8590fe6200c44c890723b2175c484906d11c622bc0c98ac886e344fc1c084b906e22dd4a328b73220a1d943ff886914a63704484883d05de42c46ae43718ffe294c4ee8be90ece47f4697819305de20f44a0828f21b22ad428a8371157144fe5bc89d708ce254c5ba8a7f16e22ddc89f8b7b1b2a46046178fab1cc62d8ca15801529ea0f8c584940b15622dca89fcb7913ae2dd453f8b7116ee215c3b3889b0fca2fa4aee88330536360c14285d509e216bc18b89b312c9342e4a989d7185e342c72051339d1a2a645108b08a25737fc62391070e464b4287dcb330f6a0dac8ac430f8dfa01fc09e86670bc60c3a402d0fb187e20145b183c9168a0f345788c8582064d142318e4893633214725480596ee0f345788c3f07922d1400a8b55101620148538b70900b0f245a283cd15e207cc61f801507962c244028645077a240c124903113622dcc7008815052a4ef40418117220617c43ee933301023ec41ac91b312a244e24d8c805079a2bc461f83c9168a00545aa910b166641b440583cb14a63db45bd8fc516ea26c4457885911321b8c893cac911c5447e84384a31599201661f90fb100a2dc4746905387922d12402cc3f21f6414c5aa880516ee429e43490a71f3d43ee1e58b08a0a70f241e68b4500862bc27e8c76500ee2f6261fc3c3163d2e6e0038b32936334945bb44bb849240c47e842258792294c3ff88691362414c3b2800d04ca0db497d8c271d62331c11283b3091230444ec84bb173630fc41e90fb0c8a15a428f44bb888a12ec16985d511d143ee43487ff11d2309c0fe80b121ae2dec1e483b70766043425d8c81187d43ae9cd8af0a0a726c486b9052a19f04442514baf891216724d8c7ff10d2294c5248b3316e62ebc47190cf1f4237042eb89b0a19f0f243b580b106da44643cc914f08fa12ec1138b7b1ac22c7c5ba83750f0222fc73bce7719a52ebe5b987ff14a629245998869175e22744538b7516f61e0447d90cf03ee1dac3cc8227163e0dd449950cf975e229c8294e779cee0b5c392505394a61ffc5248b7b166621a45da8dc1163e0dd44d8883d0ec61d9490a8b729363294c3ff8a49166621a45da8b1f06ea24242218429079237040c990cf22920b4c4d589b1184e43ac13483b309761224471905311d143ae3ff88691cde38fc2ff8bae936312e44d850cf8ffe21a44768dc112121e640c990ce975f1ffc5298a4916660f2425c88691d0611042228443163e0dd487d90eb1e5a4b5488c8baf11da433c3cc4baf87920ecc8868baf146b28d4275511981620db41d950fb90d234948fe8eeb0ece227c2ed828f130627ac7a1883703f60b02875cdc10ffe0f247418443088a110421484b910d20c7c476836d0f3220f44d8cad5043e09ec1f58126863f21a48a488bd15c6285c50f848905a626c41d9831f016209a286cc8690ffe294c6928767107a23c4af18d5ca19f0bbc43487ff14a623b40fe836f1b821e5c570883d1ab941963f98a531142241c47085d71ab93a5e0c78ab49c772064aff49c38ec61d945b8881925790c3625c83f3000e2de4186847d1f9a18968888b7a861b10ac1e984c106ca0e340c489c31e7e12fc8988d4114a610046c981fb035e02f4186884502c2265c4cc89a507ee11d41198625261535166c48a051936130425f88df06262a624e1c42b06ca0f4c6a2847f07de35041c68e571ade44c425f803104fa02ec09189c29c5b239c47182f10bb20b4a4e1c115069a270c4c842c58ee217e2104cb7306c6419474b8b7b06c6456493f91350c8a294c1628265041216746208be7127d08267168a5316f608241b19159226a22d41428b7722162b2447342c594a62dec1b1915924fe44d46b182c51a1e38b63f98b76858b1914251859d08ea0a3c6208991120e2f9c2ee8e2d022908261b1915924fe44d400386450ff635ac12f8e3b1a1e16744d48c41058a2f9c104893ea0cb2dec1b1915924fe2d145b9913514a61a3434890cf16121fec6b5825f1a1e128c4b489bd051e013c8859064a19f2dec48183630d222bc40f9868d16aa1a2c5b9913514a609ec1f492b51d5a04345bb80db1ac6442c9e39145071e099429250c98bba195285fd10b16ed42de5d98b548f2714543c9803911e142c63ff90a716aa21a4af1864521622c7c1c1822d15e22c2455691b716e542c65a282ef0ffe429c5aa88692bc6294c1c0801515e21a4480d805d051e2ad41b588f10f262f2c53c50a790d21ffcaf1821f0c8a294c34691ab1212146c8b68d3508520bbc32a94e701b60e243b58769163e2b544b383a9024e037c5a283e515e142860208a53149142762188a53101a0d241ee890b024e1914836831f0772250284dc041166642662528e94a12b29fc5bc509396e201045c24ec58cb2539c07643339656592c40983630ef223fc802855b0fc6095419983b7021a4eec70b437b86f6383201ec3e3007933b63bf8cec9c9b08f440a927683a7074c0e245318cce19ac2988e4d01011cae02982b10e5609b400b80f71d8932c63bc8cb11c0a4cba7e0c8f106e63f0283cd31d0e4938d6995893297fb38d45fe506b9fb619ac33380f7020214dc3bf92fc81c30384ab550619612010458a40018016000475c501384ce121c1d94c4198821b7436c8a4f05a531065298b630dc20b4a61fc2371211)) (q (ReplayFast.packedGroup 6 0x246a0f8c855054e2de45bb8169112e0dc458f84b904a607c45e08c8316ea2dc414e89231b060a6c78a88e31b9a0704188902b10ed094e42a82a716f2254c5bb8169112e094c3ae862311c229fc14e425392a62ddc3828e631782094c5ba82f588fa0a6a153cb7702d2225c1b88b1f0972241c8a2890908921352151cf3b2246043c0b2421b86c645620b4cb77222e0dc458f816916f2254c1518b7504360fcc22b840d14fe20ac5b88b7b0ece215ca238bc517d224a4113822f18fe473c60c831713cd086e10d8371187d086e1518b7502d22de41b88b1f04362c2453f892316e1086e0b48b79222e189410d8371163e2ccc1b282a302d22de44a99117086e1c0c153846b05ea10a424a913e88d705a484a42f596ea2dc43b3885717d20e345e2850b012a412c5b142a782d22de488b84370e06254c1b88b1f16f64e6448c916106ae17c4214838d09d2412c0f98280854705a44eb8b7884370ef41f490fa82d30dc458f8a5305ea086c5bd8f5b16660a8c8a28168854720140bf84491216242489a819110aa21a45b1839316e22ff410f877b130a1edca5384c684370bd488b8371163e25449cc86872b722efc599416985ea086c88b8371163e294c7ad8b331e2611ac42a886916e21dec425884d05ae49fc27a890b085202ac210837d159e17045d480170f6e07ac31082a705461382055c2d705a202ac00b85b7257205a227aca5310de0a3c63682d30daa24144a084f5011e1c4c7c244f586e22c7c2ce85f7002e00d43e7869d15e111ae1b88b1f0972242448386d509aa228445388a916e613d42ed86e10bae2d8c93f8091138a16bc1a5846b11d116be4068ea516e229545aa8f8915962bc227ac371163e294c4ba828e89ab294c494892b09aa0b4c27a89f5011e421480c44d58dc2175c5b1906511c22dcc235c80b08d60a7217ac371163e12e45298b7510b21354a23914513ba349414d8d830892138c18b84f50dc2175c5b188e110162d5436a86a105e913d60e0828f05a6128c4df89652abe4cb443b44e3906620d43b985d10c063a4c2d744d596ea216488b837116f6254481789dd180a10a46dd841f16e60ae46e242f596ea216410d8371163e294ca23800516e634946c1870d0eb207640f982f50c8a322c3f288e116e2202c235ca5516a90bd6578880516c60a04348812f021a404210dc371163e12e4311821b16f211ac5bd82f50ea61d348a284d516ea511c42c89dd1a4a1f9447088e5265a11245b8880b10ee2d544df8fe1188113561b88b1f04362de42358b7b14a63d6c59982f50ea61d3426a8745222e138c48484290c1e13d4405873905391cfe6a6859c8c1f1e04307873f01422ecc31b460f8bda4db227ac62306e22c7c10d8b7908d62dec88b8a531eb62ccc17a87530e9a135427188e11152229c48484490852241c3c08f13228a1d1403e807b0e8e028c306860f109613d4665474f833e0e0a27ad3a524fe23d42ce842109ea31023a3c07d0f023c4c31b8747002e56e468282d7015a569420f91771026288a3a3c1ad0b3a37fc62044d596f6201431184b916e6435c45087f316e2238442a885916ea1dec425860d0bc2171c7ed820916c50bd610d846b16f62de431184d516e60bd45ba944710b2360c470870d101642da17ac4d516e611ac5bd821b16f20dc45298f5b1666445c3c084e3121210a417a81f103d61cfc31885ed2c1d1cfe0408a9705a218342e3817908450bd610d8b7908d6242421484d516e62dec311911709ce0ce417a88e910161ce68028b5489c71e0442a886910962dc430685e1230a394c31b44d588d62dec10d8b7906e2294c7ad8b330c46445c86b88a10fe62dc447088e710aa216419c8b750ef6212c42685e105a24c54747808088d7086c5bc8623222e0dc458f895127322efc5998dbb256656e45b98b7510b2200a10dd11712a6086c53f894913ae1ce439f874722aa4584712963884370dc458f83c3222e2dec10d846b09aa115c87d44d592a6188c88f84e703e21d3c040891f110a22245ba94470fca2dc2235c62309c6254c1ac8e6309aa11ac17a44d58c46138c1ab8c6109aa459210dc62309c6254c88b81f307d213a421b84e506ae0d642f685e108ae2ccc10d8f7516e9138e1b88953222e56bc22b8a7f05ea54ca21bc95318c2492427181f1086d45964a98623222e01fc31886350bda178488f801716aa115c0f5880b043613a4a238f72a22f0dc458f83c3222d456e8868c20a22f445c5bd847d06e22c7c4958363221a25bc610513f80fa1c0c48f8bc105362dd288fc7030bda247a0bec4a102f931fe14d895318fd445e4a8953c85eb2dc419c8b77053a23a4473885510d22284a238b7916e6247c3c0884d05ea398a63fcc7f16e942c649b8b7a86e30dc45bb4cf590e60b4a1b8d0b1227e0dc45bd880514a60fcc24a836b1e7643ec64d910d021a0f940f98cf5223e2d8a858d11716e623fc599837116f644fc88b8b73216235346388b7510b20a6c6c1849d2267373454c50b1a1620a7288bc37116f644fc62b87f3114224a40e090d716e235347b691331665436612f8d2f9a1e2a621b8d09b1f8a2dd41b8876d126e2dca0f0c2db03c124de47d8951222e24dc86c882a86e344fc7e28b7506e22dc425c8a531a5e2dcc47d877911f2451e47d8951205e445c49b90d99192005a858c80d1016) (ReplayFast.packedGroup 6 0x25345bd801116ee03945a28d3f16ea082442a8bc112263e7c8b6821f01b63cb461e91630f690a060728011027e2ecc47f864504921de440a93a3260e3eec39a80830fba399c5bd9447024a5212104cb77027e0c420f8c95911e20da45708161a4461962019c47f08560d8c7c88a611cae0e34019840301c606dc0b088f1132e18ec2fc41818e6e352a008c0e5168a294c23481f1163e00445bc84411c660d8c694890904120e32008c1f1163e2d8c234818116f603945a286ff23022534214830d1666004470c41f196c606045bd813f16ee0a042358b3303e22de4acc894d0d2a034a235c28116e22d8c5bb818116f603945a28577044a2de2140c28116c62ddc5aa880b03022dec09f930716f207c4599837508d62dcc47e86950cfe2614263c5431fa911ae5bb818116f64c1c5bc81f116660dd4b1d446981ca414a21bc6950f450e0e1a48f81045a380c4074371890a35120c0c0e5168a2d8c52983c909162ddc1b88b71044a2de4852829b16ea0e0c58f84371782501c900929108522ccc2e684c1097e39b41b58c9b221a060455e443787062c7c0728b4516ee0dc45b8822516f251b45b1438381ca2d142458b7707920dc45b8829b16ea2d8c1128b79214a0a0409f8a53061a3d046a58b33021a0e0ca0386951e16441c3408b730ac64d321c1cd4b06c610a498884c1071a0fbc2e6812303122a2a1b8cb7701ca2d1424583c916c6294c1b88b1f061a0d8c599874305362de48528b750ef621f4805842926220e2c29b8bfa86e32ddc0728b4509162d8c529843714922ccc62b837106ea2dcc214892b112e511c2349103110204141c144698ef20dd41408b5510162d8c0728b45052a213458483eb05a20d2410f92c7245243aa21bcb7701ca2d1424583c916c62de48528ff905362dd443e920121f50e0e1d383a3049253ca1b8c0e5168a122c1e48a53121646ec04994ad12810a065b1828116e62ddc072832916f60dc444b80e5168a0f2409f88fd19024a844a5810d03a235bc85c84ab16650dc65bd87f30d4204fc1b889c31612097c6f487c886e31fcc5bd86a1027e37aa194d2d518ad0a9e3c78530853b20647f1428196c604fc6ff42538f1e392a104c1910bbe0bc44a041f181ca42845a2419f8212458a0b4d30f01ed04fe3908b7b01ca33845a240fd8882461c1b18bbc81cb03f45bd81691d6e039207ec72101cb2ddc09f8b7301ca2dec0b4889706e22c7c25c819f16e203f40f58fc516e907ae2fd87f31246215c5f4883111c624bc23b86e71e85067e0728b7b06e22c7c53f8b79000e426a0a5c86f1b9904fe85880e582d2094c5bc8b77054e21645ba81f1027e0394438886f029607ac5b988c30d3a067a0f5cb7702d2225c1b88b1f0972294c3f98c571252242c0e0844905a60a3c4df849b12ca128c4738d0f04be21da0cfc8c1002e23fc92d414b83e2094c5bc82a7027e03941b88b7710d22dc442c8b750ef60a74437887114a61b540a586450d4625047ed817f033e01fc3d1419fa36a551a0a5c1f104a62de4153813f01ca07cc1b8816916ee21645ba889710d22dc414e846910e224945b186e3125624a40e0819f02964c54270832909ea184c31b88ab11a9052e03e814a833f2ddc0b4889704a624a45bc892b14a60a9c438886f0dc60b4c48281f1027e0394402892506e22c7c25c83e9161220341b1849b04120e344b2895d0ca2194c2ba90b682972ddc437887114a62d8c371828f120a0dc458f8169100a21645ba829d08d2067c1c6864d16c60dc458f8805071a038c06d838b03e605a452988f10ad608842cf827b09da1dbc0a58b7326aa4d9438c927a833f0dc41b18b1e81cb0dc458f816916ee201442c8b7510d22dc43bd829d08d221bc4388a5315e2067c21b8429262a242c0728b6302c623bc1c140e58c8a14dc4a087b7043e03920cfcb710ef605a41b88b1f0daa1d2c6e8819f258e0b44a4784230c324614a4a413f86e22c7c0b48b7704a62de4153885916ea21a45b8877b053a11a4437887103e204fc36a846b1ba2067c96387010dfa0b44a4784232a8e18648c28179292e3e2c04f81eb26924afa0cfcaf114a62d8c14086910cae18ec0cf865d226a3ae2235c13f0daa0dc40b48b7704a62de4153885916ea21a45b8829d08d207c40f98d390ef6139c272832907d2316c9a4948f0c3246147c5413f86e205a45bb825316f20a9c42c8b75053a11a40f8813f086e07cc3ad875d09ce1394353861307d218dc03f8c5a886f0dc458f816916ee201442c8b7510d22dc414e846910de21c45298af1086e2d8c140869107061d3c89a863b27b201b448289df0a42197221bc371086e2c7a234c47d02fa315c4608b72886f1dec3eb80d1086e14bcaa3837d05a2223221bc7b70cde087c06d9017071e0d8421040d180fa14dc3378ac3202e0344210413f86e205a444b825316f22ddc153886916e221645ba877b053a07c458f931508aa24ac23e843708d22d5423586230c2617842f488e710a2536c19c8415002e07ac3ad84e903ae04fc8548af10cde1d3a235c25316f20dc45bb82a710d22dc442c8b750ef60a7498a846916aa2c7c214890b10de21c440281f114a61d740f98af10e9e191429b89410f6e087c5ff44698c6a2f0a21bcb770623202c3f98b5517662dca14ecb9b163d094e0f889531232254c0f88e6308d2)))) (q (q (q (ReplayFast.packedGroup 6 0x27c1354bbf92a24ce25dec77f18d12e8647b929c8a07178c2814b9b8d423aca5bdc3e31e012de63508ee096ef1dfc9944b758942582a5b9c78123412dc63c095f689770f9c25d40ab85b202aa5b1c707217508e6440823896ab1e149bb4b4591fe559a14ac77905292cce29490c08d971b2c00846cf8d9e0042369c6d300212c7e3f987c4908b08044224b09990e2e52578c3cd15e92b3e333850b25f52aae11d94d4953f0df42104a9d8132392c961866c8aaf155c34f8d7c95172cf454f8b8294c323c468a8bf10c82167c89446218c424e6a529cb8b1cd22e0a020c0410f02345a1c2cc370709170647e8bf90e9a0b5c00b87250b8218543aa868894532e445c18b9516da4b645f44a23a7da20cc5878b7f226e2c9250fc37d1f7d282642680ab1095277e9af93a493871c944a5498f8e4a334a4aec47b143d252634886550cae039c5704621a71e17bc310921f24b2470c971491396a23e74495490f95fa2e647fc8b2b06c6512c4878b851fce1bfc06d8101071a320c6bd490f96561e3457e8b9906c61bfc34c903d0cce036c080850b071a5734a0e427d92aa13ba009c27d0025008e0118b5c91cb01040084553a6563a6c2a98d1b18690e6e1cd961491ab403c68d93d6919f23dc7f7488d872a130c64d8a6f1f650b7610682dc910b3dec160484980720c92415cb0320e62d2a407c32b271a108a402c61f0c261d62342c2d1083e108c47b837d291e2f3428286848be717cc51447b5a8f61c9a1bdc78906f516a62d685a919990a9e73282a682d305a433547a59d9a12d23c7c3d322b91d4e44f91408e9f08b489b8de50716063c41f474d8f12446a3a5c0bf1fd91d1e64d836b0b2e002440e47458ed2153a39cc7090f4a4eb2332c6650a6e2aaa39ac8f726560e5c9a74703901a0a32373c8eb2285194610f8df68c9b0c9457089871d8918960868d6e8c43040ca2646198a0a4e92307c77d1c5117ee1b485f88b6f038c78c82ef071916be6b98e368aef23fc3c08cb917c115ae1b18531939623c2289c7c50f921dbc2a4432988ea2822186d6530ea90a0647686110373043c536413f88a20dd41d383a307c6093a093c7890f0e212430b8615037246fa092c37505c1039612f87fd079615142cf836f02260eda008c0e5168a049458f830d1666049c09f80112be60a04578869d00bd00460728b4516ee049458f830d1666049c47e813f05022bc434e832916f24dec5ba80111296496ca3d40118022049458f80e5168a0f4c5bb813f061a2ccc093828115e21a741948b7900e6038c91b844106c62dcc23e928f199e263c485432991fa34c4888917d0a0e11f4609907f1a950a060928b1f06c603945a28b77061a2ccc09388fd002204fc3e78d5708522de4698894d16ea4b849728b710d3650aa112c68d07a6019c21f8f9101d60e4c477836706d2196432b851b0a1a06342cf84c513420d24119420987a63d04112412796f603945a28b770022049458f83d314a62b041b19213091644c47c88255024e2c24104832916e5082610480e5168a00440928b1f061a2ccc09f8a53176623fc5aa822516e2233c2b0837d05c10896346851b192a03ec32c8e0701c6144c501412781ca2d145bd848b1e4224b2092c0e5168a2ddc0928b0907ba0a040938b73044a2dec96a893c844b0a04093812501ca2d145848b7716e6502c5ba837511fa15dc1128b78850300440728b45024a2c245bb8b330502427454d8b79085215aa093c01101ca2d140928b0916ee191427a8b750a622dec2bb8b79024e34922bbc01101ca2d140928b0916ee11742b5c94d260e3c0c5b8453181ca2d14a238cdc89eb23fc6384225844a26145b84281966603945a283dd16ee0d245bd8fcd1f8608de46f84c2824b2ddc1408b73046e04949838b7b01ca0ca2092c23705022dcc5bb8b71024a2ccc27a88551eda313c5bd44f596e20494599828116e61d9413d8381041203945a28b7700220f2423f836b178a446472c8a9d11e104961408b730eca08dc13d8381041203945a28b77002219141ba845d098e458c09283a101b62e841f3817b15e204243488311192211f480484f5184e24bc88c83ff0b3913d65bb885510ae48045ba84d585a2398a263c21f048a2f147318d2c846f03945a28b7716f208dc1128b70846f03945a28b7716f20a045b9823716aa1a6c40c84f523f62ccc263832909a9131e1048b77027e23cc3bd84c70cfd13d642a88591da643ca11bc24901ca2d145bb801116f22014322868d09ea215411b885919122dd4599877b06ea1edc285950689eb03945a28b7716f20a045b991fb0a6222645ba877b09e914c60728b4500222ddc5bc8209100a14c41408b7308d647ec59983750d1a42fc1248a5311c62af4484842907420e9c1f380db06222bc2298c6e3088a243a27acb3316ee228426ace1f16f511ae31388a311c10c460ed8111025d0a0610480e5168a2ddc0088645027e294c5d988ff16aa0a045bc90bf06222dc43bc8e01102a0a542f8853910aa559c2078897035a238c47091e30c4e2af2188cb7700220824853428196ee004409f8bb316aa1a3447f828116e2146c69f8b750f020c4436a87051cc61c0c4be82450e9657f4234d39d0cfd0c460088b7701ca2d1469f8b75234e25345bd8311240224845998fcd085228146c48fc30376225c7ff84048623) (ReplayFast.packedGroup 6 0x1f9ca2b86d104aa1c945908b9f22fa120c59489070dba1b7c48489c3088611f41928039076516362ae85610161157659380b111f61574590858d102a178c45f87db0da23ccc1368cdf1839178e15d855d1642178c59480b10e6258b23edc8fb16e6263a3d0c8fb20f2251a2f1c2bb016223ec2ae8b210b1a20544a687791e5e4b847308cab2362320c0d08a6918d516362c688550aba2c8405885e3102606645948bff2119066640987790331178e2c688550aba2c842f1894d25c24c7c8aa92ef1a120c0c6df45e38b1a2154058855d16421de44728b29211a22fc0ba884d15261e842e385e31b7d1e8630a832b22fd16362ae8b2105762c6457f8349101a3c7c05888fb0b1a2ca4484873199be4eca2c6c94d25c210a46db455d85762c643ff84830f1a02c447d8a3f0aba2c941398adb043e1c842d68aff29f238fc44b85ff22fa16345948b1d1a4651ba2d6c721164a120c3ff878d057602c45d994170d2a403c2c6889711961f6c471805f067253fa2c6c7210f1a0aec05888fb22fa147c63f8b288abb0aec58c80b111ca22fc0208b291b824e4436c8b17163a147e3908a8117f257cc00b44838f1a02c4acb88691652010645f88fb129a4dfc0208bee86431d2c2fc42638a92278c4f4870b04c611ea072c3b304ca396453040b186420aec58c855d0b1a02c458b92711ade043447880cb990e2392058c0b1129a2f8c06540b186422c845938b2910d20aec58c8b230fda163451f88e51b822f1436c86dd0dbe11dc3cb8909125e110c169828f0b3a120c05880e515a902c61908b2316421fb45938b2910d223946e086d9163a02c472f854311fa1c848d14483864a276ca37851f001a2b52065c8e505762c64190855d164a2c8c59087ed0b1a28fc59391832b2e4f145e281f908ee018c8e78c190f42361c11885ad1342260c251859f0582056c241864106de1d2c08980ca8abb0aec5cf432d8eda22b4624432196460aec58c8a3f164e2e941968321165215745158b25211a1db4b158803120e111422185d706fe20cc3a98eb10e6128ae2ae8b1706422ca419682bb16322c9c5d2878d164628fc47288231c623ac44528b1d0c721b6409491e32216241c214828f064a23f4390885513d6276c9178a2b129651ec50f84ed0b3e08948ab865b0d1a1482515c8fd1eae3b944628ba91799229647e87210d2a19fc7728fdb0a0a1aa4963455d85762c9c1908b29147e292458c4321865a2c8c4a68f2f25c20c84592855d10aa320c0bf81a51fce1db44728b17147e2c7431c8fc08abb0c8459288e5129a3cbc98f8b1d0c7250421a1c8190f710c864a692e11e5e2c5c15d8b1910fa3d1c9778303151e0c8457f432d912e460c3bd832d129a21f4977902718850cb619691830ef62c9c59188a51146225c38688fd129611f459482bb163228fc4728b9f14562c5c7ab8343163a1b644ff89070b3a236c90d434391fa1a5433f8d790aba0df2196d1830ef6225c15d88e5068623f4390869b129645f45948c77163a393c33f8c811eae0cb49364c778db218e46a844178f5e1edc40c8a928687460c44b8343082e1dec42580b318ed105e1a1918311ca215406a8881220621fc47e8721082e47c458e4417a58e02dc55792a28687460c44b88e5082e215406a89070db20d0a20bc77b109a212c47e87210d2a252ca338417211132563eb8a1e894f2a14a4142bb9d2a129cb2582ba894f4a1c2538725192a32a60f9869d1a8d325631986a72515321e31c8cae85773a54390895111fa56a4938847d164e3f1459288e505762ca41da8d25021a1b6465742bb947e239474a8a7f126e1294b17858d16422c8c4eb8b1724e22c94a7e91831eb223c44198bd3184e3ac432082bb1ee24a4a63fd3b32865233e3bc88ce8bfb17f482b8a988bb3238c2ec88e698e707bc378875890ef1bac365435190ee0d42031c06700c51c6e3bd871a94cb15845324c7191da3c42636c63925ed00ee34b803a98d320546584c1380f6304a633c07f2c6d28263a68a08800b2164002455f9192157a56fc8ff15bd1b46b039372877f23fc1df46a980f656d200ec6a9003912f635484bc82f31aa40bc45cb8d52172a2e3c6a90b8d004636880108d9b1b34008410b82160042361c6c3002116fe2df80108de71bcc00846f78dee0042363c6c700211b26364801082db05b4008417382e600422dcc5b900211c7638e80108e2f1c5c00846f18de20042377c6ef00211bb637680108dd71bac00845c38b860042394c729002116d62da80108b8b171400845bd8b7a0042052c02b0149316e0148ca895471b64845406380c62a8a4fecc6713f9086e1e1821a988300ac71644efa39613ba532c7871d8d154e0168a64844b1b649ab403b8076154a030c061044930fe03e8c7287a70f4c7a04c358d22406a60ec77b1f450a963c082a498270c1ca7a4c059e0e3ba21c8c6a107211fd647f915288d720447c643c78fea11aa188c3c70621157e051855e97ff23ec7cd4bfd80523daa096c5dd02590ace4088f88810f0acc04341d583aa522a196c8c706592fee1e38c1c8fa71e143e94bc980562f223fbc3e7267918be40c862e8a8f1fdc2a34be187c63ec2570c02d15c12b560158ad48e6701fcaa245578e66155a5e6c7871cfd14f63bd853c877f1e0c7c340798f0201e2039c3bf00e52f0e0158cc484d7)) (q (ReplayFast.packedGroup 6 0x6ae0f985191115053e0a78f1d0786032c15a81ab155a49e20d5c2b52cee06ac1ff8d428a33254c30d888f0bda32e21ffcf1d0786032c595814f29220a6c1d58aad1ce22c8a0d5c9d7173d03ce0b68d3d035603cc2e28010856b0ad478e8b9f03e6254c30d869d1cc6254c65c8c3f0bda020215acef9078628fc78e80cb1656053cb3b949110aa09ec5cf84b916520ad41ff86a31b823a643718d7287ff0ef45cf8f1d029e0f0c0658b2b03e60ad41ff892912562ee4386847d162e1d642f68895262a4bfa1ffd1b1298624ac23e92fe856b3be4b3b8f1d0786032c59588a9165228fc0a7962f2922215413d8b9f0972241c4848193056a23a442a8f1d0786032c594814f1212241c36a8b9f292258bcad282f505be0bbc0408f9f0be23d4474c42f58bae188c0c986d503e62cac51f84b9156a37b43869174856b0bac5648351233e14644df876b07fe1e720a7d64b056a440c44095191e3a0f0c0658b2b029e0ad47e5887d2c96440c43f82f510aa3a6434e83c316523c740658b9f2c9607b4b3b8a3f16560ef45998637111211f40be892d162e1c3404b8c729667014c7568e2b1c9a53842aa8b3291130f0c5948f1d173e592c0f683bd0c6e24248f8842918e6138438e8357002d0ad678e83c301963f240a7cf1d056a3a64691814f053a3be20a7c5671e3a0f0c6918d43056a3a64b2582f5173e0ef4b3b81f30d46053c44488870c6e32e20a7c6a303e6032c5958b292b0e001459188150ef21e8c1ac83072c8a56b4270826d0a5e32ec0e880f7029d348e15a8e992c96348c88142b5878628fc78e80cb1656592c17a885504f62e7c25c83bd0c8a0ad4881887d2cee05fc0f68b291ae63be440c8da0856b3c746ba8ef910320ad26bacf1d0786032c6a18b2b2c9621545cf9677101607cc34e8d7511c224a4311870d1972567c3ac42b587863c74322964b05ea2e7c1de96771b422ab40f381ed056a2c8a6d0c69f00a63bec6d08155002e007c0d28f929b43046c77d4d459196581a318c5ed0c6d0bd66a282f48c370d641839138877723fc2b195c90c3609541dd868885eb512c78e8b9f077a592cb3b81f30c621a8c69191031a861e8c1ac830705ea1382691c07b2a3118c65cf83c314fe2ca442a8e990c62350c48391f10daa348a6bdc5c30d9518ce02988190c661a9c7568f171d9535ce4058909221635ec47146319d320f0c5cf8f1d14fe2ca4b2581f3289659dc51f827b0972208c44d95871ae635d4040959f0b9a18c4afd8ef91016349437189dd26b635ee6a682eb159135d6a25889b1e3a2e7c1de8359060e38726b9c70d1b05354640a8563023135161e182729a730204698c16d0d9934b640a869d168a23fc799826d19ed34a663b8d238b861ca639486ca9a371a8c6844d178eb218dc3068805109d342622984550f4533b634e8c0e99c323fc0448a8119fd333e3528ccd8b7a1b2a517c11b03ce50c40e5871d03ad18be35286ca856b1fccb25869f1e3a014c5cf83bd103218bc860924b0a86005c1ab8a2f0569007e760801e998b170c4254cb992a6398c3b04cb19986360a657c6eb206d25c65c48859171515961c08f1c853b295414e40c9971e032459c43ada6d22e5a14ec69712e233b41ea88191bb21df4a7086830e1a52bc1d68ced07aa20646ec877d29c214d482386d5053a32049ba429d8a6a411c42a829d258d071604485650c6e005c0e2868099571bbc3654ca78daa35d43774c8782161b3263fd1a915711e0e3c192f898ef1bb43788080983b05e40674bff82e61c7436645398ee614e25f7c8eb0c7a18ec36585a5107243dc10089b6979b1bbc9004ba98a0a40a229cc77517f906664a692e125de0c0c03f81990ef223ec42e8dbf1bae14e2547c8ff259529860b986d29457099493e49c39ac60f0408a49478efe3942442c317110922b63be852f0f5d21763bc88152b290c363419179061920d642e885b051d0ddea8f83768f431694365479582f212f407a42dda37e550416e4731813e0b7404343d181d20f447c88da120020a3c3ca89590cb11a9638e8729002d1866365949b0021178e7be8e4721f21b322d6c7850f0603da2c6c6a5194d15763c2948889db25fc19243d7969a0f5c5a54483acbe2c444088b5c863f25343d042bb80362daa14fc6d9120a0a7a139c0cb05762c9c57f880d16320d24139831f11c509ce15d8b1909062ca40658aff164e488458b858d04e6157401080b111f6215443481751a0a1864590431f81960aec19e858d1046120c5938aff101a2ca478f855d09da02c43dd8b19147e23944928907121238fc8f886d50dba1b7c22185ff163a0c94a388039063e2c822c6c2bb09062ca413980b111ca423448386d9163a58b428f93b2890709cc058855d0f0623ec4a692b31bad09ce0658aff05762c9c05888fb1632225c46588bf0e4a2c94139894d128e11f42418b212b2e39ba241d52725c109ce58c8aff069220349ad8b2881971574058856104e6120c058855d0f0623ec15d87e304aa2e7c05888cb1192005c0d688e5117e2c9444b855d09da0aec58c8a3f1cae2c5c7ab87a1129a2ca4b16908d28ea111422186dd06fe0c944dd803907660edc243810d17e6032c41a8df1058109ce0588483117e2054acb827316422c9c5e2821f0b59120e59380b10aba1e0c27688fb05762c6451f88e50b1a) (ReplayFast.packedGroup 6 0x7d6a748b3a839307d413c91010e0e11bc4a68c4f0bda1a540e441f584f244045b182790b12440444187070cca11bc22e8fe72ac20e640fa4dd791fe169a2f1c5e30cd5162613c845d0f56440438386651bae1a542c486669baf09e47f388ff0732375a13cc6ff04f1373e2e3885284f3373c8c08278899f1e64ac5427984f2133c0818dea899f09e42678deb8dfe1a8433544cf820a09e45b180810d2e1bfc82382530a4e4cac6f58df504f241f437f90470a16507489584ce9beb0b348d68087097937ae37f904716c6020434b87170bc646b436590cd1dea391a2f1c6190bc6199a6f4c8ef0d7d09e637f82789bc304346ea46178f0615842e586170cfd375ea3b88f884f309e46e7d46d280d09e68c082788ad315a44014d9b84561e62443ca051f2e24a2394c5e9155d18c601090f502f2027c75580868b7f16fc39442798d2a199c2858887283a4e6c44386950cce3f9c0828057124217cc8c68d75004213fc1828301221e23d447f83eb10360ac413c94af0146027c3868631262d221e7f3810526351996880845d110e14dc3328d9b0cdd20164d8808083eb1a5433389b120b61e24773884b11fe3c14a6481f51009372e7718bcf074d37169268dd487bb2d441ee8b1488db11b47244c498eca228c6244dbb962a2a4c6e590f083bb077455e40ef8e9603ba5d7c487175d36de57c8be915ed36865a383d70f2d35d64478d74919737fc9c588cb221135d60408e650cd606944904d43abbe51ca696c5271c2928061fb8a0094bb246448e83070d961b346068a5c9a53041414a88151c0214dc2978081013209b46f045998ef2204c2cc49ef8ef61e244f74d23a6564c9c04c48f791ee1e243c394d69a37552c30c83a89a2716f4428435f8492390c1af41cf80221b2c0e78e2e9a0f28245dd48d3abbe234c1978d0c9a0311440658d0502fa005c0b98ca099ff17143c3884a8d4f1e1468041a78d4e07cc75681a7028d33de71d829c834f069c65d4ce18b7a5452662c6391a2a341a212c8f70f0e042c2124cbb8d3e014c92e8efa9973254c1d5946926d618d463043ff819616f496280110d96073c1ff4c9585a2523c0be86c7299d31ce3bc8df4918f0b5c463884c987f3ac461f876f0bf130fe75887c50f86099c5d84b718d3a34144564b338d3a22b2157cd4d12522594495423d847a09b41574ad3847a09b41bd4a078d3a022467688ff19ed25ee1ac845305a23a4248fc77b03e61a3c0be891f08a64bfa48fc1f318ee1c4c2de931501e60202389d4db002e1c74365468f8b861aa4694408b937e281c1a5808b011e1c4a17ad0bd0f91075e6828247118205f400b81e7023605cc0eb42479a0a1e043a6884b0b8617142de817d002e4c5450f414f91523b72065c7811182331200fc3c301962c5c123801f08523c74b258b9f077a07cc0a78e990d460bd4270835719c10bd6540817c829f592c5cf81f305ea0f0c0658b171e3a1a3c5948247003e10a40a796770d3a2174434908d2922341428c881502fa005c6078c9490bb47c448387170daa403c36587590ac650a217acf1d048e2ab4b2540cbacee217474c801f07861a3c594843b08723c740658b2b048e28fcb25827b173e12e448f86e1120a2ab477c880b1ae622a456482f511d1247eb3b83c30d1e2ca478e80cb16561254123964b125a370438694911256225c696485d9e3a0f0c0658b2b092a091c0a7964b125637b444b8fc90e1a1a8c47f8a81201e1a0c2b0811b29461d52347cb9f1e3a592c0a7801f08520eae4a99139123e0d6473142479e3a0f0c0658b2b164659dc7e58247292221747384247ac96091c34783c312f62ca45cf8247075602040bf8f1d01962cacb3b8fcb174a2c8c00f8a3f09723a648858f6d13a62b4c55a497b9666350c7b18b9e87573c741e180cb16563f2c5d28b23075625ec6a143ab8ef63c741e180cb165659dc7e58ba51646007c2148a3f1d623db489e892b162e11f41d5849d0fae2c7c3e48d0f09d61dbc2a185f9017214b42dd8508848f3c741e180cb16563f2c00f8429029e2e7c1ac824706122ccc6a182d116e12cce78e83c301962cac7e58ba5164625ee646885d875624aa00fc85d292225ec00f83c31e3a032c5cf96771f9234447418b28915b022467f485d92f63c741e180cb1656217440a8fca90bb007c4bd83c31e3a032c595814f2c9622b44a380f71f9621749a2497b803e0f0c0a7964b1e3a2e7c59987e92c5e1a8c456894712f603dc5948dcf0cd52dc65dc8b169667007cb2586a3173e07cc78e83c301962cac0a783bd17722c5c5998b29125224ac6e7870d08fa1d64311967711ce3e8419c94911a361382599c95319d125ee4a986ff1231007e1e1801f16523c740658b2b2c962e7c1de81f312a625ec4eb8fc892f724ac5dc847d162e115c272463392a61bbc48f401f9d32242c36c86d52c962e7c0f9869d0e2e1d64311801f0fd23a6448586e30dc23c741e180cb165659dc51f827b173e12e44848d4d10d221c4a488ac9102a3f2c473401f9d32242c36c86d52c962e7c1e181f31e3a240c1de962d0d3a1c5c00f87590d9616f480f401f83e61a9c75692b501962ab400f8da10c6649e2445c6331b41053e0a7964a91131e5c3ce876b05de2b5228cc71f0ac6403a1ffc01726422dc215ac8a9069501be4a98bc100de25ec68983570111))) (q (q (ReplayFast.packedGroup 6 0x10a41b083a680e31c5c6554023803a008c0cf8a5f17262d2c5ad941916d2202c0388b7f082618e41d78a6f1e5a06dc5928b9f00c24c9423a84eb157a568c4cf843d098a077c07d81630a1a15720dbc01d082629bc1c39201024a2154641841b0c9e05fc471870f157901c600e819f16d2008c5ad880b16962e4c52f890300e22c9403083d304120ebc537932505a63cb42ce4071803a067c5b4802316b6202ca0c80710c7236147da86d501b648048b18855043e3e7a0cfc023003a067c383841516562d447f48b6f16c2104c40583af0c721a340308a6b0f1a0d8c6f88c2318763d645c688ff036e59ac5fe8325079e329c63d89a5085208cc49088551b0d06de1b18a6b112e227444f882d105e209420e86c10186358c4b18255051e3ccc7a58b148187030c0db8c0288271c5c20944158046226c20a880b0e291056011889b0e0e067c00e858d0e2a00746c1870d0826007c3468c371b061c3c31c829b0382226c81095bb06c6086c6f88f590b3a13ac25185f917ce038c78c86db071a3104175828e88271bbc37a89210d961b34988846108261054a3381730b6a16e41708017190e1dfc5de881f2b65163644d85948037006c5b28b1d0ece2f14117822704f1067e01183f3003a0dd403887071e5e067c30a8b5116de2d8434683af070e48041708a6b26d22e34b35876d0b1a323230ac89b0e2a185444d868d075e30dc1c38d830536480409287110e1e11f442a8c8323a6238c0bf82b9157a56fc5a44707803a57ac011889b0c2a1c1c38accdd16811c1e69f85fa8c2b226c00e859599ba2d0a038c37508ba007438b86ef179a1b2c36685e700e2223c633830502120e8434e8614804700745cb80230b2a2e5c5b58b27169a2d745cf8a6f171e0ebc5cb8a63169a4bac495836314ea44c47c8828e8b2b00745b580230c722d743468b8f0b2a0e1c9008855024a106c5c48a712b1e56fa2cacb5d0d1a59645c0851b1f6a59749f3402396ba00745b58b8f169a0fcc48187170dde1b2c366816d02e61c1c5938b9f0046320c4909311082616d4170801718ca2e2453894af06161db490181c11531008e5ae8b6b0d1a2e3c53196591702146c3b38f150992218454a80230b2a280a383cb5d179a01c442a96592bf22e0237acd311905067e22e87e9090631949a987f704920a540cf90f480e301c45e643879cc6329c125965a80471bd447880231afe0e1c7da46f5acb21e6411782270cca09e45ad8d3516d109e66c1829b113637340e082788ccb369c5b54637aa3e042487a4615aaea1174490801d0c2a050c3ac85ed0c6e18346554615a392547c64345fb968e2dfc5c291eb1701178e47d8f5711924aca2e4cb371672502c58045938c2a4e922c6c855190620cc0bf90f70b13260c14740dd81ba043c097455d86ce17ea29dc15b2a1512062409082801f07fc144800f0e160d245098c1111c6176443d44718c821bd4548445f8eaa375220ec3290912498a194c3290e290fb64358d688707171469642a7844e25fa128c8ff201e1a0c2b0855d0ea906963c385bb109505a680b8ac32c1904063328bc1034a4d2a07bcb1b0d262b9a038c16d1905007600e894d128500760b48071003a1bfc81e90470a4e03dc0808b6301021a8c1538bc10f120b3c428884d2332171c38b8dff0d9a5324a1c401d80e21bfc81e8169208e149c07b810116c61a8c1c185e3003a09421c1c08106fa4c441668df5083e1c5c51285c90d950a9e2c9858d12224c4a0e4cfc92a6905a603886a30dfe072481e8f5102020a9ca038bc102d2398423882f9067a51c43bd88512332171c31b87170eb251f4366433da0b6479c42842a780e21bfc81e80db0392007c1539271110601c437f82a70f5607247a8850b207a036c19e85370d463bbc538870d150223fc31b95bd0d050cf6938801f27ba513c1c6842b083a0a6c5a542a78dfe01c47a8850b207a1a8c0908903054e243cb2c8cb30e1a0cf49f68a710916368219ec5ad201e13fca44430f912e5212155d05d0d9505a637f940726221a8c0b482d9061d0a9e333906b0a6e1e9c98941078e1a32ca038c0710d42072400f86ff1fce036c80b8251020e49c44419271003e5214777870d1bfe3f2c7ce838d08562cdc7858b3a84a340dc82385270a162d8ca0e82510f5632cc6618a7084a34c441be8d7521fa2482083d01704a2069422f8107054d0946a038d3d00f60a9a038c6ff0b1201c47f386950cce0944805877b10fa3f6c29b81a501020be442891990b8d094633380db00ae07241f682510852069456181070a764bd47309517103655cc19e836310850946b2c81c90cce142c02b83ed003e501c4908855231a008427f8251221e23d447f881b2ae60cf41558b51170a2d845cb838316290aae26b8fcf0e1a36ac34082ab25a10716061901c80e3072400f86ff00e23f9c34a80db0cce14dc0e28429262249c43d5838d0e0e2caa0e2c07103923f9c80b81c50f5607249388fe701b6007c383888396562d447a98b3e8e0f1a545388cb3150223fc3868de6838b1bfc34a86670a6e3f6c7d4837d144a0b84aa081c480e3072400f86ff1fce1a5406d86670cca142c9ee8921085201c2332ce6b1ef116260e486ff1fce1c5c80b86cc84f3221460c41c984f24404383939b039111be4318d9a87332e5c2428b3a83bb12fc26081db03b9) (ReplayFast.packedGroup 6 0xe600e8171170a2dbc5b08b5114d652fc05d8039030e2154436886b036e0b4c5d741b78d1a0184a738b2b0c722f3205dcb61003a05c400e8b6f170a52fc1f98b5114d6240c1e48039171a061c3b2900910d6236c7b484bf072a1f048c389b880732d441e48897003a2dbc346880b14d6208c3dd878111fe52cc6f18415165616d40308363185625bc50a88bc8013008c01c8b41017606ec3d5802300722d0405d84d1003a2d0c5a681b712521c3c0dd81c10c7221f4346880b148e126c27580092a5230fc0f4850b1c0e196436a80e324022c620f4c77b10fa00745a1802f0f5e087c40f8249173e3c6458c4009804600e45a080bb037600745a18b4d09a206dc49481c10e1e126c23a89910b3a11ec386880b075e18e423e887d0d1a291c3dd8125055234145cf8b1911820d8c00b88f10012381ca7380fb0daa0b4c57582ed0d3a07a490b40098f1a208c285850d005e1ddc10f8009040a270a0dbc01d036d06ee3bd887d003a24ac44b8f9d10962134a33802f05ee0834731824d201502ee5a380bb0f562d1c05d801d16862d3428d868d1016291c24d849d037624a41f685b50c721c3ca7384a3051e20fc47182e91f3d0fb63868a9904123124a9441bb893a126c5a6801d1686291c44b8f9d114e1e0425194b311fe10546f185b50c722c64a738c2a81772d3449588a901762cb44968c9b003a2d0c28d868d148e0dac0dd83978b6a18e43888d8529ce128c3578d6d051d06ee1b5892d0dde308403881bb24fe44342e2840316323a7499784290afd02ee495801d16862d343468a47112e3e7445388a90f0223fca598de3082a2c6431c927f1daa38dc7da859d0176255a154cd0511fe1dec78993a514ca55920dbc77b10fa225c425884d2966519c731802f2016087c1544039891606dc011801d007224ac3bd887d112e2284425884d28ce00bc3d7821f05ee0834731900b0552093459b881f049235047e5424d85c231cc1cb824c855310a4900841105c238cc7e54039807224aa11bc9f911cd08263778781041252cc15442099186230400b81730d9e16f441d9312807306dc011801d07da00e41e4820908262cd450281bf1e7508260db801d00460fb401c8b57029e22845be88ff0f02295c45488a7112e08dc59a8c210e8e0ebc104423794ae52cc20a83af1bc62c84aea806122620b4a01cd6590072104c77781bf079208dc79d8b2e8aff4cac33a42378d1a237c45388a10afe130c34789e313c208da347c8dd11b638843a28d348aff000c7f28597148508de4b482370a361a3446e88db069215fc69a916d009a037c4ab46658c7216d45eb8ad109821b6c0c486568c2b20fc2ca45b58c72147482045958c562af44744039914e22a427589ad029e128c450889700720f24b2c8595165e2d641b588ff184218e420e40398792229c45484eb135a128c0a788a1112e59642ca8a4b16b21e0447f94b31cc6105431c841d11da00e428a91f48b2b1a3428d8c210c7230dc1d794e705a620fc72c8f9e8b1b061435f43ed91422d9c3c08b6516a6293c45383c911fe0fb4598836b19c644342a1814f0e8e1a4c946820887db22845b388ff0f022d945a98a4f1152229c44b96592966104c73184eb094626b420a858d083a23ac320897f07da207488c81dd11b620fc0c584c28b1b293c47680390a1e47d220ec3b311e233048e2827b1041105638b82a98dde32ac2de85c526220204643816d1a7906de011801d082a2cec0db887d2aa21dec6c48897109a212ca33802f043e0bdc6a08e63164e402c124839705c2207a0dbc41507322cec00e80231046240c5ae8b6b193636244968b811ece3cec0db81bf055110569758023003a3d9c20a892b112e1072268c77b10fa1a3c37784050e2616f4988441d8ef621f4a59884b1cc6519c8059201005e10a45fa8b26882b2dac4958b8116ba208c48181b7082652fc154441394de0cb638b86ef00e21b342de816d2622501a0dbcb8116ba0c4c4b7839511da23bc0db8d848553146c048819f14224bec8048879075e30820dbcb812cb22d745318d7f1b4e20f472c8ac4833f257445c4023803a008c0cf8b9316b62e3c59c941916d24fbc64d8b4b1e5a24ac52f8c2d06d644342ce81b70e8e145c104cbd703b906de64d8f2d1842167431c83af29ce2b420cfc023003a067c0db820908262d845b7880b20422d44b358b3f14d61eac1e4836b1cae0eec58a82a9171a0cb47588c3b12b2272c147842f07dd0eee1e48e5706d60d248788a9b04b6130c3138bd705b61672154c36b0776087c12482a8882708245b08023033e06dc44b9369113a227c47f8779167e2d443d583c906d6395c6b7825509ba3ccc2a18b1506922a6c79f825709860e5421682db078a41a42ce44058dde2482104c023033e08240db43bb8ef223fc40a83bb0106574a1e7c6db2841082644d9484836f2e5c5a6839912562d7444b841b0ef223fc0db87e90fbe3d9c12a95f4836f106c47f88b3116200745b5868d08361de444b8b3b169a3d9cafa836b221a338c12a87470a863ccc26891fe833f008c00e819f2bd6467444d829b292634fc70d419facb2008c00e8b97169a298c5ae8b3b16d60e645c0868d125a146c3b393e7043e19944308d8910c6209c459819f0c72307ca73828e833f362438686ef18421b340d681bb2872364c20284091f92)) (q (ReplayFast.packedGroup 6 0xaa41978b9d0ffe2ecc8968b3a865f0cbc5a18f9716962d341eb8b2d0ace0a6c8438499070d0cbe2b3832f07a20e2459c93ef110e0d4c538438990ae226c1c443d19676362420d8b3b110e0d4e3868bb2865f573c70d42f791d238fc1a3823085532d1caf28f7e803700242b3801d00362e4c5b78b97170a1ffc42b876705522cac89b941d162a147418a9369171a23843e1892f196d0aa600d8b510012159c00e838105ee09e65c68b9726d22e4c5c2876710ae1ffc5e2941d1a7607e403193710f8624bc11889cf21b9006e004801d055209e400d95ab07ad07ae435886d0d220d4c1e888ef1a55006e00e8009055209e41f98567065e2e7400d81eb16963c2c5c341eb88362e749f681eb168e2df4470892918ae362c4b289a9106659ac87b87c483d7106c1ee8b49163207ac31c824c87bb106c1c4c92b1e5a123c1c3c8e117d20a1428e8dac865f0fcc20d8b9d27da2d345c78b6b17022c9c5c48b9f1252132497d8f15106620c455b89e684f31a6c1f985670ab60c54b28827907ae0aecacb8f1f065e0e1c5bf8b0f10da21ac1a4822d22960a3412a80490712225c87886230b36142c3cd91db0ed61da45fe438996fe23fc3f08f6509ba1e6cace8ff10aa50e1e44d885710b60a6c7969437091e239c1428dac865f59445c78b811622218c3b3822d09923c643cd8ae101d6154a13cd651215a3c7c00d827916962dfc5928b0f25060f4c89b822d211e1454476876b17fa0e3a13cc89b29f2238c4158347286e132413c43158ab61a6c5d98b55102e1c8c0448c0f27ae36a41be92ad065e1c9c21342a98012007417b841b055233741eb42a9803a002417b841b173a0aa49f68567003a0c545b48b7f170e1e5c4708a7b125e147465b4315853611f48e982b92b7e54a217bc45d06ea0bdc735831522c60e8431b813b19f50c5617b8e6b08ba0dd416e83050e620204aab86350be201c425984bd102e093a154c009169a0aa442a82f72b550aa65a695ab08ba002434d855b05ee0aa4b288aad16aa4f5c86690f485ef4804674873b17650aa60048e6b05522e043288b8e855311741ba801d22c60e8431b813b020e385a126d0db1e2a09e2106c7ff15b63cd40fe82788037006c5b4420988ba0dd48b183a107ce18da0f4c45d06ea398c37792f11bea18c407a8636833727cc30a4061ab9e337201cc37508ba480426a87a4805f23fc234402399363cb45378a3524250026011801d00122d445b78b610d1a00e4030819b041a07a43d5842910fa2dbc268845d262218e459580fb15fa0824017821f1b79082634e877b28ce14b442594db2a2a471c3aa80890c3a1a020f4c7ab003a2dbc5b0868d041a21f42688d0508ba18e40448b2b01f62bf40dbc69d04a1066e01180390ef621f40048b9716c2142c01787af043e07a410f877b0a161ebc4058b51102a0f7458a834915660a1c3818afd04aa15c434e8adf1b76048e99582e080c3008c01c887d0f1a00740048b6f172e2d84346880b16a229ac411890300c208342148f4d162a08245c681b7167e066c31c865902462cac7f48ea11a8214ec79580e31a2a44c4007412381b610a488082490e6a0f246b7921d0982048c57e419b8ef621f400e86ef00e21c5c0dd86cd28ce066c6c041b796a200745b7868d041a10a443e8a6b09a206dc22e8639075e2cac7f480fb097e13041a383f7133e302c6a5420996de2d84346820d08523d3458a8209102a5542106c87d2016101436a904e841321f45b78b6109a2341431c8e070daa402c900842916563d3466b8b1515fa4e8c40a8a0680c3008c01c877b10fa00245cb8b610a1600bc3d7821f00c207a640f8249292e2cac731923120150186285802f043e00745b7851710fa1e344058b5114d6208c481806118e62cfc1ee8b1506923d343818395085a15c472e88e8817718a42ef88e880c31dec43e801d16de1a345a8850b005e31cc10f83dd162a0d247a68703085215c480583871b7500e601c87ab001200e459f801d02e22e145b78b9716c21a344058b5114d6008c05d8b8d030e1d946bf8209199220a42a281f903d2215453581bb15722cac030883e841321543b2868d14d6236c7b494ef0a8a2cac0dd81e98c72539c63f883e83771bbc03885bd2521055e1e48e568177002401c8b3f003a05c45c28b6f172e2d845a887bb11fe02ec346880b14d60f241b58e5702ae16d431c83bb1f6a539cae888f10e961da453c8eff107e45220abc3c91ade043472b836b0d1a29ac37787170d9a1a2434181570a861a7420184091c424a3457e8bd7062a189c088859c8177008c004803911fe1e0459f801d170a2dbc5cb8b6116a229ac41194bf112e1eec1e4836b1cae35bc4b78255117a2b8c3f38a170226150c4ab8f68807300740048171170a2dbc5cb8b610d1a2d44011803903d21eec3c081bb11fe02ec2da8639003a2dbc405868d29ce3ed45a88a6b1bc60f24243848916560d8c61580fb01c625e44c08a79022a35fc1db81f9045a09a20ddc01d02e22e140dd8b6083d32e145cb8b610d1a202c5358b8d030e1d94664882910aa21b44358d7f0a8a06dc147821f03f225647da80db17fa458c59541bb803a2dbc346878111fe02ec2da8639003a2dbc405868d29ce3ed45a88a6b07921d2c6f18b2b1a960d8c61580fb12f229e408a8d7f07120fba05dc7170411) (q (ReplayFast.packedGroup 6 0x7ae5b38b2302c62bd20e8cb6b164e058c57c41bb80a6370a0c0c0090036008c019814110fa1eac00e853d0376206474e87491b3252149928dfb18ae28f44548f9d1dae1c4459b8a5b161a10bc2168f5d26121d1c79d86d70d22043c49f41418ef621f434d90051026156c47f814111823eec60780630a66171caa5403380461eac00d8009003a00e40e8818124e2007c5388a6b16a22dbc5c98b8d167e2cac3b68c3b0c7200ca0e8c7ab0d890606004801b0072008c3d5801d030229c45b78b93171a2cfc31c923c8303092425d88190d36007437787170d9a297474d81090f66374a01cc69b1026156c3bc8bf68047006c00481d110fa1dec0118039030253243da81eb09a221f434d82132016398c382933111ea1a12109c77b262211842998c09097a1c620e8c21303a2098ca5b41d183a2084c00d8009003a20641318b6f172e2e4c5c683ad16561db43f983630f86150c288869b0dde1c5c03880630d9a23cc0b695b30a664bf2131c1d1042600242b3801d08360ab418e8a4716862d2c5a48b1918ae1db43f98363093a30ec012863b00ee098c3e1431d842656aa158c92120f61ec2156c213083654aa109c0090d36006c4098141181e14cc1be931104250746004869b003611741ba821303a252dc20d95ab16962d24a048b0283a30dd422e801d103212ec1248dd3021232448df9541144a32745168d67002e0ac40e886810b0e2ddc87a87b88427204c2ad877911fe0c5410983308553057414441eb8ef621f440c8e79204506c631a853307a106063bd887d2966213473184172b8e402a011c01b0ef621f401c80091026394c7dd85330a524c44811837d15261e9200dc0090036008c0d88b51173e0ef49978e9d27562ab45e08f9d030106c61e48022830352141ba845d240210441d0402380462d1c5a8801d1686002400d8469069a06c45dc8b2d065a4c9431c8d4d125624a40e0859d09d606045a48765267639c20c0c9e5065a00745a18a470ace1eec18a84f50a9a2c0c58c822d03020f5a0d8c023168e2d4400e8b43148e002400d834d112e3e741a9855b0f0223fc03c8b0319c60cac596884d09ea215458c927f045a44dc0a781819e32255a031c7170cfd008e0118063167e2e1400e8b6f0012006c234869b06d635bc72b810d04aa06040d88b8d0eca33242a1868118461c5a0d8ce1700f2230c04441818012006c00e802300c62cfc72b82551ade2e145b7834d0d36225c03c8b8d0e921d94451810d167e0dac53588f10c7618e44e58aa50dde1c5c03886cd035a044459586830b7a50e457e8bc708da020203cc55b22bd018e0118009003600741a687ab1dde521462b870d00c62cd45be87371add018e62b846919363cb45d98b3718963b5c1b5910d1842053c3a386910cc9008e0118b8500f22e343b2801b065a00745b7800908d20d340c08d3b1b3e3ac458a80630eca18e453588f1004a0d841b18bd112922cac57e845d098e59b20c0c023170a002400d8469003a0d3403c8b8d16de0cb42b3817b0eca18e453588f1004a0d841b1836d1656060424481eb162a0d2418e81b1098507ae22e84c722c60e8406d83e715fa1a441884181914618e46088329084e1c2c36d85150d76060c32d407980462e1400e8b6f14d6002400d8469069a156c3c084f5062a2cac58a822d2296095426e889700f2361c82681eb15f9008e00d832d001211a41a685670302008c7858b7c8047007426b8cdd18964c947968a6f09d627942ce88a11dae249c2a682a916460d8c26483d71f22352c909802312ae043c1e242a9924e22846258f2d264a29bc251837508ba0ab45868349072a20fc15442ad924e22849928f2d14de13ac4d6859d134609ec1c48691111a236c1a3911915060ab21c4c4eb12da09ec02883810c7216744d183ed0db63f1c32b967115e9060600d84f500120e248658b210e1a122c0c043898012006c18a84f50ab60d34234801d065a3cb49928a6f094627cc2ce899507e6159c8a6878109ba0954195884d25ba214c42a817f0b4a0a5c2ca83890c72147436b9618869b3d9c5c08b4d172e00241a683991936113a234c69b0fd22e742ad878117ed113e59d801d16d628143868bb317121d94209cb3b14c657d41b5910d0a610d3600d832d069a1c3c975892c869b54ac00d8009112e0d343f4906317390d369758b81003a2dac004869b0036240c209844f171211a41a68b10890f130c55d84c088d30c7412f810d198e335426b444f8036208c3dd84f5033e086c593434da5d60fcc531827b062a2e2445b87652012167404889c9138a0d3425f8395089e15ac8c3442789460f74035819a882b31fc1474411848a398a202c2ef1bb50fb625189f3107e165428e85fd0f3a1e5c3b582f6846f176411b43dd8b3a128c169883f0a3a38f21ebc63911e2157428a84fd0f361ab488943d18b7a17d21c4cb072952452a154c7ff0c720a5c0cd851d0dae1e74b2e865a8037002400e801b04f30aa45a88b9316de2e5c5c28b3f10ae1d9c1c482791d422cac7f4842b283a2f1404a838c84f32d441c08b85172e2e4c2b3941d04f21f94285862309664dc440b8b1487132e5c5c98b510ace225c9b4889d06a62c545c28b970ffe2e4c3b3885714d650745e285150a3a088c1c48e3e86a7156c1a943898c562ae44f943539b520cbe0448bb28553) (ReplayFast.packedGroup 6 0x6043ff81e907e60aec99285b5041a05043ff801f19e20d8c93f8d4d074b23c42ce84a309d6255c61587931e3108363ff8b251f92565c56d88e305d2083215dc00908ae254c37780710e2e18cc15d8bb310aa179c5ad916d22de3fc204ec0290202081c0148101058a060418f8639058a19cc388870f0ffe0024233838f077a0e943b383cb079a2c3c57b809d07550e96004846711e20d84a9283a10daa087c8cd935c871f19cc38688ff070e421c27584951e762ee44d6836b021a225c70b841c870f1ffc59c889b10ae34fc6a68386863f2da48d7829a830300a45318b6b17022e3c18f801f164e0d8c19a86390c761c5c5d9965916ba146c26488611e2a256454a8bfd0302064ca6943359e6a2e0218fc76700522dac162863902022eac59d41018012254c0808cac85f32c9c79b8b88858b00243778e408577360caee870d0f41093642b824c83d32da415d81e916390ab6843910d092a30820f4c7671e5609320c3c7690bf10406382800913ae254c0f482ac808339040044029801229fc37f86950cce142c7f380db0012254c6568d11003a007c9388041008e00a442a8f4529f9011e285869511fe011c019870d2955010600489530dfe32b493886950cce142c7f380db170201045c492fb1276534a020c6ff0d2a199c7f3800912a623fc020804783e616b43b093b9155e16042c78bf680832c9c00489530dfe32b4938801f0d2a199c7f380db00661c8c9688c4702023d12019c8ff15021a546ff8de68053513c7c18186803b002437f8e408013011c0208029001223944a692e11cc200cc023801d0012253447e91112a7a29a492a401d80520104004894d00390af64198d5b106d0796169837f175e16744d383b304b608ca0ccc70b033106a62e0884c8343231c392403390fa1dec0d4915525de231417c8032833326342ce8115205900769708e6111f629a400e8199190646c40d08c6a82c305040f290db02c223c2154cd15058a23c20f2c8ed0b6a1e3c86d876903ab2ff4373838e80830104014800904e62e7c4a688e5003a07545ce8c4b03ca49c447e91112a7a11f43da8897055223c431c866116ca3e545b342a9857a2d1c5be8b3517e244c46a082a91b250af63b28b890ed61da43b28b49166e10ac23f80d31cad07964a68be283ab0104014800904e62534472801d27da23f439091112a7a11f444b804724e2308c5b28b670fda3e542d740478012444423e894d2a7a1c8447e802904e63d5c30e85ae8083002402083a503ca00a4938831f127209cc5cf894d11ca0af431c87212a7a011c19a84af1c2e075434e88f1212210ac6a0838d0f9e55a404a8db6857b002402083a503ca00a49388273173e2534472801d149e2da45a18b6508560f1431f87212a7a2ecc44b82bb09be2dac5a988e11c660af4313822708e10f1600e8009008206521d2c94d0bc60c7a17dc50717f10bde49c938d0042171a104c78103eb0de447c41d996ce2c1ca078a7723b100a6014868b001223f44a687211b8906565b48f3516c9056e36d842f032905664c98ea282af1dec45f8175052a2134195917f0a0a048a014c029260e00220a4c25500f103960128ae0805300244a68029018725f438291a6805300244a68fab02920794627885511ca039431c802914ae2d1c5c08b7f09620f241b58c3b1be23d640ab8d6f01a610a4217842d123a1b54653874b0b521afc1fd80c281a70dac2408a9b0806057477f4029801223940728639129a3eac0a481e50052599c5a5402980122394072894d1f5605240f28c4f10aa076406986391b0a195c01481452ba219542da90ab0ffe14540c1815d02b605642cf83471d7e066a069c0090e42034a0ecc00911ca03944a68fab02920794627885507021c3406983c90c72361432b80292ba219542da8515028a1ffc6e681d92cca0dac6b7874b229206fc66c41d98ffe57443b38adb18fe26844f9862b05ed0516b338b8e81a7002447280e50c7225347d5814903ca313c1c086d50db61b5c9e9891d00fe17b421480d30eba07640fa8f67185a3a749978adb1e6a051410f8361243907d6ae884c1098a07d4b328349068e2b5456d4149989e2534472845d06ea247473182fb25e2474c8df84ad097a3072072c009129a3eac62788550702239400e8a4f16d22dac5a184df16ca1d9c56d83c9043e1d4c0a481e508fe0dac0ab91191e6a3d6407286412a7a3bfc44b9370829300244a6845d06ea052448e87252a5a398a0a4c01d168600245b58c4f10aa11741ba820922c60e8458386370292050c71f86231bf90e665f386390caa145486d87a906390e2670880ec863b18e418e434da65603d41d2432d8ece11ba18ec6571fa642aa181c9cb267506064308180835321f448c8c4303521dec426884b05f23034040402b805a00a401591db147d0ac62b3916d1a6a1d2c47588ed12ae26ac20e42ad88ba246a131c3650856428c6a042138a2e143420a41bb8c9223c20b0c36915c205820c0cf15051d050631c86db22cd00ce42885c706064ea2011d1591511006e5b4876716c90026011801b00121eac0198141030249c40dd949d04262e34a418b148427548462b95388377060401192710012006c01981410ef621f434d801d1032251c1588fbb1d861ebc2148e61122a558410f852925fa06840dd942703a207ac7198f6d1655)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239c47087170116215476c819703ae2bca0f8c01f01d659640b581f103aa1a2c01b833710d207cc42e41f1801223fc5148b5f172a2e643c0868d06c607c4156871711f22cf41be85c514c2103a075c00902d6007c0758b8317022e1489a80091706295c8a2910b1a9a49fc16995a1029e24a438783a481d705ac1268691074a18e407586d91b82298c15d840b162103ae004856714ce2e545cc8afb06c62ab44788b13202a3f3c872908f1bca3c640758ca2849b05ac1d281f103aa1b64234950883e3002461b81410b6a18e4b0d8b9517320934992821b24fe0d8c6f68399094623c46388c2a82d7002425c9279165228fc5908b2b2c5e2c9c43481f11636146c6e086e10dc63e7c48482ef11122ad413d816a83e300245908b29164e370436c83a483ab43840ea802b03e1075647681d4889f0a441eb41d591d61dac3b4805d03a910d676a88e4882f1b8428b933486d30f643469135235634ac07d88f10a1a0d9c1b4855d0b3e0c9422389fd121110565c6876514d613247fb90e1226a0a3c4ac8d9088231d9403b927f17b107c626490e1226a3fdc0f8828e881b001c59a440b900e08b426490e1226a3a9478c828f15c23ef21fec88912110fee6788c4c87db1c5c34143d7800e2cc21e8c6d922e10f1636585c5190d0eae2e28782874b1c5c5d9438f80122d1c7a48b828187088c14340afa7da354a00ec6391a561b6c36b83c10f9e0bbc292400980120e3c233801d186236547318301177e29fc685894f018624dc74a88fd0e4254f420592550c2602bc5468688871f007400482731d2a23f4390847d081616ba0f6c3e503da03fc0aa420f9ec2465c1078c96870f145c32e43358ef632542e186a8858b13ac4bf8a988413208447f820884ef12543a38bb8849b49fc1b18d4d0ffe1c3c2da81410c720e92117c78111fe23e499583790b8a158441087830b222352106d4771d3d06ee5be88a10df106ae7b68af0830f1a940b9cd7b0d9a05cc00b4101902e418a059cb35166234d459740958b8a29942844071a19a1b4a037c6cb0d9a02cca43404791fe1e04a8b88f90083158446a402992ae1e5a00ec00914fe00244eb801d012a1a2c0148b6f0d222bf43468b6100822c54004801516562e145cb8923172501060048cb900de06aa00ec00914fe007201bcb6b0d1a2d7200ec00913ae00745ce80950d1600244a993ed083600a4020803700e2011c0f9849112520eac38694690eb5011e9f68047071e1a4457a91d915c901c65c08b8f171249d45884037808200a400e80950012254c0808207006e011a020c029003a4fb404a868b0012010400f8071030e06ac19a8cb90852115c13b927103760c7a0c3c041003a025401480710012011c14882c50d22103457a959b15ed01c6345800916d60a4c34681ab19722d72020c029012a1a2c004895308ce0f8c19a80411cc6304c6174047863e1a445748f7515ed007600489d7008e594404a88ff003a08341178071070e3dd49ea4071803e1a2c004895307e6115c0389325071e1a4431c824d03e60eac52f8b7f164a2c3c264836324fe353411688f109d63c640c343ab9136360c14d870d08fa1d7c27386231ee5093657b8af3049a2b9a1c7c38f16c908be47f868b17022e3c5b58b270ece1a341b18b5d0ab6308c031420d8012254c066803787ca07cc01b401d808e0254345800912a61bfc65686670a160074106944f27aa3f3c9ed420daca22e045c78b11099a2c9a023c00913ae025402388ff045e083400f868b058a01c41c3831f0d221a3431c83ab2ba2165a1d5caf3155a2d5a1c3cb35162e2ce4a278b310ffe191c12640718012254c37780710e2e018c3ab85e117510b16345800907e6115c1488691058a18e419a8af315ce1ffc1268af6866b00240d583aa858b002403880630c66179c5d44047812a0834345800912a61bfc6568fe7008e199a117c22f05772dac149868d155a2d72117c6ff0d1600244a98f55123217cc630420d8012254caed4095801229fc04a4207971e2e2445d8b1083030dac31c815d021e434a0a2c4eb0b3a17e416986d717cd025600489d70129027644d8adb17d2577414d8d8318323cd40fd831705c60ff44f34095813a2e145cb8b9310ae00a45b78009028a007c595941d20ea02542c28ca722c105165b782c50202389c59f409d805202745ce93ed08360514625818116ca2df45bf8c391bde1f0c5e981e98382181c1814181813a00a40a28181003e07a4477864f14e20704103831f0c720ab41c342078012254c22b838f0c720aea0f4c181013a4fb4a72809d27da05140c083f31b2208320c0c029013a05141628101063e54445388711092a0e1a0a2c09d08364fb45ce802914c62dac5c08b8f028a007c59383631ede0cd401284c9045e18e431d88610b3e4fc45fe828f0dde1c5c5f7843529a505160148b6b058a040431c8145167502760148181013a007c67881e916ca2c84aea95e516fe081c5dc892b1b06126c24e83c50e1e05042ce89c907a218e47ac8df10e150f4600484b91206038c78c838d05de11321e2c00908ae254c15dc6ef123907a60148181013a007c0f488ef057619cc18f870d0c722ecc1569662857700241c7863905750e3e5b48b1d05224f820f4c1810ffe00a404e801f03d20f149388f35164a2ce493f82ad264a0e3a1e2c029013a) (ReplayFast.packedGroup 6 0x1f5c0b782d726bd056604586450392060c2b383930312056440b86a1051a32c45bf41898ffe06221c9c00902b2205c04586a1030632c45c8828d8f022a042ad8aa682b3159c0c181c90116191484f815903122c2c52b91451a3a4c942b3828d120e1b7416989f50c56238415ad27f029d0a3652b886f051e0b4c4fa862b067e25d20c4d1451a3a4c945db88691b82465436e837f05a60c944e289f513b618ac7398fa111d208b415a41598012060c84f93250ace07245338b83162640540ac8f2d069229bc275828d094616744b6804f1da2255c1b1874e82b300245c18183213e07245898923202a3f3c04586a1072650b47c090e711d623b43b587690a16379406d818f0cd21b5496382df089a06244e385cf02b10e4e0048a6710d60d8c31640cb8196583a1c5c007167503f624580fc86cf34140c341838306022c1d282ab8e2e1a54155435380122a2c5a742ab8dd60aaa1a7c907232a2ed4870890916063a946ae431b848e3414150871d02e5060e5c08183172d0c665a682b1a5d629f20c1c2690392060c8708d1d0562298cb2c821b24fe11a41a98b8f112e2fcc60a42b18012438468e8007011619140158ad916762e3c3c0821b24fe2a0434a82b1120e1b5436e82d30b3a1c3c494889706a6029c33342b191fe21544398d0505a6005c044859d0cfe1a0c38785612af64a020c1cb8103062e5a0f8cafd01b6475a0c1c1c9030609a4b2881f0855b29bc18d41f19622241c36f91950dba438414782d3045a44dc7d788eb14f249fc63d859d017a1c3c88a41898012063c533837f051e26ec4e6859f089a02f424a840912560c64161418383920ac40c196510f7600ac5608b0304360ab20c1c00905620724045864514ce47545899015169e2a2c1f98189030600245a78c5123ed062603485dd0bbe174c3cd91db11d61dac3b48ea30d7e265c05e85f8830700245378a6703e20d3c21f918f1b1e0e2c3cd80bf0306062447783671bd2130435d84f1091a1c3c66c434f801229bc5338ac5051e0c6e53a8d4f183d07c60048a67049a07c2158c1c90f7612e4b28802b04d2086c58882ad90ea3474439837f138a0d3c19282d310be08b41438e3324fe095c482859d12fe1c3c302426980122e52126c19103260e4a0f8ca010dd1072600487bb011619145948a3f16422cac0f8827b164e21a46e086d5121208dc12684b90916317c0e493b312561c343c088970d961b340b985bd0b8a05b40858a0917ba0202126c2371b8221a44848d4d0ffe01aa11bcdc110d224240c98d4d0ffe4c9436e824d05a608dc537816a849b370436e8d4d10d21ffc17782eb23fa2f1447188eb11da1da4886816b09d626cc4ab89ad0b6247141d983b7124e3cc211bc2d3156a26ac1b584952476456488c826883e300245958b21147e2ca4045864515fe201c59388691b8207a4484819303e200245948dc115fe21a44848a3f165607a46a6880700d7064c43481d511da1d9c3b5910d02d626544d489c9136a1b9403582c3089612542398f3a80471254886802283e32f6c6458e3e83d33704434890903264c9404b86dd03d22ad41478f2d14de128a0f4c7ff05de0d143ce88e90e0615c482a41d78d6220da0eac1930f3220f4177894082d716740a782851f41058631c82a8811700240458b1d16ca2db45b58bb710d22d0c0b08c99226e113c583416181162d9458e8b6b09be0f0c0048b6d163a2edc5a18869149e37040038ad921c224245988b6908920a44a328b0729522dbc75291371f5e2504169828f11d623b43b48a79264a16744f580eb9bca16c405e87110d81022e004808b01d62e0c590940300122e0c0b08129212505860048b471706295c56040eb811603ac0b088e504e605ac36c913b1b822d320b5c00911ca18e479b8b8a82c300245ce9279173e312c0eb8161176e54c45a84161a1c22d345cb8b891c8a1d9403b8aa081d7022c07588e504e62e7c0b081d50db21ffc93041618012239431c961b172a2d3c1e981610d1a2ac45af40eb811603ac0b581d50ffe2d345318ac1172d07560048b9f03aa1a340f48bb71b822d0493783a483d32d3401b913b074905ae004808b01d62e7c3dd8a672c362e545cc8b4f09920f4c7968c5106c6484c93f8c9b1f22128c048828f135e423c13440eb803e00245948b2710d2022c58c8b2b147e370436c8f2d2b7624ac44b88ff074a0ac458d408b811603ac0048b8311ca1b644838fc51db103ae0b5808b04e603ac47286d91b8218e417c40eb9f8a03aa0b5c937011503ae00496330869022e00484b902d603ac5ce808b03d2295c5c18b5717022e145be868d299a368c89a9145221624ac192806d07ee0b4c0e0896d141a267c95781f112c22594ad08c3f0afa151c02683c301b907c649581c10d1a023c842831b11ce2c7c3e48e890a9507a6075816b003e07a2045c00901d62e740b584b90ace007c0f48a5717062e045c28b7d226a451488594cd18ae0b4c49481c103e225844b295a10f92239c85a825f011507c60479085046d07a65ce84b91896075c20a8363226a4384205927f22b23f445c4886922160b4c564814f11c5075e0048b9d18964ac45cc8b8b278a24acb2689290eca07a2075c009097207c45c28b8301d659640b58b57226a2e048a28a5722160b4c4ce92af000e2cd46a6927f2b42053c31393251252)) (q (ReplayFast.packedGroup 6 0x9cc07587ed11fa1c847e286950cfe4d847ca40eb8012239449286451716296c5ce8b89176e21a46e0839916921b7c0038ad912a243844848b37170e10a4252868711ea0d8c20f816905ae0b4413d939906b62efca3d402b8012004c0458645005609ec0758b9d24f2312c0b78227172e0c4c0c49576844f1d9487088691b8246dc8828909107a089c0c984ed1ab90626004816f0c8a2e746258ad9000e56dc86b8b8f03121bac38b81870d960b5c25085c50b7a0c6e1be960483132e74870818882df00243228b9d18962b6400395b721c209ec5c48b8d170e2edc4348dc12aee24240c9816f1282075464585cd0ec63e84474889706a2332c4de85c50b8629e40be8f13017105be5c48dc1173a21a44848193171a2edc8708c4b04f60e640b743138fda2b5c722876529960c4c46f848f01263ca424343138fda1d9403b8ad71fa2024422289c51b66242a182ca5b15810c06388849d1259096612c825d8876294212ccac70fda1d9403b8bd9045b1254526413d8daa2b3a075c00900262ca40048b8b0fda1d945cc8ad700ee299c5ca92b118ae24a40e084eb15320d8c7588f2680570964015801301d62e3458a822d220a2e5a075c08b0c8a004c982802b027a208c12c8c4b01d6435c588822d1fe6142c34a825d0dd6199a12ed0e1260a06266258d1d082103ae8708b89161a21a46e0822d1d4a09344a0828f264a03ac0c442598012004c93c41839fea2964147413d8056004c0458645027a3b649f69305226e28ec56c8b0e827b3b640098b2b16462c9457f929f278a24a4511825d04b24bec5438909182a24ac1fa89e6805700240098b8b0eca2c4c95891d8802700ac009813d00122e0c45f82730116001c28f8b34827b00ac0098273126e0e3a015c01304e6022c322813d0ffe00ac0c18bb7000e2b641809465117e147c59640ad91f6205c05684ad0fb50c0649b8b4a85571e0447d917f28ae095439285828307002409e87ff0056004c139808b03060aac1809465117e2d3c640851f021a548c6a54301801209ec47287bb2c661e641138d9111de190431f8c81021a358c8628efe85570024045942328ca22fc5a7851f1902189459e41f18f0245fca2b82550af2263a0c1c00911f609cc589901512462e44a328781117e2d3c1a9914b04aa45fc3ef88210aaa15641be81599eae39da09ec13d04d2004c139808b02b21fa4b2c8183126e2ed45a641c78e4237fa0c1c8fb11ca215476c81750f0222fc5b980ad2b961f6c3ee8725038e15545cd85c682b309cc322800700562b645c78b3b117e147a09ed65104d2004c139808b0c8a00ac56c813d176a2e3ca328b4c827b3b64a328b11169a08b434a8f22802700243dd808b0392060c09e8b99170a2edc3ff88691b82001c8a28909089205642eb85db1d4a20f47d088e90f3a23b41898013069626f41d98d63131606f424f415980122e648a2864514d61ffc56c8dc10daa2edc43487bb051e05641b1816982d23b6c471416986fe28744b78ac91d7a22f20acca6b045a3e0489b850b11da29e46f28ed103e104f618d82ab02b2060c0e4839307a60d3c3f4961d081a002404583830d421e043758bff06ce0a84ad28407027a4b24665830705a20c0418281690b861caa1a7c3d314ae0e4c04581590dd60c6c13d82ab030607243228007228a2cd45ff80cb10aa241c5da89090892322caea834f11c10f4e0ac831b04f60aac0c181c9011619145db87ff10d2370414b9145121211246458fa111d222a4453835112ea26f21c9c08b0c8a07240c1815905560c6c1c98a572bca0f4c1d2961c87a70024a11890711c2175c8a28d5d28650e4e004942304f62edc3ff8dc1052e4514a1981d51aba23b42eb8fa1069f23a445488a706a24434815431b80120aac04581590306072432286eb07261e0418d85c50b7e1b2c008871d0542005c42588532b4a0b5c912431b80121e048a28fcf0636295c59a8bff06fa0a840658855176a241c4848b471aba17341e9431b80121e0484f91451f9e21a46e09195069e24246ae85cd0bae3a944708b01112e0c6c1be83d3999622542e1817d14150e4e004909f228a022c32294232866542414b84491aba322c2ed88e12506579219fc009067e299c25c8363221a38cc63d859d031e0b4c316906e8557056404583930ace0aaa1e1c00917062e449ef89352bba360c14d83170c063bc40e08e12872700240ac83a516bd0ad615788e682df0b4c4df82b482b305bc0c181592cb2072404583c3176e0e4a1e1c18302de0e640e491451a3a4c9452b828f2baa353488684a2873321bc9024393a28a3474992864510d237040c491950dba2b64169828f137e03ac15ac351056a238a075c9eb232a08b489b8faf148223ac4768a7901d6128a0b7c0090392022c0b78b4f0d2a23fc2458c5f18ea38da0b7c0090306056404e816f01161a5447f8a8104c22cf4146839311861f44044867e872700240458781014e0e4cad280470be609449c0861b01010e4e54088ff0f0234145b8884d011200cc1688fa4851b23fc6078b7306fa022400b868325020b649e54261892a4164496409d80122e0c5c895dd1b061ad404e416f801205645c181832cb20724045882116264054a308923172205bc1308b4f02420d24796848b111905be3c086951502303c553817d06fa38cc2148421083e) (ReplayFast.packedGroup 6 0x358c687859d021e256c536428982be2be45c48b270002159458887fb0056298c25c81c506c6097c6b58d151ac60434088810f19022e5c85a913d14da13ac55488eb13ca11ac81d41c58dd640dc2d6415f82422e2459380010aca2c443fd802b07160454531869d06c6097c6b59483180e358c23e810d037a057c5b5858f11ca1c5c5cb8681227a343c2a184750b3a1f1c4c882d311d64114370865682bf1a7464085a11a124fc403d82d1110252c43424001803e09ec08a8b27171212e40038b3b038a057c1488b2714c6163c4728b97226a2be4015878d06c644f493f82f100021fe420b84e9092d00061e0927f227a0d8c89a80e909ca334445a8607000223ac31e863b0f9609947b88232800344d40748d2b0cb223c43708001051113a645a80771d6223ac3b78a390c61139623a84eb133e25b40f0920882bf057c5cb816992a2250a0afc1c515f22c9c08a80070056298c5c484b90d2a33dc1b1913d24fe31945ae8e0f05e216b485a8d1508ea13ac2ce8999133e0b4c0f086dd01ba241c0b4815f0ba61af2037c6eb00dd07165938115000e2cec531812103e60fa40e28b9711ca25442528c4d09ca13a45b5845306ae1c9483b41c5971200ac5938115000e2cec53181c50522163c22a8b8f0eda106c89e91350e2e15bc6328c330bb111561f481f3123e22048818c7708aa03ca2b7c3e903e619420e2cb27000e2cec0158b89180e2c9c93f913d0d4619141f481f3024209ec32490b50b423424048847525fe269c4c4847d0c3504565938b890d1619942b28b11071600ac08a8af905261a4c5ae8fe1206a1bac37e8701258e2b0c8548c811dea2e5c2e388bb0d522e3a08acb270716045484c8b96822b04845c48b270cca15941c58b110ff600ac53184b911762e3c13a836304be35aca418c07227a49fc6b18d0f08ea13ac2ce8aa9132225b4169828b050e013c2b7821f0ace1ff43e4837b006e04544758927038a166a332c01f0d1600ac32381f30cca19a467b8d47172d19a6015864707d207cc3458b270cca1684003807f00f60d6459d931509c211f4538910312f5199632383e903e600dc328c819111632ea324c71703e61bac2d08bff0eb21b2c5ba860d002d191e3458af905261a4c67b8b5c8c671a5c67b41a191fa147c33e877b01aa0682318c37f064a269c1198ed10bf118b61328eb1076e044460842f1888e24241788d208adb15b4473461d8db22f9c0b042b585a62b2415a461b86c6007c015878d01de0ecca698c7b04ca111c119461585f2315c134461396462c9c7b68b1687af04a41eb4605800e2cda2cacd1d0b2a16421ebc3d7163917f62ee8443197d17d60c1859d0bba174c4ca96188be70be45b3913b169117b661a89d28baf0a442eb45cf8b9e47ea280cb1724e212548ac85008bc749fc10d8c208bb3241c41886d50f41175e58388bb16d10cd6376833518ed173e8fb8c39197d1736a8981b28b83102c49545af8ff61fe458245ad8dd61a54037c71700dd166e37586950e2e2b2c0374595843649fc53a90af0945164668c9205051d163e36c86391a5631322c3c8bb15c90f5e1eb831a8b0b2c949e787431695160e37b80808b0309bc46184a105ae45ca2bfca751d5e128a004c00912e115f60048b088af30024adb456b8012548a2aec00914a5154e0048a2884fb002413e454d801236e22a5c0092b4914f60048dae8a77002449a4531801254ba292c0092561147e0049360814f0024053451d80125372101c00904050876004821c8a0f00248fc45058012314227ec0092a6113d60049120822f002408b44ed801249ba273c00918d9137600492d889ab0024aa144d18012323a23cc00908f11336004963282ef00240bb44c9801258b2263c0092c8d12ce004964c89630024b3f44af801239d224cc009200d121e00493ea890300243f744718012585a237c0092b1911b6004961e88d30024b0d44678012371a230c0092b0d1176004903e88af0024a9d444f8012372221ac00927bd1056004942288230024397440d80123692205c00929310f4e004946287730024a064393801239521c7c00914cd0e0e004895486b700245c8435380122d3a1a7c00916510d2e0048afa863700245b642f980122e2a153c009173109360048b5e844f00245c141b380122c4a0c4c0091679022e43a8cf4810b06cc828402b8012004c0158b7d17062e04590914514ae2e7404288e5073234741698189168e2ed4a0186ab01161a5464087211afa0434aea8543076e48dc3e1825f17850626004808500562e0c590800721322cd2042c00900562e0c590801316fa2e040038b35228a295c0458645170a5334002892916fe1c340c48b47010a3cb45da86d510de060c43b894102e61b342e283b9049a042ca1b821f0f1209aa0c4c00916fa2e045c294cd18ae2e0c49481c10e1a00145bf847d000e2cd48a2816f073234749928d4d2b4105be375887702e617142de82d7063505a60b28c3f124e0eca075c96f04ce34ea015c0130116191401588e504e603ac3f681691896062468e822721c22d345da8873064a1a5479182a702dd0626004808b002600ac13980eb0fda1c8434a8c811afa04342a18cc9040611f471b41698116004c015827301d619144a8816911fa1c84ad487ed000e312c59d87ed044d05be79c82f882d30024015808b0026))) (q (q (ReplayFast.packedGroup 6 0x6760008b2714c62e5c1b1819d034e2be41e88b6b0d2a001c59d82f10b2a011c5c741a7972e067400080130242069ca4e807b16d6027e1fd88ab006d01ee34e81f311fe295454085a11a1201640be88ad00f60b2404f8423097a05e4956942e834f1a74090819d164e000400988ff07d22ab46a881a7006e0fec5b541a78d3a07cc2d08007115a2dd459d419d964e0d8c531800100261e3447f84b9074a1c5c0038b5d1676062c57c80330d262dac0e885e301d244d4214844708fa126c24e83c1036e0fdc169899f0b3a03bc9578285162204bc40a8197021a225c34489290a86180c0d3819c836f1b841c341a7912e298c19283f7134a267c11992af03fe07ec09a88390ae62e3c32e82a10daa2ffa0cec21f0d261e342ba850b09e6145c3dc863110aa07fc483864b06d1065e40a88ff0da21a9cb038b45143e4d7a0c5c717036d05be31c81290bda47c20a5ca3f1f9251d426490330dbe2ad2077c0e90866065a019c7170dd600cc88340dd91fe1de434c8261031248bca448251157e1b0c70440aba64a0e6424b4009a28a0454885814f056900060779099000200240d9826905f20d3c055834b0fe60e3c29282a7125224ac0e083d906c6097c50c8d0f0372358a004c0ef04f6000413482f9069e02ac1a583d900561fcc1c784b9213214941538929125607041b1821b1d62002431981c5049a42d468a86930b3a128c385899b01ba430c0c592ae801324ac1a7834b07b224a40e0802b0f1a09a41c7831b0a0e1f3c00e82ef153208cc14289a513820022077c001069e06241b280ef11ca000413482f90fe623f43908fc506b6135461d85430c7219fc34a831a81df0004064c5250b820a9a055c0c921320004134834f015615940d982f90fe6149415389290e1a1a7412f82f51ac503260008269015606cc17c83d328163f141ad40ab8156426400082a70a4a0324055812104d20be43f9834f071e007c62b892906c611f40e0849b1d6203bc126805106361a340a58d15264a05040cc85b70289052e22a8a990c0e1352028c69d1a120142077c6330add032600f802a815700040c481f3000209a417c869d003e00ac7b682a712a217ac1f48633034d023e4b986bb02ba167a000c01f00010026176835111cd000600084b9001228fc0588ba516462cac7e5800518ae24a40e0808f07324c9489e8eb10b3a13ac4bf89b3188a002c1698d9f0dbe1dbc48585b10b19002e89e84a313e626f42ce89b309d63ac44bf8399000a052c1a886df11ce242c3158185187e1afc00585b0811f0024591800101622cac5d28fcb0192315c49481c1011e2bfc89e90d8811f315c23e8005164a24a4386816f163a442c0e08a3f005612e413d845515ce44f454c828500ee0bb44758c35056900260008009011e032484c8b8d06c60e649928bd5228a353493f8f5c811f032484c800907e6000425c87f30732451468e80ab01de2c548778a6b04be0b4c1b183b313a2278c0de849f033a023c7678a1b0f9215b428940ef9a3a45141cc88a1264a24a43888363227a317424b40ab9a3a45141cc909900561e3413d80ab14d60c941b18d1505122bf4077856f16de2d84346861c81df1a7468480ee85130d8c16987f30c5a18c2077c69519ee191413d878d024207cc0288d4708fa29ac1bf83f706c6269c4c483b301de0994120c23318f502ae13d8d1d073212e48a2838a80a31a540f983e925fe1682004c0c90056000447287170482296c5c68051161a20346b58d4d180e49fc610847d00121dec0b78b67221604547ae814f055e17dc99688552a2a16f42e2837d262a107c055842083d7114c64a87d7190d00264728b8d170e193c004913280a309041b188e5171a296c0158001097209ec14481c515ea07ac5b3869101d2112422385e3093a126c885811512d626740a792af056a04d44058050851309ec12088e5171a296c064802b000212e41f4869d08aa192420d8b8716ce15bc00491351ae62d62120c717019223941f9802b000212e43f99145051209045358b1521de105c12f83632906301c08681bd08fa06740b78d9f20be1f245b7876f0a86442c08a8681051e2674345869d0b3e078406e8afc84831fcc25c80051142315c494847d09220d0412081c48923315c3f988a1125207048a2910b226a0d8c24d8c5d153228840a54341838254dc687849b1531090634e871702de1bac2d08491159609043b194c0851300048a287f30e2e0324472802b0f1a09ec1448a6b06c6301c20b8455038a2bf45b783c1221604541bf862d0681105e47283ad28762e4c3b685d8851309ec8a284b905120714148910b226a0e2e1b18c5d02950a26002827b228a12e41f4869d08aa192452f85d7180e442c0a5415fa8763bdc5c94115a28a442c89a82d28193032405886131655032600080c9000e45145138b371602045468e839905a649c42e4825f29063f146b18b3f037a42d439f4115800e2cdc3f98b0111ca2cfc4508c571252070412f8d4d1a5d0326000827b022a181493884b90fe60e645ea8007228a289c0a58b3f1f8a032445788591132449a0a5c7f31142353415a411584f6000425c860524e223943f98bd5000e45145138b3f1a9a544493f88a11532052c15a400182be2be45c48b270002159458887fb022a298c1448b6b01d2163c77688e5172e0d8c12f9123227a) (ReplayFast.packedGroup 6 0x3045d8413580022e7c09780fb05f201ec05883632026239468a838f0056208c45281890ad60e4c131874b04ca26da052cbc3014904be03d80b106c603ec2208fac81f700045cf802b0f1a01ec05888e506a62d245a68a4706c60e645ea9145064a276c07d8b4309da18740b0868d01c6331207dc00106a62d245a687f3173e01ec0588007228a291c1b18bd511ca0e64147898301ee2d2c59688a5005503de44c88592b7e22bc75882c081730be403d80b10a3e135426887bf1b21021e472913b16d501ee0008b9f00561e3403d82a716562e345cb8a6b16a21fcc220836307de242c7198bd5228a2ed4809886f01d20c941698eb1134a1674119825f02ce43c203dc087017203dc03d812f00f602e407d8086825f00045cf8b49168606e424840f780f602e4043869501ee03ee785830480f700045cf80b9010e298c03d40f780022e7c05c808700560e0c5a68f9d125208f438686eb195e517443b40e99c461aac0c682d281bb19fc2a184d4817300042828614810f000459195bb254901ee000831880a3114c4bb403391fe1bac34a8033245e2afa026c6ed10fe06c2013c7170ef6004c03f86a9110217142e1817d03d5004e38b8c77199a34e2000c013126e0002009c01f004e09a402681b3054e0d3c1c7836324fe3534028831b00f64c9431c80130696141c34880fb045208840a084f30289004e0138269009a06cc1538d4d069e49fc406807b264a1674028831b0c723f3c00080130ef20e3c0f9869d1156093402c868d075e0504169834504520cfc63d8703050e188c06d857104aa0534703867b27e901ee0138051063609a402681b3054e35341a7927f101a3f3c1e9800109720e940c5824d26de0d2c283804b0f9e08a409a95c113921132028c02704d201340d982a71a9a0d3c93f8363101a0f4c00080130f1a1eec322869514aa0934028807b264a0d2c2ce84eb0d26012c4ec89e51ebe18a4023835b1eb2153c291857a80a30374019404d804e0d3c0008269054e004c1b1838f00720934405927f1a9a014418d868d010e4c940a08c23075e167425182d312d201341a5850705de058a026c31b0072093447f881504f60e3c090869d043633b408c804d036e2dcc2a1857b01720d6c28687750331021e0138001002600e4126805106361a3413482a7101635341a7927f06c62054610847d0816062c1a5850702c6087c2148197112e24a454c82851b9a181c91f857480a3009c000801311fe0a9c40a87790d2a303c13094890311009e00f80010972004c0ce8051004e07dc51f8b2b15ce03a402a8aff101a025c1cc8b170296353404380f71636012c0bf812f01561b7c0d3408791fe1a6c40990050b32168c60782a105b24c541be808681d32b9c51f8001002612e404b8399162e03a40b7829081d3000401c88150ef21a545408d09051a3d3ca3a86d501d107de0138051033a000400988ff097208f457e833314d62d841e8869306c62dbc1cc8bd50d2a001c8a28b3f05a626740f081f9162a012c0fb41f9833a0144013823d15fa0f445b786950002004c1998007167e34245408779102a0a347a78b931d0e03a20fbccf90266036c08691070d061cf404440e980021a54607837d150205f447f8035083e57a400b402780a2067400083a500660cdc678802716562c6c5738b1d1a9a202c88580e915fe012c097813502fe0b4c37181a7ab82242a0bfc871068a24241778f08825f237c6ac40e98002004c0288033074a0cdc0138b2b15ce14040ce8b1d22162c6c4058d4d19e21de425c827b025e24a449580e9038211f40bf86e301ce2a64a3a890b0cba17dc5698581220610a42858017012a287a097c00111fe225c7e49607048e061c4408c7681d3353462282b4804f0004009805100660e9419b8cf10e2e06743c688ff0972001c8a2802715fa2d845b78b3f01d21f3c1e08363180e04548858429133a0c940f080ef134a04bc119810d03ee07e434483b30ac211f40858a9e804f0cdc8a2800719e2000400984b9004e120c93f8d4d180e069c08a8009133a053c2ce92af12520abc6e688e710aa216414482b301de2bdc19a836685672bb47ec8d5507810a2657480ef165d069e19b8aef160e2d4c025813505a621bc31489070bb60aca09ac14f0b3a42044944027866e451467884b904f6069c4058aed16a63f641b18e0f022a442c4ce8027255e04d20d3c27b000e12e414481a705210a2659881a7a4fe3534603800880a3067400080130972069c4558289147e2cac58d8399012e2c5c0288b1d0c721b648f881290d1a50144e942898002004c45581a7033a08f45358b6106c60e645ea8007228a2cfc03683f713e226640288b6f0c721b6434686551a4a195c2798ea304ff4d045514051950201ec0be8050847b451468e8c7d1a9a49fc055421b902a2ab49d18a06837b04548f88d4d24fe235c857859c83731b6431c93251fbe04546a6927f0b39069e34e81210002004c47f806307da15842b18755115a06dc0d38b2b15fe40349178b16834f00040d3800703162cfa0d3c001074a004c47f869d00c615841f687550ac622b40db848318fa07cc0d3830b021a06747e781b9031649fc6b18b2f160251e408a814f0b3a24a4157908104fe239a0dcc8ff03e60e940d3818b02a106de1f4881506ae08f20d3c7170d3a1bac7a887290eb1)) (q (ReplayFast.packedGroup 6 0x1dc04f402b80562df45c28b3514ae00e4019c49506d6030c6f6402b803e01cc5c68b6f14d62cfc019802a80e7007c03b8a5b166e2d9c06b80b5158e01cc04b8c4c81af00045b394c70d22006457a40b5966e12541b580b50187456464d80c280ef007c3b287ed21ae312c90680770af2096406b84950825038e2cb82652475035e8d7836b22b5034600381291d2e455a063c00116620544348801915d1030e8868a9881832d9462b8c8901261b842e740b996ce10c464480930dc22b1c5028d89276e2f9425f40738d2218e436c91572ba2037c4a4402b8eca1fb47fb89070db21fb43b294cb120e242497d843b1aba145414795e318fd007e00f802b05f206242e682a68057007c9828695189600ac5c68749167e2e1458a8c0500e612e41b5876504be3fec5f880eb076e367c47884930c1213e40638aa909d6030c2fc402b803e4c14625802b0af2025c1168039161a02d4806836b177248ec79d870f22b2067c12b810f0b3a3d64385402b80024c1434a86eb0e2e19ac333850b0af200ac43b8ccd20b61714366811d04a63a6ca1c823f059e1e247f540b1a41a3fec0c1401f803e027e17c82a7044e1d943f68189071e349c03b836b1bda48ec88688f104ca0b12043c001048a08ec9638804803f2e7434a801f00f72e345c28b9700e73704434813c803f312c2bc801f012e2e2401cc22d04b242d4a46836b092a48ec3a38d150545007e2bc8b9d0d2a1bac333850b003e2e3484992fb006721a45cb401f8d2a1bac333850b0056007c218837080573b649f6879727f1007e00086eb0e2e21dc66685c50e5a55da00ec6f32175003e000810327361bdc3798b7a80131bcc66740078702000600f8001000e2c64593800f15fe0d241398b2b1e5a0d3c51f95bb01264a3c64d892d0986237c004400f801e001c0008273039220545938b2b16323cb41a78a3f11fe56ec4958093251e326c49688972c0e1b44353935f035a00260558a98800f001c1348001173e00ac0078039000e01cc18d8009054e239431c836304d200041a9838f173e00ac3c688f11f22007412683af00663d2c147807b0ee637c429c859f18f6021c44e862721e1021e14781e50226258a03dc38f05a6285c13d826900020d4c00787bb1cba45242388e3f0bfe22f2019c00700120a9c47280730636000400e824d075e2e7c1a983631f2218e4478838f00561e340d9803300f610f419289a5010e0d6c6f885390481021e00788ff1a8a22fc0f88ad317f24d7a03dc00f11fe00045cf802b000e002415381b31a8a01cc18d835306c6409410d834a8067001c1b1800106a62e7c015878d001e1eec0c4856b072610ac019401d80022e7c003807306360d4c1b18f9100120a9c472863911e2003c47f838f00561de43c688130ab622ac87f87e30696141c1ad82551a5607fc3b98d630dae00740878bc88073202c01c824c80e701cc0008b9f0056001c00788ff00120a9c47288a519be48bc2af852f1c123d5c2e584af0bca3d440684073800e0d8c0008b9f04d200ac00783530f1a1eec0c4856b072610ac54d8033a25e3502004c00f11fe001c0008b9f04d200ac1a989250916484c495829b04aa225c1ad83bf1e663b941e9400780f600cc00788ff0012001c2208001173e00ac4858bb526f6215403988e50db20f5c5b488bf1a0a1d345fc89de80e7215436a800f16de01cca1d86d906cd01ee0038001173e00ac3c6800f0f7603f2019c009000e11040008b9f0056003c5b5803306c62e5c6ab81d1013e2392004c009000e00045cf9271088234dc4854073972e29ac5248b3e806724940038001173e298c158400980022e7c015800f000e1104170836106fa242c1c6852f0daa4122003c001173e00ac0078b4d148e0024406880b16062d0452a8b43006613b40038b2d037a2d4469280ad169500ce000800f169a002440583a5168100260008b4d001e2e7c0158779000e2cb4019800909da08f44838d2516a221545a588fb02ea231c45f898f0e9a164c7ab400980022e7c5a68a4700662d0c08a899d000e2cb41b18bd50056003c4728b511a9a49fc004814f0b3a09ec15785f711fe29cc9968b4110aa2164077858516e22baa019c001173e001c5968b4d005600cc11e8b51001e23ec0008b4d114a337c9178b4b0abe382469289dd1eae172c36a842928e20342019c001173e00ac007800700662cb2007c07b00022e7c015807305f209a43f988e501820c6c31c80fb016202e43bd80d50f1a0d8c61d8d1511e2003c2158189118e23f404383af0dae0934695869b069602962ab88ac810f01cc03d80b101f600045cf802b0f1a0be413480c106360d8c472863918763454478800f0856062421e87711f221fcc1c78e5d17fa0c9463d89a50466520c6c3847d0341003e3b883630fe60e3c71983ef071a038c385800f1822035a039c0c1000201ec05888e50be601ec05880fb088203040008b9f00561e3447280870fe60e6448586d90dbe293c8a28bb5246e01cc1b180e9014a34545e4825f1849021e07d80c100f6021c05840c1825e09a407d807b01620be41b188e51a2a1fcc1c78001173e00ac060842b087a10fc0c488a50a3e0d6c05c8eb10c8216a42cf8835098d03060008b9f025e03ec17c807b01620d8c13490130fe60e3c015838d07de036c1ea824d026a147c26a80b91d62) (q (ReplayFast.packedGroup 6 0x5941a987210d3a37846b740e991ca18e42ae40e782ce04d40748163066e28dc00f88e502de0e6408988fd01f21b6431c81290cae48ac22b93f3120e039c06f82f3064a0f6c0b040f9826a058c00f88e501f205ba0b3c13501d2007c4728163024204f41cc81670db218e40948fdf1a4a4fcc48382f302fe41c46448acd06d60c945a089eb05521a34112865682ff001c09486d9120e0bcc31c8b2d02a2478c32b83f700da26244f8822501d9059e00f88e502c604d4074812101f204f601b814c81d3000400f88e502c604d40b781130e421a6c74d80e9103203e436c80012456241c3bd962081f3400c5a140e9803e1c8447e81350226058c472813d02ce04d40bf801f11ca0e640b18b4316ce293c59891fb08620d24644906d01d2131436a80f921e105fe09a8163003e23940b7cb6b0db240e20b3c6d9130a48aa0a3c2d3146104d60898163003e239425c816f028e0cdc51b817f02ce0e64000906d066e319425c88e51f8a060c36c91570252349406d842915ee2e1c9e0813483072d9c5b48a770962502c457935b0dbe2b220bfcb3b15f22d745b588e51f8a00e45c74147803e3f140a3801f02c6044c0b788e502fe0e6483681830db218e47ef90711a4a0c9457b8b8706d60604154418380022da40ec89dd085200fa0bfc163003e239459891f31671051e00f8163028d05be00f816582ca32a20b3c163003e23940a88b310296057e36c8871120d051e4728b3b16d618e41b58fc52a05044e0b1801f11ca044c9ff86d909da2cc45b2939116d5044e00f8fc5028e007c0b18b9d02ce12e40af816f20da312c4728399082a4fb4a19950902261e5c21d86d913da0b4c5b38b5314ee2eb20a3c01f1f8a1f540a3416f82c6007c0b3895111ca1a6c7e284152a121b5436c922d16ce2da4311880282cf058c00f88e517022e2459d889116d5059600a800082c7007c0b1816502ce05bc0bbc00111fa1a5464082fd0f4601fc557817724561b540e9853c82ef000447e871a82df00040b28e0502c64e6c0618c6e82cf05940b18535206e000436a92c72c4a48aa0b2c163003e23945ce8c4b27fe1b5436e86df28a205940b7886902ee41b40b3939106d60b4c1928b490c5a1d947934177966e25140bb416f96762d340b4c6251901059e575939115e505969cd800082c705a400f415f973a007c472839918962cdc59a92690eca370448486df0091057600093c104920f8c3078d22829b298c6268b6a8297290c59d8b31221603420a2c00102061a649cd938f10821b542f7950923ce51ec053411186d632941da811102c90506288831a827b2c1c580929b160500e636c86391be20a0c4338038826b0dac5878b5b16d2097c36c86390cae06048d581611c2211ac07382e9064904be08e91f11661047648391fb09d904563518ddd23b9044e59a929516c903ee15f88368093001c59a94cb1569007e024801f05f2113c153401f8092007c077ca6b167e2d445248b96803f012400f849880e72d9c3488af4803f01243d58913003e1e3462b8b3b14c601ca047ce7b0eb90126064801f00922e345358b3f01de2e5c1cc906d01f6208c0898b6f0db218e4566907113d60c941b58d1511e205843b8815d011e4d04922411381f601be03780c380021a5417e8df30186027c40f40fb971a2e5ca1d8b93075a241c48495bf1dee1db41fc86b111e103be0248b3f171a2e5c00f80ef16de41c4535906d22160c941698acd06d61fcc3c680fb16c203f458a8547094d03f638b8b9714d62e3425c827b01fa1bb4666943b17260eb447188af159103f60008b9726664aac90c932b01fa16942e2815e81fb1c5c30c86d30de20424933916881f700044ed87f314d6159c00a8afd0d2218b44ac88f10ede14845e585f881df000465786eb273616b2075c00103e60f9467340c38a6e01fc3bd887f0722030a071c0010b8a346a06bc00104920d0a061c0011a3e14fa060c5c5265501de4808b1080cb00046ec870907a901362d78b5910222c32024c049009a01dc11695110e1e0dac24a8bb922b23cec13b8a711dae128c2758065021e208c31c8acd0552067a03bc033009101360008049003e01dc34a82fd0f4601fc1258463013e01345c48a5b012d013600080b901c6030440f804d1be61a4c1038a37012d027e0008535206e027c1ea40c180020f8c4ea826080ef007c05c801d0b5901be00083e304922344082910306bd0136a898b048093012459b87f31675012652184b900de2cc402486d9025247c431c82f3018e432406840498002007c0378b37167622840028c5712522ce40e080c7009a2cbc89e8a99050a343c2a3908111ce09545808049067234ca026c001009a4ccc89e803f15322884580406f8002290c59b84b9003e1a5417e87a305be01bc85a80771676544445080050e22002c59c827b103e37ca03bc077000101be34a80b9195e01ba05cc00107ca1a64aac40b59142311200ec0010a6a40dc1ea801d013f377c6da40778a6a18ccb12867080e7315c644807323f630e48fb85df197d01ce2428092807310e4486402b80021a84129401f803e027c01587ab00722df45c28b47166a295c0604039813e00ac3d5801f00722e345b78b3f16a21d943f6843106d604a40498025299635842008403108a329201cc09f00561eac00f85790072296c05c8b488073) (ReplayFast.packedGroup 6 0x3144838909032601c425c81570872044c0b78b1516c22e4c5b786e10d1a2b341b583f705a6267c0f0804b00c62bf2025c04b175a04cc833889d219d05be00080e70076003c00f8295090603144838909032601c425c803302ad044e5cb8a63171e2dac26981130ce61b8445881bf0afe0a3a062c071018a50ea038c00f00e2007a0b3c205071101c600088ff0e2e0b843fa806326561a242e2807080c7000447f87f50d3a018a060c0010e2e0b8406086ca82cb064c0b24157800e2cfc59d8b311672283c44d8c4528b100de01b8859283100e65ae8b8f00722daa098c1570001039e00780b9003e000434a8298818b00cca2a40bf90de21945c740b3917e05ba053c0012c4a36d42c1866e8093001c4858e970cb9003e003800f1db2012447281972866241c05981931cb61b7405f827b014e47ec21c8b4719b61d9c56a80e72ba1029e003800f1db2065c01d9659252e02cc05f827b0092239448386dd2866396c0c98b2d166a029c65e876715aa07f40fd81d711e102fe01d8131032e0124472800f1db2241c36f86dd052e242472d80bf23f610e45a08b4716060c948fe8eeb0446143c4bf81670bf102fe000800f032e3b6401d81311212396c21482970092239448386dd0dbe2cb45978b351602029c2218eeb043e088c192850f12fe17e479a8361017e031486f91df15d102ce0cb800f007602ca0cbc049126e007a07dc64112cd039e35880fa8093003c76c803b2cb250cc4838193052e01242068e5b01664a5c44d8d830c8a119c62288e10d5a322a024c00f1db2241c073804902c71b640744049801e039c01d96590972058c024418d84f6062e5dc8055800e596476c8f992b9e579ca4f805482c700ccaf540b39db2242472d80b308622d045a39285168502ce59a8767016504760b88ef2820f000447f8dd70d2a199c54e86fd0c2d039e0078ed9120e000436a803b003e375c9cd8695220e2a74020820c80933b6414b95091212064c59c8b350ece20f402440a7967247f459a400f8316007c45f80e700764ffc36a800f0f02514408380a7023a058a053c0a723d9062e01d80e7001e4ffc36a86d9030603a652780e88307000434a939b220e09f4333416382a22cbc5988a4516690586629829681cf000400f80e700760822073c01f11fe00ec13d80e701c651940078823004605840b18b8481cf000400f83e311fe00ec3c080e71af205146eb8e350ac21a5446a40e78076007c0078823004600d436a8dc1120e295c073403580021a5417e808715020f8c47f939b0cce015c3948035002e09bc9be4023803e1eec5cb8023167505be00088ff0f02375c4268e3506560efa007c03b001e05a49ff40e3a4d2038a0b4c6d511ca0e0c38b86cd0d96510c3ae87570d3a39ea071c007120e24240c9965916762cbc5988b352216015628d8888801f000401d801f0f0223fc0078855120e1b5402a800101364e6c117400f8002007c47f803b0f02003c41081f4812b00041f2869d03e650d4075400f8002007c47f803b0f02003c04a95f0814300043c08790812b239404a85030a81003e00083e311fe23943c0800f022223e4999872d0ac20254071865f11a90156ac883ab2be1008e1b580228077007c02a803b14aa0284472815b24561b642768b6916624c8c5b5415b800223ec47288130ef222fc11c83b125521f747dc85590aaa373a050c00102b6007c01d88130ef223fc2ad90052ba6028430f96530245056e000801f0076204c3bc805511fe156c80287e311860a840ad955b0416340c82683f082b7000480282a111fe1de470085292901044e79d8b96807700ec558801e820f2154934890510d22134a7482b906d6100203cc8bf0f0223942ad810100f21bec1958721109a334c2f382f68077044c02a82790002044c00f88ff0d2e00ec083820d1b625072083c11300aa007c0838dfe822705a400f878111fe156c0ad811282d3000400f878111fe00ec47c4055803e24dc02a413580fe078a02ac0010226015442a801f002a04d40668907146e1b6407441358002005402a8855003e241c36a912a81f30ddc000406b9a9a01aa02ac001003e03e402a8135019a28dc08980e90c721b64a8486550a16394a074cb6f01d22cc20b3c3731e69059644d8d8305360fd4271413580aa007c52a8ed9000223fc34b803b041a37743354055803e1e040898055026a000400f88ff0ab6056c40987b1048616620adc15b0995058e19d8b6e82b7007c6718b3124d247c209ac01f102e156c62c4055822603e400f813500aa056a0b0c097193e3cea0adc0010d4223fc2ad8dff188e4a845bc80890e460bf41c891cd0b8e230c78d41358002007c40b86a1026a23d499582fd072215546968edf010e118c1ac8847061104d6000840703c5044e1d2801e82231e0403f86f307fd03e600c800081d3025c5b540e7a4d221a404b8b8481bb507c59f40d584562ad200fc0e701f20d2c13482f903120e3c00f88e501aa093406e835302d20c6c1d7815b0ad60dac0c08d1502c2044419291f7078d037613482f90fe623947e2835b026a3f1439088fd0d2a037206ac00101ce062417c801f11ca044c0a0831b0c7203a4208836b103230ec478835b0ec60354879414182d20d4a089c26905f21fcc089413586d60502089cfc50e421a6c47e80dd05f103e600f80e70312))))) (q (q (q (ReplayFast.packedGroup 6 0x17a42f7852d17421d641a6808905aa2aaa067c00104924ccc90c8c3d13aa4cac881808117c229941658661096d00f60008249077a006440c803f112600e491c8031007a4ccc3be877b274e14cc31a80cf0836036c06b85e7236200448ab89290d161c3426d40c18002037413d80030af2030422e804301d20324062cb9d189641c407780c52b8503be0038b9d17122df4885851b10d20ff2062c007018a2ee46f6849520e2349ca668c210eca39140df8a2b185103a627a8b6081bb000c1de80d3018218cc02b80010492234408286950f4601fc1ac84632972078c396815d042a3f6ca6c84790ea24bfa069cc850001031636c8639012e36145c040a18a820eac05040c1879a1472059c3cb0365026e1e4945e80f30f241a940718002000c9978e9d00761a649c788f5265613fc8a8867e80c70f245a8404b96861a44575403b8c42000201cc3cd069500c61e68aee80470f34574401f80020f8c1ae400f8002205401e400380461e3400788e5000606241c7801f006209341b58269101600e40d9803b06360ebc49b8353072615ac1a48a9b04b60eec2618395085a2f5c16d859d113a189c72e8e3e8077000c00f800f031224dc0a040398002000c018824d003e003c011803b03120dac3bc88fb11ca205414a8e01049217c4285803900960c6c04186390cb21f8c06d825525560e4a025c001052a026c031403b80021de447d868b0cf21a3418d854d19022a043908b330b4214bc3aa802f04960b1c93940318002007c0118779001e23ec472800303120e3c0ad88ab14aa204c2ad900506b60d2c18d87e3112e09a431c825506d637c47ac81810e160e4c6528cf3151e2a140d987d30b562034b3488551b9a257a011c01f0006003c0118031049a0624472893706a60e4c2b58d6f021a00ec31c8c81063500ee113826906a635bc086825506d623941c787bb11e25744266876901a645fc217842d0a863204946831b064a0c847da403980020aac9ce8bec80630004126868b0d1a1a4c18d834b0a9a040c9cd87210a16416c05b802f086a4bc40ba40238006089c13484690312007c007836b11ca008c0d9803106a601e42b58f4d06920d6c20a8487086a10bc4748f351eb2175407d403191ca000c00f80310c72071c18d403183120dac47894650999008e4728817119643fc18d8ea706b5003e0018189003e003c00088ff0ef20a9c3fa8ce2801f000c134800f054e06241c7801f044e421c205836b1eea37b45dc923b1e76443464d889708ea02442758999135e26ec01188ff083a1adc4bf82010811008e1b5847304020b0c17280672add003e0018269054e062400f8f75177248ec1ad88970291000e001800f0076007c01188e5006204bc42a8131007100c601880230006003c01d89070daa00049cd81768063000400f802311f62394001800f10aa0a5405980bf28aa50fc23f836b086232240498ffd0802100c6b78ca50d66327c01888f1051e260c17340238006008c02580e902524cfc000801f0076003c011804b01d21b64483800310aa0a5481c886f2456208c09482f30c723f7c04b811102fd012e00f803b001e000c0629297120e242406e86d50182396c8ce889b0536360c405935b038237348428a988047000c01d80230095018e00082951c02381423085f10a5e015c040932b1a520c1c6e94023800600ec011885900c640e2025c063120d008e025800300761eac0778023125a24ac4388d4d0e22236c0388113012e10c452341138006290c5968395015504460018097165a2c04796834921da039e53780aa80e3018c485404b8096000c01d922b00c71b540c1404b8002003c02588552206041437b866f0a5e1eb4995911c8097000400f800f0222029c29781228007000407384b9001e00ec00f800311ca51944a8914700722424483842903261b6436e921916d22dac5a98a4f16622c1c241906d07ee0a3c169899f06d60784031804b15de0f940f9916a80c732a419b40398002001c4728855017e515401b829506d60a7c48582f3087600e442c8b5b14be2c3c5b48973064a18e48ab8fa713d6261c4788655044a087c286814a8073298c01c400381ce018c42a890702c6000a019c1190492020a001c06300e2118442a800f0076007c484890708521b540a884830076039c0318855120e1b5400f800f00e21184484842902a201640ab814d0066000c5358fe50b2d00ce01d80e700c6215448386d5003e003c0388461121210a40a8805902ae044c0a68439032612e40198165162a2d845b78acd22160dac1fb82d3133e07840258afd012b07cc38b869d012900ce0198b9282af1a2c19b81f30e2e025604a875928861b3a0a8c001102a4ef490c846d039d044e038814d00c621544848439120e064c0738112829b018c42a80e7097200ec59d8b2f167224244058d250326055a099c001220611943bc8815008a00f2031c0e7097200ec03180e90db218e409489071fbe0bcc09981511046216401b8039807205320a8c001000e00ec007801f052a41c436c890702520bcc31c8fdf004621bc4b9809713d60c9458a8b61130e1a34703836b22ae3e9c2868213044a087c0a5c1670bf104ce0a8814a80c7000401d800f003e0a5424180e7097203144848907032601c40ab84390226018c5358f7514bd018e00080e70076003c00f82950906) (ReplayFast.packedGroup 6 0x2e145c0910b007e242c483950910aa274c680818f244e06ea01fc001000e0054001950d097200c40078b8122162e14b28804107e61b8c01f94331f32311455a403f800e000425c80032a1a005401886e30daa003c00c8b85170235348858b0b07962d5cb288041104207cc1f2845106ea0fcc079803f12122ad416f9033016a484404089ef112e2df412a85bd0fbe306c12789d4807f000442a88711a022df449e8547093a5682007c001002a594400180192a1a12e4018801f008207cc007803e80830584531400f800e5944a4f851b0972000c1f9800f0dc6010476c94330086575a020c007293e146c25c800307e6010443489091f3e010e06a888880830004003949f0972000c1f98b1100822e246808855121203547cf40418a36097c3b28ff31cbe00942a28966807f03a45ae88690d3a217200fc0010006006400f4031aca2293c5b78b65012e2dac6e088691212001c03540158002000c228803f0002000ca868291008600c4126868d09ba09a4113838f2cb209ec1f2845109720a9c21a80150c720ebc27394e701b60ea410f84811f3e29043dd886d107e353415a89e1114e23642a78e20802b00040218014806300040018451006200fe25289510b1500c600080430006543414884b9024200c436c813d007b00f43469622807b1b6431c800307e6370432a8a5716ae145c0af80d08063000400380432cb2000ca86829104f612e41f98031007a047476c950928660a5c37186e1156a01541778c452bae2e0201ec0010086000c00ac015103600041f284510d3a1c5c009824506b239244ea82b702721a0a018c001000654341488043003f1a2c346871704a203a200ac00108a20114680400f9216241c179800307e621cc28d80488007000c00a932f0006005474e8015000601e4000801f097638141248031007a000400788e50db2000c1de890b0852357c1d4403d802a026c0014031802a5104001401f8006007c00a8e9c803f005400788e5000601e47b3945110d204bc000810303461a8c00f93450cd619b499593831c91007e0008003002a01e476c8114802b000c00f8f0d003e000c05980010062007c00788e500060ef401e8015012e028431c86d912a207cc703890b0a1610a410c82711b7d00f605c8031803e000c059801f001e23940018031012e1b6401e8dc12c2500c6000800f002a000c1de8144803f000400788e500060ef400f8041007200c431c86d900c6092401f83370caa142cab68075120d00fe00088e527d200fa031c0030082506c00788e50072007c01886d91b823b22020c001008632a4007401f8002003c4a886950e42449417e81352941003e001800f1d3a003c001932f0002003c00183bd00c6007c0208071049212ec1ae8779102a020c47a830f0da101c6001800f00f23d9c00f8aad28a221a402093ff025e05a2020c003001e01c4031401f8006003c3d583c91225003e0078003003e3c3201ac7f326b100be58383e115dd007e000801f001e000c1de85512c02006401a8041000207cc46780590d3a02540f68a2f0dda00ba050c3cb1609025e1e58b06808300f40598ceb012d00be00088ff2666020412583a106f200bc3e6871f011243541aa84e10612440c6a1403d87962c4201ac001001e006402c80030166580400f83bd01de207c019c00103e608e48e0877b0d3a07b430591032685007e0078003003e3c32011c6a50d99007e000800f0032208402c80032c0215441de801f119e07cc34e837919da23fc07581550c16046c01180a30ac6431c10b40238002005caf095ed19260e7c27040219182170c54b401f8002007c00780030af2117400a9601016613d41e580c4803f003c0018f0d017200040078003003e4e6c9c786d520b617bc99991e70166083c7b0954b2a11007e4fd8000801f12e4001827b007a008400f8893007200c40118ec9001e506c01988691b821ffc2b389090dc61b8421c8297210e2b2416988e311d227d4453862a801f1de40074033800e3b2401880392cb2506c4348dc112121b8c3708889079a27b200fc001008600f401081f3003e00cc1c78189054e102c113831b09ba09a4126836b0d1a24b421a8d4d19360e5c01a401f8002010c3bc801f102a0a547008249010623d409981170be21b448d98be0806700040218021007a1a740208779102a00ca020c001000e010c010827b2cb2010459f8b8516de05c45cb88691212370421d86e11111010600080432cb2008401e827b0082038c0508161012e00d418f943320e2062a050c0010042010c020827b01c6048401e8a6316d631348388035031a50ca01ac71700690106000803d00420aec063804300823dd4a0c4041800200f401082bb018e010c020868d16ae21a46f6870d23e200d2020c03d00420aec0638a4f235e2d94496892b10d21c3401a822d029e2b1c483825d0dba0b4a01ac001008602843768ccc804300f400183bd004200040698695006a4b1c37e84632976010439640218002000c06980391d9200f4634941b10d20ef4000890712121b54214802b28020084691403d8006032401e8893004606ac76440238046000a01ec00301ba030401e8c65077a033c0778b3f16de2e5ca1d8b931212349421d84390db21b8407e40ef883629c426994bd000a125459b40cf80021a74124903103e6033c03f887f0f6e)) (q (ReplayFast.packedGroup 6 0x32645b383c9178a532c49782d302622ebc88c403f807a012434e8003017a514c36c80a90ace024c485842905e600fcad388fd0e424b3c052403f973a003c0209577007e29bc22280ae8127012401e80a9082a215434e80030126045e39080528153514c36c8639082a208c090813d10d221bc4388a57025602ec485405391fa01f4029830d0e9a2314a3d8f5703961c62049d5a7007a012422e86d90006105442a8b9d001e0484abb848b0792024c485842905e6010426b8a6f12561c3444b874d015204f4057cd4d015502a603e84150d3a046c18688f3022e052c92780f5013602a201ec69d00061c5c1288003001e034c48388e5009211745ce800f07061c5c001869d017a1b54371801917fe1d6c3ab81ef2886178430680f30102005c164841f27920c9c0928127015e52d401e9060824f0f14050c0a106f5049603e809b2531034e47280bd10aa105400982d10172074c3d24049801e000c05e80d302c2012481e8d77016e1b5437e80b9024a04148688907082a048c089833d039a1ed4293884d109e23cc09385c683c301f40c041df8de61bdc08280a30101032e42a80cb082902ee0908657031e01b419289f1130e089405d41d596d62d9c0358c5683a71e2421241d185c20be2003c00703d1073e00382368003083400041c9800e22220dfc8d3000106f631b800083770b7400041b99a0200020dbcdcb000106d66838000836323dc00041af9a4600020d5cd290001069e6e98000834b2aac00041a3926600020d0c39b0001067e39c8000833b59bc0004199800e19320cbd0310001049e0938000832326c4000418d897600020c5cbcf000104fe09f800083132e9c000418186ba00020bfcf8f000105de6b2800082e33814000416f9ae200020b4c5a70001059e724800082cb34340004163ab0a00020b0c1a30001057e27d800082bb08e4000415b8e1200020abc39d000105565ef800082a731e400041519be6000204cc099000103d607a8000829f38e4000414d85fa00020a5c9d5000103c600380f0829314fc0004145a6a60002066c0cd000105068df800082730a54000413783c6000209ac8cd000104ce8d280008263001c56a412f85fe0002096cde300010496978800082471ccc000411ba756000208cc0071569045e60b8000822b1ef40004113a88a0002088d21d00010436a2d8000820b33bc000410387d6000207fd3b5000103f600389d281f7001c4dc40f3a3860002077d0e3000103b6879800081d73c3c00040e99d1a0002072cca10001038e700800081bb315400040d5820a0002069c1030001033e5dd80008193001c11a40c7800e08c2062c3a7000103061d18000817b0dd400040bb800e03b205cc459000102ce22d80008163114400040a384960002050c23f0001026e1228000812f0924000409584760002041c3e3000101f61f3800080e30494000406382421b64038806280eb000434e8103271e168429b93fa80e31a341c2406b89162d0a034c1df036a06bc8554063800e003c090800307e618e436c8fdf23e204a4179804514de478c02c8c9b146632fc93585dd0ba6196c75180bd1e7901668f18a6f23e204a417986390db23f7c00183f3091a54a485a85f4808b001c8f8812905e618e436c8fdf00060fcc5a4804515ba44f485a80690e2216744e4844a80930004375939a807f003c74e8121260a00fc4838ed91896208c0248b4716162df412f8a6f227a42d4245914f0e82425a024c00f1d3a242c179812110e60114537844501163f444b59529161a2a2402790671255011600382f300060fcc5a18b49156a18e489e90b515ba063c0c287110cb61afc021c12d0b3900fe36c84ed0dba293c5838b6501622d9a01ecb851db22e4c77995e30ece0cb46f880e4806f0ab42c84033800e1b8448481931112578caeb85150ca61b9c177884911e1007e14b8b650036075200cc7170d95003e000800306ea11441f2800f2b0a3394b3783a300fa03d400c88e518f212940bc8d0d03ce0c8c270401980020f94001837508a2003c1d1966f2b0a01fc1d0821119ca03d400c82a704d207cc019835b0772360c386869d1c15006600083e500060dd4228800f0746036cb37958500fe0e841088ce501ea543400f81f30032455c5b7803303b2573c2b089290d3a3ad2019c00100fa000c22883750742440c76681a52692225c70e40198002000c2288375001e59bc00c805903e6007c1f283a32b0a01fc1d0821119ca03d403e950d0d16054c08d8179101e00cc01b91f116de076433d840e8067000408d845106ea59bc02c83e52b0a01f40199103054a207a00fc00107ca000c1ba8451001e0e8c67280f52b0a07cc3768bff0b7e05f409b8016802b2d845828b5911762d6a007c001000654341f28015007a003c113831b003e18e40f9801900b209343468fb501b6318a00fc0010006543400a803d001e0c6c11381b32ca20f9422881f3003e00642a9824d09ba00fc8de8808807f0934134831b10020e3c00186d5007e280c0c8916d10aa061c34e8717199a0b5c68b403f90d618a490780ba807b00041f2845111ca31e42528d0d21a20c8c1d484e101fe079c3ca400f80020054001950d0972048400c800f027a00c436c803c8063001c5278b0716de2d9404b81e8801f001c000801500065944a8684b907e600c400f8041001e) (ReplayFast.packedGroup 6 0x4fb476c800307e6241c37186e11896242408c94cb05ca2df45c28b7f27ee56fa03cc00300620a4403c91f10006021c6ee8186810f128416b816480f3000c01882910972003c03c80850d2256c457e40858c721b6400183f312161954179802d0bba034203cc00310aa004c058809b06b251fa01dcb7d00f22e12018c03100760214007800311fa241c36a87210d2a441c17d92d2810b23f400180bd1af21e1c0c58df9120d01d647e80bd1af22394058808302ee03ac0a981b10f161fac0bc403b806200ec9f68085007f2e045be8b85000a2dfa01dc0310006241c36a8909085200fc01d8b8116fa2e147858b468077000c01889070daa2424214803f0326312c322827b00ea1b7401d4075921210a436a800304f602f40c380752a820b5c3b18fb710a6069436483c4807f02f40418177026e057c01f81b1013206440d086630b7619dc28440858d2a01f648386d5216501e65a38d4916fd01d648481930f32532c41e813107ee190c0fe88f0807725140e44031807621a45be8a5710e23b6442a827b0006017cad394cd18ae122c24e8b4700624c94005403b9db200ec02fc003001e02f46bc88fd0f0e062c05b8c81219a048a01fc135027d00ee5c48b810076569a01ec3df062500ee531800f04f6000c05e8ec906262d34041815f01d61a540434031817a02c40418177026e04d409f81b10de606bc6708ecd02e614ac77e400f800602f40188269001e11a401f880d03c206ca007c03b000602f41708003007601d401882f9007a01e447e800e807b00c402f831b0c72021401d8269000602f403e8097031a00f4088824d01de036c346835b09aa15a432c40858062215401e805f0076000c05e808511fa58ec03cc0bd130a0ee202fc0310076000c05e88e503a2003e018800f00a7141410e403d807600c400180bd00fa025c0c6817102c6065c3db8111049a0c6c28594670a5a17bc06d80f50d1a196413586390c5d00ee018800f04d20d4c01d81b300a611c471f88970bfe003c018835304d20d2411380790242000c04880a511fa1a74390894b08fa12ac01e805f05f100f60188269150e38f42ea803c814b0d4c15385051e5a2232048c35311ca0a9c2828f2d18be130c46f8a9880a700c401d81b3001e01e411382690006215420a886b10da00f423e85050122014c17c40919a0a263a029c7650406367a01ec00f00620d4c1348349071e000c1f98f4d072a03ea01dc053007a09ec007803100f2089c1348353071e000c05e803b063618e404888fd01260be45568553117e1a7439085191eae252a049c765125e309c71e88f1004a14541b687f10e16269c5d78e59018d024601e8031001e000c05e803b063618e4029827b00f2089c134835302420a9c2828a6f1e5a317c9928c5712562234048870d05f2225c1a389a7135e2ecc47f8a830839014e018803d010a000c20a8855044e014c3b1876505f222fc0d4817480a7215420a800f006200f40428093000602f401d831b0c7209a4113886d10d60e3c090802511e20db40cc86db29ce195c26e879f0d3e1c3402940938062003c00180bd00760c6c345868d022e0932042c031001e01e4134835302420a9c2828f2d1256236c446403d8006003c018826911ca0a9c1e1850518ae0be44958897010a089c05e81010076093418d801322da02e401e40858f0202f442a80cb19fe1d34504927b01ea036203bc007160d01c647d80bd0f0222fc3a681a280d3064c5b58b8116ba1b8428d81c880c72d9c5b7800516d101260fe8130807f00fc5ce403d81b6059a018c003017a00c4170803c807f31940c68034807b000c018803f00ea003c02489070daa2424214803d0db22dac0ec8063009f1dec47e812c807b1a7405e88e50e2e00f400c86cd07061d6c2f3816d02c602040a180a30189012601f8003006202f4742819c807f00fc018804580e2000a01fc03f008a00d601a8076808b00fc001803100ea1a74027881f028a01140bf872108bd01160908003001e00c442a803d00ea013c09e886f10b200fc024890b05e6011403186390d1a3f7c05d406396862d9c7858b6e809f000c0188567008a23f439093be808b000c007803110aa00f40908075007e3a74024890b010a18e47ef82f300c621bc0228445064a0fdc4b6899f009e01a4ac080e7171a363458a4045801e01145a84063800600c403a878d00c62e5a042c2f31686293c5b58b0716ce111443781471b1901260078e9d02421b6436e86df09da24145278b6b160e21c41a483f7133e021201fc003001e00c442a803d00ea048405e807d012e06740c68163032e0444214813d0f6e2164296946701ea471c0948b68807b1a7405e88e50e2e0e0c01e86ed18ee03cc0b180a30832041425a813b02de0b3434087b709fe03d201ec7170d3a02f400c86cd17fe1d6c3ab816d0bc2183407981630102005c0a180a3059204bc18440318d3a000c024803d007e024c05289070db22dac6ce8030814b024c4838121007a012401f8aad001e04f413d87bb0d3a000c36c84ed149e2d941e481cf1b3a2dba049c03f007a01240018855082a341419780a8807f00f4024800f173a00fc0528e9d120e1b642768093149e2dac5b28c9916ce0d2471f87972a6e24bc145857121d1029601f803d009209ec4838093973a003c36c86dd0dbe13b45278b6b16ca))) (q (q (ReplayFast.packedGroup 6 0x1414016892b125a225c38683c518ee02e41688a970d8e050200fc007054e089c00183f3003e0d6c1348487086a14ecaee8d8305360c5c171802183f6279a00fc01f0006001c153808704d200841808d4d264a128c2ce8089176600a60038001063618e4007834b0d22089c1c784dd09ce539c06f883f005100863c08087017a06e40c38e8b18ee00840be401f800e089c17c8765054e000418d838f04d215f4292821d0f86070430383031ce100060038003003e000401784350a1623940e381068003001c1348001054e00c41ad8505053500c6006801f8002001c11382f90062007c20a846e8063001c113800105f209a41a9800307e609ec00f835b082a147cb358bd31832309c13290f719fa031a00fc0070002017c00dc05305f1000600180bd0162007c000801f0036001c134800f00060a9c34a80470139007e001801f094a0594003822705f21d9405880bd006206cc8688d9f0076147a018c0750005007e003822705f21d9400185250d2a007c05e8177026e1bf40c8401b800e006c47282a7000609a405e8beb0785006e4728003044e0be429287650036007e8ec81b2803702c4375802317fe05dc0af810b043e16fc2438087002d001e0078007003e239401e80311db224dc484890703261b6436e84ed00822bbc5b28b6b16d2110c2c8801b06922fec26c401b80623b64003803d003e239449b8909120e13b422180410db22d9402d89a716d22dac56d801b1506031c0ca81fb03ad000625281650066434400080c4806702c405e8083029e4852017c8fb11ca02f43c08071117e068c2a58f1302aa12b425e401f801e00f4020801f0062542401986d9005d00ce00380312a1250cc214801f0065008e05e9541004500ce00186d5001e23fc1d2871700322ffc41094430d9a5094019810b0f0a047cae595e107da06fc75d8ea880670e0c047402f805e2dbc5b2807716d500b63c080bd012a09b4706401f84f600f401f802d2a1217ec00f84ed0db201845b7401f801e001c01e80cd2a1250cc76c8041074a00cc00f402d801e00fc997827b000e00f406680410f76208c02a802d16de2d940e78b6a80ab001c3c08003017a0264484890708521b540c388c304de0b5c0d29541077e042a01fc27b001e001c01e80cd0082000c1f984b90522021401f8ed9286654240c986e102320e94175811d00d20154471403f800600f40078007019a12e41488085010e06e46ef8186807b00c476c89070daa001c00180bd0002441a006c00d000500c60018007001b02f45f54007800e23940068003017a00f476c93ed2866241c21486d903b200c4081821f099d00c601e84b9006100f600388e5001a003c411803f00da0384625803d120e242436e86df0db213b45b58aef16ca2d9c5838443125e38f471f847705a60c94a3785710b3a261c34981db01e100f60079453005a0a4c434803c80db000c00780bd0162054c252810900a301443eb813e807f003401f806d000d00fe0068003007e001a036c003001e02f46bc87870f1232041f88114807f02f405884a50fae0144127803b91fa06da018ced9001a003c00180071e1a242462588e5120e1b7c36e83f3006204645858b7d04be4842003c00d00060fcc0038ed927da00fca1989070326312ca658797107a0b4c08c828f13d601b420d94af14e200ec778848f091a30540b58b8e80db2c545c68b971b2e2e4a01dc03b055a2e1a02ec00f00b900c662593ed1db2000c1f989071212532c41e81930231001e00788230a3a01b4003845d0d2200b2003c00d000e000c34a814d04ea00c436a8183005602841c840078d2a01ec03684b9001a003c7868c4b0d2a191428e807317122c340038b7c80e70c0485a913d094611ec4d089e900e62c2c5c094cd04be02d482f851301923842039c47b13d216743b290d700fa532c5888aa90116097c36f8e5f1f1a242c2a481850c7e13dc35f406d800602f403680130e2e034c05c82d1120e074c36a87a5030e00645ee83c480db000c05e80b1010e061c36a890710aa004c02882d102fa074c8cc405dac222dba024c00f00e500f60078e80807729bc7e84031801a003c1f88003017a241c4858855085206c476684b521a2040a006c00307e600c400688e5007600f476c9433120e064c36c84ed0dba293c5b58b6716d2110c1bf89bb01ed00f6018800d11ca208c01e86d9009200b631c86d900060fcc042890b0caa1114221802d22ae241c2ee806d07ee27c44cc8ea309e209fa024c00f05261a446e08af2807b00c4006803b11ca09ec0078b43149e2bbc5b5945316ca32645b383df073237045e286df29960b4c09881fd0c5900ee001800f017a02c4041815302120302006c03104f601e40068ed927da00ec031803f013650cc4838bc5088a110c370813103fa1f6201dc00d27da3b6403c803104f6003c99789071896242401d8091007a064caf1805d29961e6402488f0813713f45a8400d904601e4018800f00060fcc28e845d0d22312c04d86d90c72455c0428129120e413c61a80df0886569c2ee806d07ee016462d89f11332326c0068fdc813701e400180bd0132242448384290daa061c16b871703a606941e2409981a6000a048c03d001e012c3488afd15e60c4c57a403d801e2bbc5a18b6f16ca00f45b340858db2021448340798972000c018829100f2) (ReplayFast.packedGroup 6 0x43f480031cfa300408240118012006c0038001006a025c5d18c65001e000c00980110daa1bb437880f3020a06f400c40118006025c007801101e6005c0824011800600043f4853303122ddc06b877d0216179c0084013800e00043f4800302ba004a00dc001006a001c00780490fe6191a00ccfd701ad005e0848022802b0004003800301d200d2004c007000200240058c65053a00d2005c00700021fa40078003017a054405980d5034d002600380010fd2000c07480650099001e5ce8001800e000400180bd2c76001c4728001001e000c1f9800b071e0d2c17c800906361a44134801706a60f7c012801506b6147c3b68bd3004259ac1338bf3098e20e4a828834802f002c13482f90006001c00080e90366502c027835a8013000c0038001001e02f40048d79002e056c0d340178002000c05c801a8013002c17c8003000e000425280e902ca06cc191800906b6147c3b68d9e8017000c00388e50002003c05e800b002e005400c8429034e042407284ad1eae4b4400e8ef5066d0076001800711ca005c00a800b001e00642148001017a069c08481410572036c9978a3722ae2bbc5a18b6b16d2503c52c84430042216415e401992160a7c48440178016003c0018007000202f46bc819f02b619bc6e881a6802b001c00180bd122e0002005c0032132001a004c4a502a602c405e877b0fae068c00481b528f624c40e184a880131dec05e80b10fae068c8818e8b0265001e00380450001001e007800706960a9c1c7800100060be401c85250afa0874282849d01d206cc12f8a1923b2343c14087c8800f001c0008009001e4cba004c003001e03a4786400780020114003800900060fcc5358b8d28762e4c5cb83ad120e24245e995bf1dee31140c990f70ba21622003c0090002000c1f98a7108fa001425c80e90016001c00a80290db218e409491f1004a3f7c05f80fc802b0004001800914e20014074847d001612e4003800f017a0fcc34a801b029a0b7c03f80a3013e043400a881f02b61a4c0a48a3710aa241c48486df0dba0462002d529279e0014975400b8006003c05880cf02da071408480f90226042c63b80810b720062004c0090002003c00180bd0016005c00e8b6f00ba007a00ec01707060024000800f0006030c34a801b012e18cc05c88811f16183c27780fe802f00245cb80030002002c1cc8b8d14d60fcc25c80e9162a030c12f8b6f00ba410c068400b8ef602f4013801301720b447db92a68013208c000878d0012005c26b87110e1e002c00e839900622964796802d18ae0164035403189ae1c440078b431f3a2bac5238c451a9a0094055401d801e298c5a68b6b0526478c36c812923e217f4827400b8012005c26b870f0e22000400e8399001629647968f0b005b54a49478f5c8017135c387871100023e745a48a47188a002c13d80c2803b1dec00192eb1256006c44b92a6802f0024000800307e612e4074802d003a1b6431c812923e23f7c179801722164c9407e80d1031e061434680490cb6491462b8d4d093a010a00bc00f0526005a00ecb6b16ce293c76b932518ae353424e801d09d500b603780008013000400780030012191401884d70e1a00cc01d8a37007a00b423e891318ae27fc64d8f2d15ea00842ce403d8ef616f443f8ce1238e1b4c2d9810a80771914007804b1e160122019c00f17122be45a6829325d62adc0108c20801300c40ea80010ef6003c00180bd00120b5c01980f3034e3b3406a910280671dec43f8d128063000c0138000803b2c1c0078aef2a6e476475887c90ede17e408786108013000c0c386d5120e2154000800f003a00240ef91cb014d00b607980bd01ca107c0b691b48053018c5b5401f8252007c8ab4021801e000c05e81db09120c44260801f8852036c0d3401b8d2a053421b4017801e28dc00183f30db218e40948c4d120e413c61a85dd01f9001e0078afd15ea161c57b4001801e001c01c801b11ca001c11380010636003c1a586910b6a09a431c838f00060fcc012801706b6105424384351a7e3cd40fe879306de32d44fb82e911c623a444e862a802f007c00d8003017a22fc3c080170bee056200bc00700020c6c00d8269001e0d2c34888e5044e16d400f893706a6009445f8003001e0d2c1c783f30e422fe4af98cd3002e11f42bb81dd11da101407d401f800e000418d82690036239431c8227071e0be400f835300420d6c20a8d970125009631c8691079d0086003822700020c6c00d826905f2239431c876511e2007c1a98021071e00a445184b3278a181c300825f004a2f4435c4029800e006c134800f0696000418d86910062007c1a988e5124a089c1c7800307e6128c2ce802d0052019c2b38426806305ec113402d88ea0ca41ee89990db60c72010c76511ca003c1a586910b6a18e4001838f07e606b4046947b11fa1c844a5847d20120774012836d01f6064c4a4401f844e000c05e80b1094a107c15c8f25001e000c0a98109094a02c405e805106b5006e003822700060fcc153801f06a6006c1ad8f7704d2121c29884350a7657746c1966b0041006e00380010636003c1a5801f06a60a9c3488227071e09a4796801b14de18e499285b5094616740148567079e066a00dc003000e007c00d802d0f0202f447f83a50026208405c82d1066100b63c08003054e)) (q (ReplayFast.packedGroup 3 0x41405e818100021fa456981568013000c04b80050272038c2f88105001e295402b81aa800f00140009659000e0034004800b07490026006800701060022006c0012cb200340028315000500360009659000602f409a808301d60e42005ced92a12242436c84ed0dbe110c5278b6f006e2da2004c0030162003c05e80dd018204240dd4007801a00160008009000200d400288e5000e000400180bd012e002c5d1801b0c721b6409484290021002e0008c65000e000c074800b0539004660080c4800b0004002800985f21fcc1344005800e00040048015006a2e8c04b801b002218e436c8013120e50ec0028a708027) (q (ReplayFast.packedGroup 2 0x6cc12680ed012e038c00485f100160412003c007008a0012003c0072ca20002003c005000602f4003963b000e23940009659001a137c36c9509000a02b4001400d80025964003800511f6000c0178ed9120e1b540b4802a800f00140228006801703cc294800b08c206f2005c003012e001409c80e30be2) (ReplayFast.packedGroup 0 0x1800f00021fa4002800704d211a4406880b0ef2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h48 h58 h59 h60 h61 h64 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2659,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3746,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1971 7)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2786,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z3951,Z963,Z963⟩,Z1536,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨Z460,(R u60 Z3072 60),Z460,Z460⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),(R u112 Z2368 112)⟩,⟨⟨(R u6 Z635 6),Z3386,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1269,(R Z4149 u120 120),Z1269,Z1269⟩,Z1826,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2699 u120 120) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3854,Z847,Z847⟩,(R Z1477 u125 125),Z2005⟩,⟨⟨(R u71 Z312 71),Z2811,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,(R Z3971 u120 120),Z989,Z989⟩,Z1562,(R u112 Z2260 112)⟩,⟨⟨Z527,(R (R Z3209 u122 122) u125 125),Z527,Z527⟩,⟨(R Z1132 u151 151),Z4056,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1716,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1317 u122 122),Z1850,Z2570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2736,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3908,Z878,Z878⟩,Z1494,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z377 1),Z2844,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3991,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z564,Z3257,Z564,Z564⟩,⟨Z1172,Z4090,Z1172,Z1172⟩,Z1745,(R u112 Z2467 112)⟩,⟨⟨(R u7 Z706 7),Z3547,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1378 27),Z1890,Z2613⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2759,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z909 27),Z3930,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1517,Z2156⟩,⟨⟨Z428,(R (R Z2880 u64 64) u184 184),Z428,Z428⟩,⟨(R u6 Z1060 6),Z4013,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2346⟩,⟨⟨(R Z602 u5 5),Z3323,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1216,Z4112,Z1216,Z1216⟩,(R u107 Z1786 107),(R u112 Z2487 112)⟩,⟨⟨(R Z763 u48 48),Z3642,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u60 Z1395 60),(R u70 Z1935 70),Z2643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z814 u145 145),Z3754,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1454 u61 61) u157 157),(R u7 Z1977 7)⟩,⟨⟨(R u7 Z292 7),Z2797,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z975 u148 148),Z3955,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u27 Z1540 27),(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨Z469,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z469,Z469⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,(R Z1687 u105 105),Z2374⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1286,(R Z4154 u120 120),Z1286,Z1286⟩,Z1831,(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2706,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3896,Z856,Z856⟩,Z1481,Z2023⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2815,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z993,Z3977,Z993,Z993⟩,Z1570,Z2276⟩,⟨⟨Z534,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z534,Z534⟩,⟨(R u71 Z1146 71),Z4061,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,(R u107 Z2419 107)⟩,⟨⟨(R u70 Z679 70),Z3498,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1321 u122 122),Z1860,Z2580⟩⟩,⟨⟨⟨Z141,Z2745,Z141,Z141⟩,⟨Z886,Z3914,Z886,Z886⟩,Z1500,Z2121⟩,⟨⟨(R u1 Z386 1),Z2849,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1616,Z2317⟩,⟨⟨Z569,(R Z3261 u125 125),Z569,Z569⟩,⟨Z1181,Z4096,Z1181,Z1181⟩,(R Z1768 u43 43),(R u112 Z2471 112)⟩,⟨⟨(R u71 Z721 71),Z3599,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 (R u27 Z1382 27) 60),(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2764,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1522,(R Z2165 u105 105)⟩,⟨⟨Z437,(R (R Z2885 u64 64) u184 184),Z437,Z437⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,(R Z2355 u48 48)⟩,⟨⟨Z612,Z3351,Z612,Z612⟩,⟨(R u57 Z1226 57),Z4118,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u112 Z772 112),Z3651,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1418,(R u70 Z1944 70),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z2667 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3816,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1459,(R u71 Z1993 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2803 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3961,Z979,Z979⟩,(R u27 Z1545 27),(R u60 Z2239 60)⟩,⟨⟨(R u27 Z480 27),Z3198,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),(R Z4044 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,Z2398⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4160,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1839,Z2548⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2721 u61 61) u181 181),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z3900,Z866,Z866⟩,Z1485,(R u112 Z2039 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2820,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,(R Z1582 u91 91),Z2281⟩,⟨⟨(R Z551 u140 140),Z3242,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1730,Z2424⟩,⟨⟨(R u7 Z691 7),Z3506,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1339 27),(R Z1875 u5 5),(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z164,(R Z2751 u125 125),Z164,Z164⟩,⟨Z896,Z3918,Z896,Z896⟩,Z1508,Z2130⟩,⟨⟨(R u65 Z402 65),(R Z2855 u120 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z4003,Z1039,Z1039⟩,Z1622,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z577,(R u112 Z3300 112),Z577,Z577⟩,⟨Z1189,Z4101,Z1189,Z1189⟩,Z1773,(R u112 Z2477 112)⟩,⟨⟨(R u71 Z729 71),Z3608,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1387,(R u6 Z1914 6),Z2626⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2768,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1528,(R Z2169 u122 122)⟩,⟨⟨Z446,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z446,Z446⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),(R u112 Z2359 112)⟩,⟨⟨Z619,Z3373,Z619,Z619⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1812,(R u57 Z2503 57)⟩,⟨⟨(R u112 Z781 112),Z3670,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1426 u91 91) u124 124),(R u70 Z1950 70),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3821,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z308 71),Z2807,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z3967,Z985,Z985⟩,Z1550,(R u107 Z2253 107)⟩,⟨⟨(R u107 Z504 107),(R (R Z3205 u122 122) u125 125),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1126 7),Z4050,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,(R u112 Z2410 112)⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1301,Z4167,Z1301,Z1301⟩,Z1846,(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2726 u61 61) u181 181),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3904,Z872,Z872⟩,Z1490,(R u57 Z2070 57)⟩,⟨⟨Z368,Z2829,Z368,Z368⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,Z1587,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z555,Z3247,Z555,Z555⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1741,(R u112 Z2463 112)⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z1883,(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z190,Z2755,Z190,Z190⟩,⟨Z902,Z3926,Z902,Z902⟩,Z1512,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R Z417 u105 105),Z2862,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1048,(R Z4007 u120 120),Z1048,Z1048⟩,Z1628,Z2335⟩,⟨⟨Z590,Z3318,Z590,Z590⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,Z1778,(R u112 Z2483 112)⟩,⟨⟨Z739,Z3633,Z739,Z739⟩,(R u60 Z1391 60),(R u6 Z1921 6),Z2630⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2777,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z3945,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1532,(R u107 Z2206 107)⟩,⟨⟨Z453,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z453,Z453⟩,⟨(R u70 Z1091 70),(R Z4028 u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨(R Z628 u69 69),Z3380,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1252 121),Z4138,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1822 u164 164),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1433,(R u7 Z1962 7),(R u60 Z2655 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2660,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3749,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1451 u61 61) u157 157),(R u7 Z1973 7)⟩,⟨⟨(R u7 Z285 7),Z2787,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z965,Z3952,Z965,Z965⟩,Z1537,(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨Z463,Z3158,Z463,Z463⟩,⟨(R u70 Z1100 70),Z4035,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),(R u112 Z2369 112)⟩,⟨⟨(R u6 Z638 6),Z3388,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,Z1827,(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2700,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3866,Z849,Z849⟩,(R Z1478 u125 125),Z2011⟩,⟨⟨(R u71 Z313 71),Z2812,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,(R Z3972 u120 120),Z990,Z990⟩,Z1563,(R u112 Z2262 112)⟩,⟨⟨Z528,(R Z3210 u122 122),Z528,Z528⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1718,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u70 Z674 70),Z3489,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1318 u122 122),Z1851,Z2573⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2738,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3911,Z880,Z880⟩,Z1496,(R Z2086 u43 43)⟩,⟨⟨(R u1 Z379 1),Z2845,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3992,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1612 u64 64) u160 160),Z2304⟩,⟨⟨Z565,(R Z3258 u125 125),Z565,Z565⟩,⟨Z1174,Z4091,Z1174,Z1174⟩,Z1746,(R u112 Z2468 112)⟩,⟨⟨(R u71 Z714 71),Z3548,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 (R u27 Z1379 27) 60),Z1892,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2760,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z911,(R Z3931 u120 120),Z911,Z911⟩,Z1518,Z2158⟩,⟨⟨Z431,(R (R Z2881 u64 64) u184 184),Z431,Z431⟩,⟨(R u6 Z1063 6),Z4014,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2348⟩,⟨⟨(R Z604 u5 5),Z3325,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4114,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u107 Z1789 107),Z2488⟩,⟨⟨Z768,Z3644,Z768,Z768⟩,Z1412,(R u70 Z1938 70),Z2644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u60 Z2664 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3756,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1455,(R u7 Z1978 7)⟩,⟨⟨(R u7 Z295 7),(R Z2800 u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u148 148),Z3956,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u27 Z1541 27),Z2223⟩,⟨⟨Z472,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z472,Z472⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1693,Z2380⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4156,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1832,Z2537⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3897,Z858,Z858⟩,Z1482,(R Z2033 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z3978,Z996,Z996⟩,Z1575,Z2277⟩,⟨⟨Z540,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z540,Z540⟩,⟨(R u71 Z1148 71),Z4062,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,(R u107 Z2420 107)⟩,⟨⟨Z682,Z3500,Z682,Z682⟩,(R u27 Z1327 27),Z1866,Z2583⟩⟩,⟨⟨⟨Z161,(R Z2747 u125 125),Z161,Z161⟩,⟨Z889,Z3915,Z889,Z889⟩,Z1502,Z2122⟩,⟨⟨(R Z391 u137 137),Z2850,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,Z1617,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z574,(R Z3263 u125 125),Z574,Z574⟩,⟨Z1184,Z4097,Z1184,Z1184⟩,Z1769,(R u112 Z2473 112)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 (R u27 Z1384 27) 60),(R Z1902 u69 69),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2765,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3937,Z925,Z925⟩,Z1523,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z440,(R u57 Z2926 57),Z440,Z440⟩,⟨(R u6 Z1071 6),Z4019,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,(R u112 Z2356 112)⟩,⟨⟨Z613,Z3352,Z613,Z613⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4119 u120 120),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1803,(R u57 Z2497 57)⟩,⟨⟨(R u112 Z775 112),Z3661,(R u112 Z775 112),(R u112 Z775 112)⟩,(R (R Z1423 u91 91) u124 124),(R u70 Z1946 70),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2676,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1460,(R u71 Z1994 71)⟩,⟨⟨(R u71 Z301 71),Z2804,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z3962,Z980,Z980⟩,(R u27 Z1546 27),(R u60 Z2243 60)⟩,⟨⟨(R u27 Z486 27),Z3199,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4161,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1841,Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2722 u61 61) u181 181),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3901,Z868,Z868⟩,Z1486,(R u112 Z2042 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2821,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,(R Z1583 u91 91),Z2283⟩,⟨⟨(R Z552 u140 140),Z3244,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1731,(R u107 Z2425 107)⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z1879,Z2590⟩⟩,⟨⟨⟨Z187,(R Z2752 u125 125),Z187,Z187⟩,⟨Z897,Z3921,Z897,Z897⟩,Z1509,Z2135⟩,⟨⟨(R u65 Z405 65),(R Z2856 u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4004,Z1041,Z1041⟩,Z1623,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z578,(R u112 Z3306 112),Z578,Z578⟩,⟨Z1190,Z4102,Z1190,Z1190⟩,(R u107 Z1774 107),(R u112 Z2478 112)⟩,⟨⟨(R u71 Z730 71),Z3610,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1388 60),(R u6 Z1915 6),Z2627⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2770,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z3942,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1529,(R u107 Z2201 107)⟩,⟨⟨Z448,(R u121 Z2936 121),Z448,Z448⟩,⟨(R u6 Z1077 6),Z4025,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨Z622,Z3375,Z622,Z622⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1815,(R u57 Z2505 57)⟩,⟨⟨(R u112 Z784 112),Z3689,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1428,(R u70 Z1951 70),(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2694 u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3823,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z309 71),Z2808,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3968,Z986,Z986⟩,(R u27 Z1552 27),(R u112 (R u107 Z2254 107) 112)⟩,⟨⟨(R u107 Z507 107),(R (R Z3206 u122 122) u125 125),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1127 7),Z4051,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,(R u112 Z2411 112)⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1303,Z1847,(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2729,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3905,Z873,Z873⟩,Z1491,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z370 1),Z2830,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,Z1589,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z556,Z3254,Z556,Z556⟩,⟨Z1167,(R Z4086 u120 120),Z1167,Z1167⟩,Z1742,(R u112 Z2464 112)⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z1884,Z2594⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2756,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z3927,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1513,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨Z421,Z2863,Z421,Z421⟩,⟨(R Z1051 u69 69),(R Z4008 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1629,Z2336⟩,⟨⟨Z596,Z3319,Z596,Z596⟩,⟨(R Z1212 u120 120),Z4108,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u107 Z1780 107),(R u112 Z2484 112)⟩,⟨⟨Z745,Z3635,Z745,Z745⟩,Z1392,(R u6 Z1923 6),Z2639⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2778,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3946,Z951,Z951⟩,Z1533,(R u107 Z2214 107)⟩,⟨⟨Z454,(R u121 Z3036 121),Z454,Z454⟩,⟨(R u70 Z1093 70),Z4030,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨(R Z631 u69 69),Z3382,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1260 121),Z4139,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1823 u164 164),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z798 1),Z3703,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1436,(R u7 Z1965 7),(R u60 Z2656 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u60 Z2661 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z3750,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1452 u61 61) u157 157),(R u7 Z1974 7)⟩,⟨⟨(R u7 Z286 7),Z2788,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u148 148),Z3953,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1538,(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨Z466,Z3178,Z466,Z466⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),(R u112 Z2371 112)⟩,⟨⟨(R u6 Z641 6),Z3390,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,Z4152,Z1275,Z1275⟩,Z1828,(R u121 Z2529 121)⟩⟩,⟨⟨⟨Z35,Z2701,Z35,Z35⟩,⟨Z852,Z3868,Z852,Z852⟩,(R Z1479 u125 125),Z2014⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2813,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z991,Z3975,Z991,Z991⟩,Z1564,Z2264⟩,⟨⟨Z529,Z3211,Z529,Z529⟩,⟨(R u71 Z1142 71),Z4058,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,(R u112 Z2416 112)⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1319 u122 122),Z1852,Z2577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3912,Z882,Z882⟩,Z1497,Z2117⟩,⟨⟨(R u1 Z382 1),Z2846,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1028 u5 5),Z3993,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1613 u64 64) u160 160),Z2306⟩,⟨⟨Z566,(R Z3259 u125 125),Z566,Z566⟩,⟨Z1176,Z4093,Z1176,Z1176⟩,Z1749,(R u112 Z2469 112)⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1380 27),Z1895,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2761,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u27 Z913 27),(R Z3932 u120 120),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1519,Z2161⟩,⟨⟨Z433,(R (R Z2883 u64 64) u184 184),Z433,Z433⟩,⟨(R u6 Z1065 6),Z4015,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,(R Z2351 u48 48)⟩,⟨⟨Z609,Z3327,Z609,Z609⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1795,(R u57 Z2490 57)⟩,⟨⟨(R u112 Z769 112),Z3645,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1413,(R u70 Z1940 70),Z2645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u60 Z2665 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3757,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,(R u71 Z1988 71)⟩,⟨⟨(R u7 Z296 7),(R Z2801 u120 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u148 148),Z3957,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1543,(R u60 Z2237 60)⟩,⟨⟨Z474,(R (R (R Z3183 u58 58) u61 61) u190 190),Z474,Z474⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,Z2382⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4157,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1833,Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2712,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3898,Z860,Z860⟩,Z1483,(R Z2035 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3979,Z998,Z998⟩,Z1576,Z2278⟩,⟨⟨(R Z548 u140 140),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u71 Z1150 71),Z4077,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R u107 Z2421 107)⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,(R u27 Z1333 27),Z1869,Z2586⟩⟩,⟨⟨⟨Z162,(R Z2748 u125 125),Z162,Z162⟩,⟨Z892,Z3916,Z892,Z892⟩,Z1505,Z2124⟩,⟨⟨(R u65 Z396 65),(R Z2853 u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,Z1619,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z575,(R u112 Z3293 112),Z575,Z575⟩,⟨Z1186,(R Z4098 u120 120),Z1186,Z1186⟩,(R Z1771 u43 43),(R u112 Z2475 112)⟩,⟨⟨(R u71 Z726 71),Z3603,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 (R u27 Z1385 27) 60),Z1905,Z2623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2766,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3938,Z928,Z928⟩,Z1525,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z442,(R u57 Z2927 57),Z442,Z442⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R u112 Z2357 112)⟩,⟨⟨Z616,Z3353,Z616,Z616⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4121,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1806,(R u57 Z2499 57)⟩,⟨⟨Z777,Z3663,Z777,Z777⟩,(R (R Z1424 u91 91) u124 124),(R u70 Z1947 70),(R u60 Z2649 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3818,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1462,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z302 71),(R Z2805 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3965,Z981,Z981⟩,(R u27 Z1547 27),(R u112 (R u107 Z2250 107) 112)⟩,⟨⟨(R Z496 u43 43),Z3200,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R (R Z2407 u43 43) u48 48)⟩,⟨⟨(R Z656 u142 142),Z3443,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1296,(R Z4163 u120 120),Z1296,Z1296⟩,Z1842,Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2724 u61 61) u181 181),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z870,Z3902,Z870,Z870⟩,Z1487,(R u112 Z2048 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2823,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z3983,Z1002,Z1002⟩,(R Z1585 u91 91),Z2287⟩,⟨⟨(R Z553 u140 140),Z3245,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1733,(R u107 Z2427 107)⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z1880,(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z188,Z2753,Z188,Z188⟩,⟨Z898,Z3922,Z898,Z898⟩,Z1510,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u65 Z408 65),(R Z2857 u120 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,Z1624,Z2329⟩,⟨⟨Z579,(R (R Z3312 u120 120) u124 124),Z579,Z579⟩,⟨Z1191,Z4104,Z1191,Z1191⟩,Z1775,(R u112 Z2480 112)⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u6 Z1918 6),Z2628⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2771,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3943,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1530,(R u107 Z2202 107)⟩,⟨⟨Z450,(R u121 Z2938 121),Z450,Z450⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z625,Z3376,Z625,Z625⟩,⟨(R u121 Z1249 121),Z4135,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1820 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z786,Z3690,Z786,Z786⟩,Z1430,Z1952,Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2695 u120 120) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3824,Z840,Z840⟩,Z1471,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z310 71),Z2809,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z3969,Z987,Z987⟩,(R u27 Z1553 27),(R u112 (R u107 Z2256 107) 112)⟩,⟨⟨(R u107 Z513 107),(R (R Z3207 u122 122) u125 125),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R u112 Z2412 112)⟩,⟨⟨(R u70 Z668 70),Z3470,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1309,Z1848,(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2730,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3906,Z875,Z875⟩,Z1492,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z373 1),Z2832,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3989,Z1019,Z1019⟩,Z1598,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z559,Z3255,Z559,Z559⟩,⟨Z1168,Z4088,Z1168,Z1168⟩,Z1743,(R u112 Z2465 112)⟩,⟨⟨(R u7 Z703 7),Z3545,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1375,Z1886,Z2607⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2757,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1514,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨Z424,Z2869,Z424,Z424⟩,⟨(R Z1053 u69 69),Z4011,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1631,Z2337⟩,⟨⟨Z599,Z3320,Z599,Z599⟩,⟨(R Z1213 u120 120),(R Z4109 u120 120),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u107 Z1783 107),(R u112 Z2485 112)⟩,⟨⟨Z751,Z3639,Z751,Z751⟩,(R u60 Z1393 60),(R u6 Z1924 6),Z2641⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2784,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3947,Z952,Z952⟩,Z1534,(R u107 Z2215 107)⟩,⟨⟨Z457,(R u121 (R u107 Z3037 107) 121),Z457,Z457⟩,⟨(R u70 Z1095 70),Z4031,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1661 u161 161),(R u112 Z2366 112)⟩,⟨⟨(R Z632 u69 69),Z3384,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 Z1261 121),Z4147,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1824 u164 164),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z800 1),Z3742,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1439,(R u7 Z1967 7),Z2657⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z2662 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3752,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1453 u61 61) u157 157),(R u7 Z1976 7)⟩,⟨⟨(R u7 Z287 7),Z2796,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u148 148),Z3954,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u27 Z1539 27),(R u107 Z2221 107)⟩,⟨⟨Z468,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z468,Z468⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨(R u6 Z642 6),Z3415,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,Z4153,Z1277,Z1277⟩,Z1829,(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2704,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3895,Z854,Z854⟩,(R Z1480 u125 125),Z2017⟩,⟨⟨Z315,Z2814,Z315,Z315⟩,⟨Z992,Z3976,Z992,Z992⟩,Z1569,(R u112 Z2267 112)⟩,⟨⟨Z532,Z3231,Z532,Z532⟩,⟨(R u71 Z1144 71),(R Z4059 u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,(R u112 Z2418 112)⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1320 u122 122),Z1857,Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3913,Z884,Z884⟩,Z1499,Z2119⟩,⟨⟨(R u1 Z383 1),Z2847,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3994,Z1031,Z1031⟩,Z1614,Z2311⟩,⟨⟨Z568,(R Z3260 u125 125),Z568,Z568⟩,⟨Z1178,Z4095,Z1178,Z1178⟩,Z1752,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z720 71),Z3598,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1381 27),(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2762,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z916 27),Z3935,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1520,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z434,(R (R Z2884 u64 64) u184 184),Z434,Z434⟩,⟨(R u6 Z1067 6),Z4016,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,(R Z2353 u48 48)⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨Z771,Z3649,Z771,Z771⟩,Z1415,(R u70 Z1941 70),Z2646⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3774,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,(R u71 Z1991 71)⟩,⟨⟨(R u7 Z297 7),(R Z2802 u120 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3958,Z978,Z978⟩,Z1544,Z2238⟩,⟨⟨(R u27 Z477 27),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,Z2396⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4158 u120 120),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1837,Z2547⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2713,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z3899,Z863,Z863⟩,Z1484,Z2038⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2819,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z3980,Z999,Z999⟩,(R Z1581 u91 91),Z2280⟩,⟨⟨(R Z550 u140 140),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,Z2422⟩,⟨⟨(R u7 Z688 7),Z3505,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1336 27),(R Z1874 u5 5),(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z163,(R Z2750 u125 125),Z163,Z163⟩,⟨Z894,Z3917,Z894,Z894⟩,Z1506,Z2126⟩,⟨⟨(R u65 Z399 65),(R Z2854 u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨Z576,Z3294,Z576,Z576⟩,⟨Z1187,Z4100,Z1187,Z1187⟩,(R Z1772 u43 43),(R u112 Z2476 112)⟩,⟨⟨(R u71 Z727 71),Z3606,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1386,(R u6 Z1912 6),Z2625⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2767,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3940,Z931,Z931⟩,Z1526,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z443,(R u57 Z2928 57),Z443,Z443⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u112 Z2358 112)⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4122,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1808,(R u57 Z2502 57)⟩,⟨⟨(R u112 Z778 112),Z3668,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1425 u91 91) u124 124),(R u70 Z1949 70),Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3820,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1465,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z303 71),Z2806,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3966,Z984,Z984⟩,Z1549,(R u107 Z2251 107)⟩,⟨⟨Z501,Z3204,Z501,Z501⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u70 Z661 70),Z3445,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1300,(R Z4164 u120 120),Z1300,Z1300⟩,Z1844,(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,(R (R Z2725 u61 61) u181 181),Z88,Z88⟩,⟨Z871,Z3903,Z871,Z871⟩,Z1488,(R Z2060 u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2824,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z3984,Z1003,Z1003⟩,(R Z1586 u91 91),Z2289⟩,⟨⟨Z554,Z3246,Z554,Z554⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1736,(R u112 Z2462 112)⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z1881,(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z189,Z2754,Z189,Z189⟩,⟨(R u27 Z900 27),Z3925,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1511,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u65 Z411 65),Z2860,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,Z1627,Z2334⟩,⟨⟨Z580,Z3317,Z580,Z580⟩,⟨Z1194,Z4106,Z1194,Z1194⟩,(R u107 Z1777 107),(R u112 Z2482 112)⟩,⟨⟨Z735,Z3632,Z735,Z735⟩,(R u60 Z1390 60),(R u6 Z1920 6),Z2629⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2776,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),Z3944,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1531,(R u107 Z2204 107)⟩,⟨⟨Z451,(R u121 Z2943 121),Z451,Z451⟩,⟨(R u70 Z1089 70),Z4027,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨(R Z627 u69 69),Z3378,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1251 121),(R Z4136 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1821 u164 164),Z2511⟩,⟨⟨Z792,Z3691,Z792,Z792⟩,Z1431,Z1958,Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2698 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3825,Z845,Z845⟩,(R Z1476 u125 125),(R u71 Z2004 71)⟩,⟨⟨(R u71 Z311 71),Z2810,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3970,Z988,Z988⟩,Z1558,(R u107 Z2258 107)⟩,⟨⟨(R Z521 u91 91),(R Z3208 u125 125),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1715,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1312,Z1849,Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3907,Z876,Z876⟩,Z1493,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z376 1),Z2843,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3990,Z1022,Z1022⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z563,Z3256,Z563,Z563⟩,⟨Z1170,Z4089,Z1170,Z1170⟩,Z1744,(R u112 Z2466 112)⟩,⟨⟨(R u7 Z704 7),Z3546,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1376 27),Z1889,Z2610⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2758,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z907 27),Z3929,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1516,Z2154⟩,⟨⟨Z425,Z2875,Z425,Z425⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1633,Z2339⟩,⟨⟨(R Z601 u5 5),Z3321,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1215 u120 120),Z4111,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1784,(R u112 Z2486 112)⟩,⟨⟨(R Z761 u48 48),Z3641,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u60 Z1394 60),(R u6 Z1925 6),Z2642⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2785,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z3948,Z957,Z957⟩,(R u27 Z1535 27),(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨Z459,(R u121 (R u107 Z3039 107) 121),Z459,Z459⟩,⟨(R u70 Z1097 70),Z4032,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),(R u112 Z2367 112)⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,⟨(R Z1263 u91 91),Z4148,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1825 u164 164),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z802 1),Z3743,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1449 u157 157),(R u7 Z1968 7),(R u60 Z2658 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
