import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 25233924152) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 8523341855) (lf 52232909905947)) (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 12282224791) (lf 3547567) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 3506535) (lf 2214846491) (lf 2214846491)) (lf 2039993) (lf 5436465225) (lf 15906726093))) (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 17046683653) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196298414) (lf 139103053766869)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 8634112179769926238370)) (node (node (lf 972865490509791368) (lf 3162443) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 6107586579) (lf 69826438324327))) (node (node (node (lf 1122439) (lf 2089213) (lf 1122439) (lf 1122439)) (node (lf 1044936280432230536) (lf 14362001415) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 4765294659) (lf 6376054863)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 139650191573046) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3342675) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947558) (lf 15906480331) (lf 59930565173323)) (node (node (lf 6644097059) (lf 3539321) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 118761551593620) (lf 16040911023))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 13208364209916567371846)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (lf 855784546461073558) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 55528357404707) (lf 3539327) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 122060287959190) (lf 1941737)))) (node (node (node (node (lf 286739) (lf 16712016089) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 14630469637) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216705583) (lf 1558297154224209946)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 58829979639883) (lf 57731273498697)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 14027448525) (lf 130307900350637))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 12416589991) (lf 1105937) (lf 12416589991) (lf 12416589991)) (lf 4228358201) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3359011) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 138550545711156) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 59930430971973)) (node (node (lf 972878685320413320) (lf 3342667) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 846777897163571364) (lf 139653681234026) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173398221003) (lf 15638241481)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 186922681647172) (lf 69826438324271))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 15301640199) (lf 58827026571307) (lf 58827026571307)) (lf 5033746499) (lf 8523603999)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 14832738501) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 4094074909) (lf 52232641470535) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 1144036915530088606)) (node (node (lf 117110136348821) (lf 3326265) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 114912455614601) (lf 13208364209366475784230)) (node (node (lf 10478020867438799962132) (lf 3473761) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8120639543) (lf 14027448523) (lf 68726792478821)) (node (node (lf 10773348923200854310916) (lf 1106053) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1135011022429913244) (lf 119311441764553) (lf 1908913)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 15435874309) (lf 15503515811) (lf 15503515811)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 1695919) (lf 3326229) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 15772459235)) (node (node (lf 12416376981) (lf 3211591) (lf 12416376981) (lf 12416376981)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175328519692063703115) (lf 1621361843598295112)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 5839167571) (lf 15906676941))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 11879620745) (lf 12214255623) (lf 11879620745) (lf 11879620745)) (lf 4094107681) (lf 1135028616763703452)) (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 13134568226422340206628)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 7315497035) (lf 15638241481)) (node (node (lf 88521290514576) (lf 3539315) (lf 88521290514576) (lf 88521290514576)) (lf 855786745484361882) (lf 186922681532436) (lf 13503584176538449985582))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 69825364451359)) (node (node (lf 10182836931262867980292) (lf 3277107) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (lf 44535120453701) (lf 1892455)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841255) (lf 1695823) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 1540282755446358038) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 23623090256)) (node (node (lf 47832446984211) (lf 3473723) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 14832345243) (lf 3391845) (lf 14832345243) (lf 14832345243)) (lf 12416639157) (lf 14966972619) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 12080021509) (lf 99517413499043) (lf 99517413499043)) (lf 4228341815) (lf 14564384969) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 208915598770236) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 16643981317) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 15504007363)) (node (node (lf 14564139159) (lf 3408201) (lf 14564139159) (lf 14564139159)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 6107619411) (lf 139104127590605))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 13422362631) (lf 828759099600830600) (lf 828759099600830600)) (lf 1441185969645944864) (lf 6376087639)) (node (node (lf 82814444134824463330082835) (lf 3227943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772698647) (lf 12249124497688531386436) (lf 16712016073)) (node (node (lf 3422855203) (lf 3424633) (lf 3422855203) (lf 3422855203)) (lf 4094124061) (lf 121510330671253) (lf 16040943823))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 16912449543) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 12147925139) (lf 3473717) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (lf 12101424440460528091144) (lf 61029808365639)) (node (node (lf 981886983818403986) (lf 3391835) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530086) (lf 7449747535) (lf 131407411962027)) (node (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 122610110881991) (lf 1958121))) (node (node (node (lf 647175) (lf 3326221) (lf 647175) (lf 647175)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 23622975520)) (node (node (lf 10256777044239291965446) (lf 3375425) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (lf 8560226109437932765320) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 16711622839) (lf 16040845519) (lf 13429788191944845393964)) (node (node (lf 15369347237) (lf 12482723845) (lf 15369347237) (lf 15369347237)) (lf 4228309039) (lf 16711885013) (lf 1851570))))) (node (node (node (node (node (lf 155655) (lf 206716307046456) (lf 155655) (lf 155655)) (node (lf 30239724199971) (lf 14228168788) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 50033349713947)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 15436226662) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 14429708439) (lf 3457347) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286643) (lf 138552827412566) (lf 33538930286643) (lf 33538930286643)) (lf 58829040083011) (lf 1071983720075411622)) (node (node (lf 2214846487) (lf 3211625) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 5436448841) (lf 15906726061))) (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637157) (lf 17046741118) (lf 11879637157) (lf 11879637157)) (lf 1144019321196298398) (lf 121510733455517)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 1876069)) (node (node (lf 972878685320429716) (lf 3195211) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 16712016103)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 102157552558725185994768402) (lf 61030076833871))) (node (node (node (lf 1237127) (lf 2089209) (lf 1237127) (lf 1237127)) (node (lf 1044936280432214152) (lf 14362402902) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 5033730115) (lf 8523604055)) (node (node (lf 12013723795) (lf 3260715) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947542) (lf 14027432133) (lf 59930564976683)) (node (node (lf 3422904355) (lf 3187075) (lf 3422904355) (lf 3422904355)) (lf 68723570860077) (lf 120960574849172) (lf 17114718415))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 12147990677) (lf 3506487) (lf 12147990677) (lf 12147990677)) (node (lf 3691405347) (lf 136352864600136) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 7449731143) (lf 1062978719843958954)) (node (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 118761685827734) (lf 1941713)))) (node (node (node (node (lf 548883) (lf 16711884985) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 14630821978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823216705567) (lf 1558295504352788506)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 118209782145171) (lf 3227973) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (lf 94902964506261946789871642) (lf 14027448521) (lf 139104127639757))) (node (node (node (lf 303109) (lf 210015244632158) (lf 303109) (lf 303109)) (node (lf 15637880999) (lf 1187975) (lf 15637880999) (lf 15637880999)) (lf 4228358177) (lf 139103053717661)) (node (node (lf 1812111379) (lf 3424547) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 59930430971941)) (node (node (lf 1269787) (lf 3457357) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 138555109113976) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679437) (lf 1908965)) (node (node (lf 270367) (lf 3391859) (lf 270367) (lf 270367)) (lf 855787295844221082) (lf 186922681647124) (lf 69826438291535))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 15301927012) (lf 58827831877675) (lf 58827831877675)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 46731190509587) (lf 3244337) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091763) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 8389107765) (lf 47834326425623) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 1144036915530023070)) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 92484965266054652776169490) (lf 119860995244116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119310502125705) (lf 128108608643271)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 14027448519) (lf 59930565189709)) (node (node (lf 11611185315) (lf 1187845) (lf 11611185315) (lf 11611185315)) (lf 1135011022429847708) (lf 136903762043093) (lf 1712305)))) (node (node (node (node (lf 1335429) (lf 25502392428) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 15436128358) (lf 12282355879) (lf 12282355879)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 14563860629) (lf 3227975) (lf 14563860629) (lf 14563860629)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 15638257893)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 6107603027) (lf 15906676909))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 15637880997) (lf 12214919222) (lf 15637880997) (lf 15637880997)) (lf 4094042145) (lf 1135028616763637916)) (node (node (lf 3422740499) (lf 3227941) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 117659958689846) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 13134550210374361710628)) (node (node (lf 50031738740763) (lf 3244369) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 5436448837) (lf 16712016073)) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 121510599237829) (lf 13503584176538181550126))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 10182981046450943836164) (lf 3375413) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450159) (lf 138550948364346) (lf 1450159) (lf 1450159)) (lf 57729796874311) (lf 61029942616163)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 5436465227) (lf 130307900334283)) (node (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 1540278906820018198) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 23623090208)) (node (node (lf 47832447049751) (lf 3522875) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (lf 128106595131529) (lf 131407143526567)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 16040714443) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 12080685108) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 16711885015) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 208915598770236) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 120960977551514)) (node (node (lf 401425) (lf 3326231) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 14563844233) (lf 3424585) (lf 14563844233) (lf 14563844233)) (node (lf 103916265447603) (lf 139653278580836) (lf 103916265447603) (lf 103916265447603)) (lf 129207314784459) (lf 16712016103)) (node (node (lf 14966595743) (lf 3162479) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 5839151171) (lf 139104127590573))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 1044936280432230564) (lf 13422878792) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1441185969377509408) (lf 6376087631)) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 10404369013426501156891) (lf 3195219) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680279) (lf 14027432139) (lf 1925227)) (node (node (lf 6644080675) (lf 3449251) (lf 6644080675) (lf 6644080675)) (lf 8389107771) (lf 120960776315076) (lf 16040943791))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 122610245099679)) (node (node (lf 14295408787) (lf 3506485) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (lf 12101532526851584983048) (lf 61029808365607)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 5302214727) (lf 129207851638955)) (node (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 122610110881943) (lf 16040927441))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 1859683)) (node (node (lf 10671546515) (lf 3408193) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 125358687682646) (lf 12550824099) (lf 12550824099)) (lf 8560262138234951729288) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 1515701) (lf 8781650092566125297862) (lf 13429788191944442740780)) (node (node (lf 15369412773) (lf 12483338298) (lf 15369412773) (lf 15369412773)) (lf 4228309023) (lf 16711885001) (lf 2039929))))) (node (node (node (node (node (lf 286727) (lf 206716307046456) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 14362001413) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 1558297154224275530)) (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 14429905047) (lf 3490115) (lf 14429905047) (lf 14429905047)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (lf 58829979623499) (lf 1908841)) (node (node (lf 4228128799) (lf 3342697) (lf 4228128799) (lf 4228128799)) (lf 33539064487979) (lf 12396576851988690042896) (lf 139104127639781))) (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 139271) (lf 11208532105) (lf 11208532105)) (lf 1144019321196232862) (lf 139103053766861)) (node (node (lf 1712273) (lf 3391773) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 59930162520133)) (node (node (lf 972878684649324680) (lf 3244363) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103915996881045) (lf 136355146301546) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1744981) (lf 61030076833839))) (node (node (node (lf 1368199) (lf 2072825) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 6376054815)) (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 14832771277) (lf 61030076801099)) (node (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 990910679573102740) (lf 17114718383))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 12214255633) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 1144036915530088654)) (node (node (lf 14295474325) (lf 3522871) (lf 14295474325) (lf 14295474325)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 3825655861) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 55528894341157) (lf 1105925) (lf 55528894341157) (lf 55528894341157)) (lf 851282596235411612) (lf 999917878962077846) (lf 1941681)))) (node (node (node (node (lf 548899) (lf 136904835801273) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 15301640197) (lf 11745419427) (lf 11745419427)) (lf 69823216672815) (lf 122610379350219)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 118209782210711) (lf 3342661) (lf 118209782210711) (lf 118209782210711)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 12175256455500821782594) (lf 66527500738633)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 14027432137) (lf 139104127639725))) (node (node (node (lf 565253) (lf 210015244632126) (lf 565253) (lf 565253)) (node (lf 15637733513) (lf 12080021511) (lf 15637733513) (lf 15637733513)) (lf 4228325409) (lf 1135028616763703500)) (node (node (lf 3422724115) (lf 3522851) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (lf 98531217821735768226848774) (lf 59930162274341)) (node (node (lf 32437673631771) (lf 3490127) (lf 32437673631771) (lf 32437673631771)) (node (lf 828761849185206420) (lf 139654620758136) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448843) (lf 136904835899593)) (node (node (lf 270365) (lf 3424627) (lf 270365) (lf 270365)) (lf 855787295844155546) (lf 1531270608053633044) (lf 69826438291503))) (node (node (node (lf 1646729) (lf 3195139) (lf 1646729) (lf 1646729)) (node (lf 58827026554915) (lf 15435874311) (lf 58827026554915) (lf 58827026554915)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 126456320278586) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091735) (lf 15906611405) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 8389107757) (lf 52232641372183) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3260681) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 1144036915261587614)) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 125358553464916) (lf 12282405043) (lf 12282405043)) (lf 119311039013061) (lf 128108608643239)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (lf 1405189058262908980) (lf 14966989007) (lf 59930565189677)) (node (node (lf 12148056227) (lf 1089553) (lf 12148056227) (lf 12148056227)) (lf 1135011022027194524) (lf 14564384981) (lf 1071986469257216176)))) (node (node (node (node (lf 1597573) (lf 208915598770236) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 15704342533) (lf 15503581351) (lf 15503581351)) (lf 140200551866551) (lf 122060556427466)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 15369789603)) (node (node (lf 14563942551) (lf 3260743) (lf 14563942551) (lf 14563942551)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 10805829787) (lf 3244397) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 5704933443) (lf 16980484301))) (node (node (node (lf 1613957) (lf 17114718431) (lf 1613957) (lf 1613957)) (node (lf 15637717129) (lf 12482723847) (lf 15637717129) (lf 15637717129)) (lf 1441185969646010416) (lf 1135028616360984732)) (node (node (lf 5570224147) (lf 3162407) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3260753) (lf 50031738707987) (lf 50031738707987)) (lf 31339772796951) (lf 7315529805) (lf 2040041)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 4094124085) (lf 121510599237781) (lf 16040943847))) (node (node (node (lf 368669) (lf 3260675) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 16643981319) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 83418980840616371454885892) (lf 3391797) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450157) (lf 139650460008506) (lf 1450157) (lf 1450157)) (lf 57729796874309) (lf 57731273482311)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 5436465223) (lf 130307900334251)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 95509714816837451367415836) (lf 1540282755446259734) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 193520355377184)) (node (node (lf 10256632915856606773254) (lf 3277117) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 138552693194836) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769540) (lf 127008828350631)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (lf 1515703) (lf 14966972615) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 12214255621) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 136903762026697) (lf 203416228479026)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 16912449541) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 122060489179290)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 14564139157) (lf 3457353) (lf 14564139157) (lf 14564139157)) (node (lf 103915996995749) (lf 128658296356966) (lf 103915996995749) (lf 103915996995749)) (lf 120410416439491) (lf 15638257865)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 5839151123) (lf 9298226494919463764140))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 1044931881714614408) (lf 14227767303) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1441184869865881632) (lf 8523604059)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 130307497681061)) (node (node (lf 10404369013426501148690) (lf 3227987) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 30239992635415) (lf 13758980293) (lf 61030211084363)) (node (node (lf 2886000675) (lf 3473785) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 990910679573102740) (lf 17114718439))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 17046683655) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 12101532530700077023240) (lf 56631493189671)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (lf 828762948696850582) (lf 6375989323) (lf 1071986469458690250)) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 122609976533143) (lf 1958097))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 12282159251) (lf 3440961) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769480) (lf 8781695141208057757862)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 16711622837) (lf 1712209) (lf 15906726117)) (node (node (lf 125906229502117) (lf 13422362629) (lf 125906229502117) (lf 125906229502117)) (lf 8523341879) (lf 1117012018962530504) (lf 25233924200))))) (node (node (node (node (node (lf 548871) (lf 206716307046456) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 14362386518) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 1558297154224275482)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579221) (lf 125358956118106) (lf 31339638579221) (lf 31339638579221)) (lf 58829174300739) (lf 66527500755045)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 114912858317001) (lf 130307900350669))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 15637733541) (lf 1187847) (lf 15637733541) (lf 15637733541)) (lf 1144019320927797406) (lf 139103053766813)) (node (node (lf 1204243) (lf 3440925) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 972878685320429704) (lf 3260747) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6936804533563976614036) (lf 138554169589866) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 46734814781461) (lf 69826438324303))) (node (node (node (lf 1630343) (lf 17047716088) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 14630838362) (lf 32438747504683) (lf 32438747504683)) (lf 6644342851) (lf 8523604047)) (node (node (lf 801725406134829203) (lf 3178801) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 1062977070778040516)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835849238) (lf 15906513101) (lf 61030076801067)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094074925) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 12215001142) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 1004422578034032798)) (node (node (lf 14295670933) (lf 3211577) (lf 14295670933) (lf 14295670933)) (node (lf 3959840803) (lf 139651399532616) (lf 3959840803) (lf 3959840803)) (lf 119311039013063) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 10773132750418740527108) (lf 1089543) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1135011022429913260) (lf 122060220711062) (lf 1908945)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12282290339) (lf 15301910628) (lf 12282290339) (lf 12282290339)) (lf 69823216672799) (lf 122610379350171)) (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 15504023779)) (node (node (lf 7896026205551422750854) (lf 3162439) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 12175328513094859710530) (lf 1621361843598311496)) (node (node (lf 4228112407) (lf 3539307) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 941365585509941392) (lf 16980484325))) (node (node (node (lf 1122437) (lf 210015244501054) (lf 1122437) (lf 1122437)) (node (lf 12416589989) (lf 12080701492) (lf 12416589989) (lf 12416589989)) (lf 4228259873) (lf 995415378645057692)) (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 109963377180726) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 13134568226422340206660)) (node (node (lf 32437539397651) (lf 3178833) (lf 32437539397651) (lf 32437539397651)) (node (lf 846776247694688404) (lf 139654889193596) (lf 846776247694688404) (lf 846776247694688404)) (lf 5167996997) (lf 16712016101)) (node (node (lf 10805829789) (lf 3506547) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 1531270608053633044) (lf 13503516619794991923246))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 3227955) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 128655343566906) (lf 11879702701) (lf 11879702701)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 8389107741) (lf 1540282755446358086) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 6376005665)) (node (node (lf 47830836371475) (lf 3440955) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 114912455598217) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 13893198023) (lf 68726792478797)) (node (node (lf 15369281699) (lf 1187973) (lf 15369281699) (lf 15369281699)) (lf 1564735) (lf 136903762043081) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 25502392380) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 15704563818) (lf 15503646887) (lf 15503646887)) (lf 140200551866543) (lf 122060556427418)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 15772475619)) (node (node (lf 14563860617) (lf 3342663) (lf 14563860617) (lf 14563860617)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 5704933395) (lf 16980484269))) (node (node (node (lf 1105927) (lf 17114718399) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 12483354682) (lf 15637880969) (lf 15637880969)) (lf 1441185969646010400) (lf 1826911)) (node (node (lf 3422773267) (lf 3211559) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 13134568226422339960868)) (node (node (lf 10404224882845128286226) (lf 3293521) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930775) (lf 7315497029) (lf 1908937)) (node (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 119311307415701) (lf 17114718443))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (node (lf 10994736881380318609451) (lf 16644104312) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235326147) (lf 122610245099727)) (node (node (lf 10537312403) (lf 3424565) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (lf 12101532530700077023300) (lf 61029942616135)) (node (node (lf 981886983952629915) (lf 3359067) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 6376005711) (lf 130307900137643)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 12617996332616565440534) (lf 1958125))) (node (node (node (lf 385031) (lf 3293453) (lf 385031) (lf 385031)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 193520355377184)) (node (node (lf 10256777031044682629126) (lf 3350935) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 139652204838996) (lf 12282388643) (lf 12282388643)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3506533) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 16040714439) (lf 13429720636300764741676)) (node (node (lf 12148121765) (lf 12214902838) (lf 12148121765) (lf 12148121765)) (lf 8523341883) (lf 14564368585) (lf 1859763)))) (node (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 16912523388) (lf 127005875364007) (lf 127005875364007)) (lf 860289795624386718) (lf 121510733455565)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 828750302433935496) (lf 3490121) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103915996995733) (lf 136354877866086) (lf 103915996995733) (lf 103915996995733)) (lf 129206509461699) (lf 1908967)) (node (node (lf 12819095707) (lf 3244399) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 6107586627) (lf 1957999))) (node (node (node (lf 581639) (lf 17114833145) (lf 581639) (lf 581639)) (node (lf 1044936279761125512) (lf 14228185172) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1597507) (lf 6376087583)) (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 138550679928886) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 125909316706469)) (node (node (lf 87421711769747) (lf 3277139) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 14832738507) (lf 61030211084331)) (node (node (lf 3422871587) (lf 3506553) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 120960776315028) (lf 16040911055))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 17046757502) (lf 102815948431523) (lf 102815948431523)) (lf 1017924579749298371) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 12101532530700077006856) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3539291) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 7449731147) (lf 1071986469458690218)) (node (node (lf 29140078338083) (lf 3506559) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 122060287959238) (lf 1958065))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 14429642899) (lf 3522881) (lf 14429642899) (lf 14429642899)) (node (lf 6863008549520194945170) (lf 128657222615126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 5436465229) (lf 16980484331)) (node (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341871) (lf 1794139) (lf 206716307046456))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0fb833107660f8440b8a1c99e301340924cb181da28146588a0117a628242f086590c6e33945104cb181da039c09185e1035232c2677c3fd1059252e33d82010df521864a586b510c225da676c6970df1328e100835c99332194640c94d0b9d0ce66518a1906721cd46404c959812204a640c363123e281440785f9140232541e58c8098132fec4e3491f8be6203a19cc9f119462864604836319322024076833913ea2f3c404891e86731c1419c872f0e4631a45068a1113fa19f42508bef19a61b92604ca051432328c1b189f11932202438280ed0e5e1c8c6348a0d142230244fe4c99901e17cc64c8a0499af066c0d84ca39432335c65189f099d721944ea8c8e99d3190c6724ca3908a328c50e4cb5805a00ac01488d5128a32d2651c3cb19452f9e0158029062a2f8c16b89f917ce0d6a651c02b0052328a673c3cb102d33961fe882e99c712843218ce1991e337e5ec85ce99bb26ec4a84cdb9716173a66cc9d71299335e66b8735193332641bf80ed19b2203c2fc8a0118922e146474cd987de0ff462389f499af28141bf85f319ab1cd44074cd3979225ba668ca1117de2832667c1fb0e561b22666c4a10dc1332e39f839099931a443fc4cc782a2031a662c02b0052306e16c8c1a99871ff44da89b710ca216c4ea8971105a2fbc3d08a0d142a33060fd872b18fb1a443be86c8910b155c63e485980fe21644424cbf87820e3a48fc705005a009c634872313fa247c5084cbd8b3218e43034cbb8fee1d7a65cc1510c3932de4a289cb12c932d618a87f30b5932ce22984c6996318dc3394caf8f5620aa656c85b128a16c2655c4970bcd32a60a883b0994f1e440374ca597f625ba651c3191943327c40b4bef805a00ac5f74c778f2a31da64fcb4b11ad32664218a20923f3264250891f130132066408c48993b2d2c4a34c9b8cfa1b8264cc7050402085c39c872f142227f450684a1192f19f43724c95908a2872649c2170df5324617a84150755323e321882e991b12dc5e84c8b89761be2644c217181d321e4158c8597f6258a641c2c3012532064a5881710c227425c2cb8513a931fe63d88fa98fb15644154c7b9396235263cc9cb12e131de3cb806e98eb1e843744c7391ba275c47c4c7190ba26e2637c8c7113b270c44e4c6d876610da635c9b9137623f2634c7391805319e0d3842698cb20bc2b2882c98c70bbc1d54c6180fe04e443e889f938a227a62fc64318bb20045fe882e98b7173c2b1882a98b3219462bc9d5105d31561ed83aa98a70ddc628c2f506b5312601680291891313e10b8a10989b26f45cd86e29897122c0374c498b2216b2623c2ed06e60d6a622c3bb102d310e32b85210c3931063cd806e987f13042f34c3d902e30ee4db8c399396272261bc85b1392205a61acbfb11a530ce2f5880e97a700b40148bd2986318dc4174c098cfa3022617c63d105d30b631b85e09857196c2f34c2983f60ca2612cc2511b9309e609882c984b2194611c9b510013086291861c983f305c4a24c1d90ca27544164c1b862a306646a8c1790b630564db880098272ff44004c11900626dc4e588d50629303e1768c0d86de0d72605c86112953026016802b004e1acc4b8885b1232136c24b85e2980f25d44d3894891b7252c4b688da980b272c4a24c0386fa203a600c1fb04752ffe4168bfd936a2fee4eb89d497eb19f45fa4bf98dc22fde5e489b497eb00b401586b31742200a5f9c6590bcd2fc624f86e097df19f43594bed85f20bdc0114beb936622e25f4c86511d52f9e4f589e5082610440494be58e3a1ef43804be385b62f86015802906292f7e25d8bd097bb122427f491f89b6218448f4bdb894e173c2b286e097b325444dd89da922726cc4894bd78942136a325c5990c962f5625385ce97a7164c2d64bd18bd2178a5cfcb9f11a92f3e176837306b92f3625d85ef0bc5230e45189a111852f2e16d83c106212f264eb8978978f11c43594bc58cfa1ac25e1c5eb0bc12f061508252977f110c297850d08ee24844e18906977b1b2c364854b0f2601ba5ddc6cb0d92152c2464bad8aee2eb25dcc7d30aee024a5dbc26b0ec92ed63da8764976719fc3b48748976319fc3b48b590e922ebe4e3898793ae261a5d6c2c701252eae34d8022975319fc3a74ba7873a185a5d2c5a9092e118422f4ba38d2a1fe25d0c971173f272c4db4b9d81e603c45a94b9b934e25fa5ccc0c90b552e5e20c866310792e561d581a70c2d2e4e0a886169723217c4ba4b8f88e216a25c6c5d10b562e2e5c2894c97131a5c3fc4b87909a003a5c2c86512852dc600781e516e12e0e312806e97030bec17e802296ff1d7c3b2829b0a8201ba5bec87d10e3016c427887096f721240074b798d3a148c3b14b778d3a1a7c0114b75819e2dce0078b7180b621244e1886e96df0d045b6c9b516d7275c46e4b6596ca21ea5b4c94d10ca26d43fe4b6792422d964e1892e96c71e343c5806e96c314845afc65d0c292d763fb8b3e96b7101c4164b59879620525abc4bb0bbd2d5628e845e96a708141038b51801e01fc42689c510f92d3e43e807e969b204c5a5c85d13992d2622b84550eb92d1e1ba8126968b084437f4b43820a178a5a0c4bb167f085c37f4b3d8dea0d8259dc0e70b812ce61b48800966f07ec3654b35966207ec599c36306522cc61b4836b1529) (ReplayFast.packedGroup 6 0x202c5454dab85c20d0a6d4c0a3013e1cd41214b4b969625ca6a0c0a3013e0ddc121487d90fa216c4db8d409b4f1c1c3fe4da589421b926d1c7a10dc535060ee80a3013e1ff43828d409b4321045494d9f88de1aba6cec4650932136a6cdc59b16f536661f883429b2f0bb45334d958142027c0408a2b01ce0cb408f82f305da043a6c9c769102936462f885ed14de34f45394d8f8b2a165c5b94d8d85e20bcc0114d8b8cfe1dac23986ae9b131da46c24d87908a1e726c2c845151d35fe17087f490fb0774051809f10fa2a0c6bf8a8b0e46360e40582429b0317bc2f58a6f08e229ca6bfc87d15060774051809f0106017c38f823d0402084410b826f04861a8c38f8d6d15260d8c53380a50146020c040806100be20044da886511ba275421383fd068220b416b82e10f3e29ac3f6879d10420ea26bec79f0df12e1e1f78360916f003c45b884d938a2132427c84f08d62e1a6bdc1ad16fb2df403f4d77850a35c613f84349adb0294051806100be1ef4420879d0fd9359e142827f087922e616c834290fb27240ee8a870cfe359c6b6880b15161ff44da886512f227546b88a6303c607946bb8a930f4226ac4c48a2713d6028c04f80950dc61b84100823d0e6e29bc24d849f105620b4157819300fe21f443f884f10a6213445f89231172003c10482df080e1fd412985a11af31d3c3a585310a1935de4208a8f1aeb1da45ac4d71950e35b44058a8b0ffa26d443289d506de299c6b98a93108235c45474d738f4233ba6b8c9c91ad535be0d583fb087535b64e4867f0146027c11c82430402202454587fd136a21944bc86e30f422a4c4208a8f1ad71da44094d6986fa090a6b3c7070e122a2c2fd8a6e9acb0ed421b4d6381da179a6b0c23d0f3e08043714d5f86d6357616d83b50621356e33f80a5013e1acc5e3846114de356639b84f89aaf1c9437c4d55842e0d826a9c86f00b535461b388009a7318dc31e8d389a9f0f2c1b58d4d902e352e61d88009a932d344dc4d47936e351642d89c919cd350e10b8a669a83090c69fc363100134f638684710d5d34ee4db87fc9a73185453d4d3787de0ea269ac49708c213e25bdc84b16f534ce25085ce9a6326fc60585aa9a5f11c43578c070b5134b6416882f0aca1924695c07f0f5e220c4b089a29a53092c12886070c0a04c409a850b0a0a2dca490c9c312410fa622a853d09250f9e1f4806907cd349e33e867f163e1ed45924d25902e271c43289d516b5348e10b82408a8f151c2a186c69a431f0410d86fa97cf130c5f34d1f8a92123268ec5490925346e3de8a829a331a3c3654d17960a17ac57b4d158c7a2c32689c5e109ce179a5c1c6271705344625c86f89a1717b42f14d038e3a1bea67dc63719c9335e23e86ca99870dac4004bd797421ff246ac20d047d0ce619c88d517ae342a65ac20f06b92f5e19c88d506c632d45028bd7140231244a2885b136e1ff467d8705067203b44f589e5004a0bb46078d03042e28443838a0d03f60cb406c80e300461a4c5de4cb586722f5c46a836301da335c2f889fd196a34441b489f505da303c1ad821707de28442f3883919862882688c7050e1a1c2c5068d111421335e19c8bd701da335c2f18cb593fa125c6898a11098232d44fe80250e0a1c34506868f03f62eea689c70b1969335e46a836301da27ac0268127024a05cc06c8d1319ae1792689c8d5067203b44f280250966008c67d8d03841e303a5ebc8d506722f5c6854c4f93b6305e63887fc97af340c2fb89fd182e281419c80ed1a2627d46078bd7189d344e19c836911a934463478d0f83f61b243eb86f8996b00b40138cb49a1b269c48e4d03867223546818d0b86d627c2636cbff0ff92f5e5eb870b18d9340e1b1833901da27ac01280e7024617042df81770a9201bc0fb832d05da33ee1b489f4982f33ec60b89f099f723541b58338996b136c636c91d10be26f43fe4c1781da17b42f088d506c627ac07381231a0616fa46ac33918da27c446a8a01182e32d25f3c7bf0df1235667d833918da27c466289f501da00ac0148be7140a20044da89b710ca216c4ea88d5062a2f8c16b89f906b60fbc20a8c8f14412f9e19c8c6d13e233144fa80ed0bda178c2f08575183203b45f34cfb867231b44f88cc506ea27d267ac7670d8d31b667d8705067231b440389b7137a216c42f8945123a33d46248a010bee27f45eb871f142133d667a8c6c9a1318e43394d07892e1c0a681c17719ad33ee636837b067233d440089b5136e26f4432885b10be23744ea8945139224746248a0101ce17dc4fe8bd71422340c67d89f49a0b1ef437d4d0381da0bb4680c21706b933ee67d82d70fee0bbc4fc8cfd14421ef437d8cff87e208041a04cfd880e323a67dc32b076633a45108841143a20543fc8b890d1e33e650a876914192f5e01680270e162f5a67aca050bda33d45004cf7854e10ea67ac339005a00a4679c801195a26da658cc05136d31b61bd833901da32c44fa82ed06b60fbc6798a05100226dc4dc885b10ba251447e8c491402039c091832b035231b2679c0ed05da0d741ad82c3067233cc5008c1f13d627945e98a090bc6178432d8575012533ce07680e7024a08941964cb186f60ce407689eb004a20044da89b71372219442d885d13aa25144e489671962312450080e7024617042df854902ee)) (q (ReplayFast.packedGroup 6 0x2a4c0418081084e33944ea8865138e205c1d983cb0776298c6318a6a9c731fec4234e378142027c1b1836714c617b471ac0e7025138ce60488169c6320045454e2f981220aa714ce151c4238a44234ded814a027c382870d1bd938b66a487fe9c57313c4154e29909617ac66a8e15152638845478637010a020402f805d06e60fb453183cb102e271c43289d5105e0fbc1fb8a6b05ea19ac30783aa9c4f19cc40b8e2598722592711c0a1013e04141bc81269c43212c04280810c4219aa70fc6850dc12ede34f8bb69c3b0b641884e1b8256181a6f0c4971bc1315e0648c569c3303841974e178142027c1b1836914ce04142f681269c2b01740308659108218ca702c1051a15365e215867298af11842e048539bea1fe2425c06100ba214c42586590c5d212e43e885314e618dc030805d152618bc306860f109625c4382877f0106017c41187d9108a1d843ae8a8b03b21fdc3fe826d136a0eac43283ef18ad25c6051809f1c261e7c3da8a83108a2a2c41589d510ca26d44008da706c60dac53f8a6310df07ec121484b950e2a4c39d8a2713d60254702882b105e1e7c15987a70f422a0c4228a8b1b2e26dc4dc885b10ba25144b889670ce6061403f887b109621bc70987050e261c7453f8a6f0cfe362c2388bc71a7a16c4143816300b5384e05280a3103e1fb2702c73b13aa21944da8dbb1b2f1ff440087051b2e29fc386870714de2a0c25d8e049b2f0294051808501061e3c3f687d50d1e0dac1b487f91b2e298a708c3ab14d5383e3cf882a9c1b25f442e89db1055382e39c8e0986ee203a703c7670d5d3816052809f0ffa1c142f884fc9c0721944ea8ce49c031ce42f7880e9bff276c470c9bb11c137f64ed8dfb937625f26fcc9df181616a25d2c9571352275430287f51056140433d87450f3e1d745434b8d8d2e1d72475c105024d21f6030805d0c69214e04280810cda018402e863501020214333860d0bfe29cc53b8b8d0c6e28ac4f7887d0fee20fc54585fd11d6214c1798023174a20041768d7f86d2299a429ca8b0fee18dc51589ef14c6214c53382f900462e94661485394c62a2c3fb82d70c6e28ac4f7836710022e945c08852974b16444da89b710ca216c4a68945174a173a429ca8b14c60d9c19985910c6e029404f808300be29ac1368801136a26dc429886510b625344bc89a9128a173c2d4849708c213e43828d7f150e1d8c3c28a7f0eca1e7c3e38a830cfa08143714d7f8d1a35fa475ca7315160b5c04080850cce17fc53b863703660bec17882f714d6298c53383671002214e5338a630b22289c4f589b5136e219442d88eb129a25142e885cf0b52360405480f30882033c007885110a6228409c8a6714c60fc46fbc3b5071d21f604080850cce183c5c6863710f937d600e801f0d4137164a789cb135521f63fc887d1b8937ce2c884a11bb311c42e78b8b0b51356e052809f010a28ac03089ef099a124c27c487d94e629dc051809f0ff617f443e8cc310021ff4531836306d21c145338243048207ec10b8dd890fb1644052809f145627bc4da89b71372219442d885d129a25144b889670ba2173c6c085a90ce219cc07680a9092e032423084410a6606b406384f916ee1c145438bab150637cc011869314fe21f46ad4df3950e289c4f5809503661a540078a7f109221f44258bc510de1db402d4bab945627bc34c8baa9be3028404f8363024d3766541870714fd2e365398a771be22a2c5c680a1013e049c0908363019237644004df1810a0204030805d0cda20fc31a4cdb99b636025c6ca730c6e0214040806100ba19b431a8dc514ee03b42c88b8d0ba203244a68df110ca298c4da8cc29be3028404f837b025137be0fd832c9bdb13fc5374b8d8b222e326f5ccd9136937a627e8a6e9bcf210c5498a87101236a433f86a30c863624358896f10ca27546eec0a50146018402f8ddc9bcb1e7c3f64de38b2216a26f0c79f0dc1377e051809f06ee348a69acd350b9d3776415879f1b0f361c3f64ddb8c4218526ebc3ef105d217e1bb835c866f36a454380c910be2a3c4228a8b150e36a46eb8a730cfe0cdc53b85f114de25d63868bd7178d0cde5458a871b52375c2e385fd150e36a46eb8a730b22032408e86a3014a028c04f8a2b00be27bc6ed87050e0e25d454182411ada072410b8a9303fe299c32180d9004612d427c84610b5a250c4a2886510b625344ea89b70ba2323c19b88009bb729cc3fe8dd9936e216c4a28d809baf032442f8a8f0cfe029405185f90bda17dc5458a7714de1c343fe89b5136e219442d89d512e21ac43b388411526190c415879f0f421fb46eac71f1505364618c88618766209242fc67f0ed2217c53985f90bee2a2c537870d1b8d217e42f8a8b1026273442e894712e636046c88a7690bf217c2fd8a7714de11c44308d809ba7190c5494d818b2216aa42fc5eb1b02217c5394dd193aa21944b186729b9f1ac45a6cb4d12e537366668a829b9735244004dc990b627244094dc797ae1ac26e2c83f1515370e10e87029b83087437f4dbf8e1a29ba6dec06100ba16d43174dbb908a2a2a6dcc5270c3936de1fb8c2e9b6b306418c49758146027c382824290bf1ad44ba885f129216c247fc6a10ff1218e43188fe9b67149c30d4db18f421b826d7ca931b5b190c4154da983ba21f45458da910fa) (ReplayFast.packedGroup 6 0x299c4258eb10bce34fc041805f13de28ac541881f06d220044dc89bb13b635cc4168a870f3e39cc07f8b7691cb24044724eb19b7e3ac45498eb30f3e0ff4613c369184d3ace4028e130e0a1ff44dc89bb13b6207c541808300be27bc51580851ae62a1c739869d0e6e131a739c7f90eba1d7c29181d71ce53ac6402884b0106017c4f78a2b010a01842608eb30ff22e04752861d0a4e1dfc3da875f03ae09b2750ca7710963ac42f385e11d4213045f687f91d671bac3788e129d4320144258a2b010a17c4263845b1d413ac60828a769d5f2e6c3704dbf908236fa756c01f018236e26dfca8f00ba018431a8dbf1d571ff44db89cb139237a66228de89b7f029405187051d5a2a0c3de87ed1d561a5c37c877d097636fc53f4eab9ada1a3c7554ead8e0e1c2c53f8a6f0bd239ea755cd6d0ff2212c04180810f7a1c4c41e86fb10b60d4420f4ea98eb60ec2753c1d916ee09ba752c08100ba3a8e06281529d43116430e8e9d0ff12fb64f78a2b17d93a7e1ba835c9d3b020402e82f505f2054a74dc68f1d330bb43fc4e978f3e1d7a74ace1114c53a1e23885b09c2327bc5158d8d0ff137a642d8a6a9a8f1ff44dc89bb13b633ba69fc3fd14cd2e9606083aa900b0174030862f1a7e29fc7438a8b1a8e201453d884b13de01845d28841152637a431e8a770bbe130425d848f1bda38ac3cf871f1c2537a65d2871f1d0e2a2c6a38a7b0c72166469f8a7f100a029404f8e1310821e7c549882b13b626ec4a889b90b9e1ff424b870d1bd12e967438a8b1a8e34fc53f880514f62a0c383867d174a384c3cf8e1114ee166431c8e8d14de3a4e2508e918b9e1b84747cb9b12a53a36052809f1456021427e84ff08f61332708cd4710823a1c5458a831a7e29fc3838d47100a29ec4258a930c7a208c7084ba5974a2a0a70bcbfd10552e967438a8b1a7e29fc3838d47100a29ec4258823103e2104549863d1c2229dc5d28e409c23384470b8e77105d3a2e17f87f89d132a0c3d08a869d0f21146a34e858e46203a73fc8131cfe2732741c0a501461d9c3b487ed0f6a2a1a740c2110df534fe02e80611a7e18ca73dc7050e1639ea48ec9a7123a136a73fc9bb12a2173a73ec72d17b939ee5ee8a6e9a7f34fc3958e129cf316646994e7797fa1ffa5d2c64d0b3226dc4dc89b5139626ec4eb895913b62e92708c3ef010201741fe83f714ce29ac17a83ab02aa03042f04ba5974a181c41782d702560fbc1c48e1097bb029404f8bdc9ceb0bbc3fc4e73970209b2738c7fd1cdf32c42d44e6d89121cc43634e6b85e61fe269fc79f14f60174030878f1a7e1edc3da869115262a0c4228a8b0c5e18f441589db137626e43fe87050e161b1c2448a6e9a7f1e3c3cf880514f6028404f805d00c239ac34787130f7a1b1c5498845151618bc31e85b91056276c4dd89b91a7e04a2735c083010a21043ea4e698d1e07ec38c86ca9ccf26dc4034e6587ee20b2731c9cb048a23b41c64e61876a0b6c1894e5f8cfe1ac272ec343173a0d0243fc87f00fd37363cf87bd1c7a373272dcd490ff938c625085d29b7b30ec3fe496b8e261b1a402ca7b0142027c02e80610c5e18cc6de8e31023e0d8c6d085f9151617b453b85f714de25ac2cc86391cb6323c0c7882b05661e7c51380951c261c1440289b7136a272c4eb8959129a181430385cf0ab602c403f88811342226467280f49cb7276c4ea89bb13ae25444dc89630b9e201c26986709ca3385c4034e3181da2104549896b8c7a17b42fc8a77151616642e8894d12aa275c4b68963136a277c3398c8f10561e7c7098705085a201a42ec96d12d5216e030805d0c662a3c432841514ce212c515806100ba27bc31a8e510ff20b5c5c082ef0746298c30e83cb06ca115440b89c9139a216c42e89b711ae0c4c06485c10bf238c2728c865082a299c4218a8b06d2200454787f7145627bc4db885b1392396c5438813102e1da41d98a7f1ca21a5434983af02a2008a72dc9b710b627243fb8a8f109628ac4f78b7702a218743ad8e43075d396600f81511b71395627b8a6e90cb210c432884b151621045478e551caf1edc41e4e559ca20ea417a82ef14ce298c729c3691c953946041805f04de0764727c1d70ff139360fd832e9c97352c6734e4998762072377c6c70dde117a432c05f00ba208c43282ef07d92196411805f00ba0fb4421886514ce208c54783b3151625e61b48d4c90cb208c54783b3109620f43fc879f10862a2c3ec87bd102e271c4e4886510b625e44db8d3f150619ec051809f06b208043718707048607ec53f4e478e72203a71ac0a1013e0dfc2fc8e349c7f32841884e29929a21944e388169c4338fc3394e158ece1b226cac3c1102d351e030805d0c65212e7148a8f1c42385404280811072210c3338a8b0c1e212c5338369100226dc42d89c91a8e31145358e4318c5351e7248a8e909738a4710884315163854425883510723654547836306e220046a38a629b2b2a3c6ca89b710b627247238e4999ce298a723c2ed1c8b039c1958e438766205a6cac0a5014628ac030805f13de390466187ed14c60bb46ca835b0ff207ec07e8b770f39390638287fc9c7f33644b14e3d8f7a1edc5418685150d38a670a884b010a020431086669c43385404280810cd938567148e151c4218dc04280810cd6183c5478e3b94ce))) (q (q (ReplayFast.packedGroup 6 0x269c4c64f479a96364a7a2c04d02511d5e3ab861a91af26ec46b4f438c9a2baa4c4c9cb13113d064dd89b910013cfe24386ce8f0f1e1c3ae853d0d8d392672488009e7b06841d54f3b8b322ba279cc7810f0601ba79bc263075121ee43d807e9e6b0a441374e1f8942387a1e9c3d3102d3cce15982b106813cc62078f2f8c9220ba43bc05b12c221da796c64d1e5716642e74f298fde1aba793cc39129d3c9633e8aec909b21340074f23892e20ac31b85e6997732ec1d4490b9366242a790c2a505460d0278fc2690751242649889c512113c7605e816d01d53c6e0e581fe9e33013408f4f1783a607441d44f1584de0ea2789c4970df13c4602685fb024d3c3e14683a89e1b1e7c41e4f0b8c8638aa784c2050d121b8a783c63d1e0b1e844154f038b0a2d965b2807e9e0318f47154eff84d60ea277ec47d0d8d3bee0ee823a974b0bf45d24ef98c6e177a77bc65910793bd60d486769de7147c22f4ef18b322baa777c4870d8d3bb61d883a902de2dfa653c793194d3bae03f887b118d243e4e1890e9dd3085c1ac4ee785c2101c1c74423843a0d82210c423011a1082772c70b09421ff46f585d49dc727344b38e73102d370634d8dc09dc313142b585770fd93b7e2098bac9dbb0b041374edb973e0c4276cc62b0c5201ba76bc06b00da0f9276ac1a708493b4e38387ff17ee1b92768c3bb159d2eee5dd80350d9534be33e8d2e9d9f0b84766c3f106813b2e16b87f8935726ac3fa4ec983de1b22641c04519053b1e01880350b812e3e2c98b8e9d8b1c9c3674ec3852a0f92760c2db05b22ab275fc5eb0b7d3aee52b80929d6b068c2f34eab803e3a2e0108e8a9c2719f433f8b1c90f7270c43d4dc588aa149a669c6e119a61aba6c6c03102f231da69ac7f51b8a173a4cdc031006a170a4bfc369068525464bf8951152621f454783a71d562a2a4bfca8312a22a4c43e884b0106020438287bd1ada20f434b86fb042e3ad24a8c87d074e251a4a6c9c31335251e413884690fb0e9c5458a7f10ca2014052809f0c4229cc2c8887d129a1c143868a6f1082384c549879f0c8620ac4ed89bb128e254469a85a8929b2194402862114e616441d38a8b0ffa39c44da846108e2275c4a6897f0c8636824bfca6f1506029404f89458b9e125c39284f890fb2194402862114e616441d38a8b14fe289c04a89eb0e0e19f443e8da71ce226dc4de89b508d6272c4d389d7128a25fc4a685ab0dc22f6c37285d30b9e0ac45ce80a90c8a320603f80f51102268444c487d90ca125c4028621074e171c4258a8b10fa17f453f870714e61644052809f1ce211846ac4c0787de20f24eac2db062123762d48c070d6521f653f8a7310fa2a4c33e87070da216442e38a27014a027c04a808100ba28ac4f580851b4e39c44de89b508c211c423589a713ae2724537897f129a13dc5ed86e50ba6133410080ed173a007c22c8a670c3a23740a9897d882a0d8243ec7070b22190c6d38e71136a11844eb89c919010e9e422887d0bf23aec43283a710fa25f43938a830b8e3af453784a1151e029405180a1013e020c04288270c8627543f6879f0faa36b434889db0d8e26ec2dc89510baa03b409049d58ece1df454387a1192a36b24beca8f0b8e29fc6c68a830cfa3af453784a113aa25f43704ebd8e663a324bec97d1376276c6d68ebb90862a4a75bcd6b150d39563b3881293ab171c53f89d51b1b2a0c38287091b1927563cf88431526190c53f8a830cfa171c05280a30e6a3a343f68a6f0ece128440989cd138e26ec4eb895112fa27542ea86e519d2323c076820114ce0fbc1bc835e9c7708043724b4d969a1aba6c6ce8d14dd2726052809f092e128472a497185ea0d821d3c3a7107e27241d388650e362a4c3218970970327bc5158d8c874f1c6c4e48697100a2194425805d13de28ac0308a8f0c6a1fe41d38b8117da3a9475d85f5101e3adc54986431c753aee34b85c7145602142628eb98f6a1be21d3c6970a46187475283a717693ade4e486970ff2212c04180810f8e20f442d834b083d3abe4dd89470b513a9e64e85a89bbb26ec4a349c98e46219402e8061108a2a3c31a8ddd13b2272c4e48ce71c6a298a6eec8431526190c6478ce91bba0fdc533868f1d3b29ac5bbc2f50ff11bce40586f3048125ce4dd897291bb3a745bb8bec90cb2374545884510c936fe75789dc96ef116430e486590ca23745458a7700ba01842f5863490cb36fc5338a8f14ee212c2f080ed1d6e298c5bb886514d60fc46964865900a299c4258a770bc203b42ef89ef14562e0422c861d074621945498e7d87fa34b25bbc80511ba2a2c4258a770bc221f42ef80a50146020c040805f00ba27bc515808500c203fc3fc8ea717562ddc22d8153098e39f43ce885b0faa1ce43f64ea79d4e1fe275bc87d11ba38d45454eb590b6107a759c75b0c3934b616c8ce706ca34b2758c7f30b5536fe53b88dd151601740308dbf0c693a9e5bb845b1b7136fe2f58e22923726ec48d48dd94ee23746df4b578bd22d5a750c08300be27bc5158ea69ce705943394dbf9b7e38e2696c9cd11c20d0a46ec80514ee36fc549884b1d42299c75885e701da34fc73983690da2289c04a808500c220044dc89b51376275c4ed88dd105a0d1c1a1879f056208041708d2d0e0629ac39d8e59175539ce6df8a93100a) (ReplayFast.packedGroup 6 0x22344504fd5880e0d0a7e9c6850f4224b47e8c9d910553f3e2bb84c49f9b1a3c38a86f89f971a3c3634fc98ad6163a7e3c6b1169e1dac4384fc5881610245be4fc38fee0d6a4dcc3f713713f060698fbf90aa223a7dec13516e53eee44688729f73027404c86769f6f2bec31c8b0694f729ec00d8017003225027dac85d0b9e3e9c3384fb388ee003c4864fa7889a15542d585a9019a13442998fa69f630b6c4964faf98921644302855b1f3934a648089871a521d2a7d6c85111413eae0c180b102ba04da7d4c67d0d063e7a7d3c477120e243c5bd868909553e9644b887e9f47293c7d0c92d13b13e7634186810cfa00fc2d48d8108e203347ce4f9f807e156c7cec4ab001e245a7cdc4730b513e6633e892c9f2f18e45634f95953e18e454e4f9395d618e45744c35986a20ba7c8cb4f111603427c7c5990ba13e2e7c58f8d8c7a190c57c4f8b960a18e45884f8985c20d027c3c25d0ec13e162e084530bc53e0e330866300353e062b6857509f93bb61358eec9eff369c57e44ed89da13c43f64f7d9342255c4d4896d16723dee61d8d929ef32aec3b48ab69eef329c037848b0d993dd616082c503b53dce10d87029ee309ac79c875e9edf3ce43ae4f6d812215c47b5c765136209b27b4c0470086178a7b3c5750999368e3428da294b7296c7b2c3f7105d3c6e78d8f6396521da458d4f618342054a78dcb2914a62c6a788c33714fd2fd67098a5f8ed21aba52dcce51559295e4b6895714a719fc3574a4f880e20ba525cacd15720b84203838c948f02343364a43806600c41964a3f8d3e19a617887f88ccb19a404786649477022c043866c946f1f643f0875c94671a743fc44f7890a13da517c1a5021d28ae34c86f894531fe40e78328943f282c31985ba941717040bd85ba938b212c30f89c493df042c1ad49e9993e20524f2c06b02a5275e02380450e05172e2e5834493970de454a49c58c1a188c4d8806e8e431c8440749c38d22120c4ddc52308bd26ce396880e93631d741488764935f1c1c5fa4023940e008a4d5ca03135526a64fb89a8934f287c4d349a1943626824c9ca23132525b650b896c92c327fc4b0495d93e625724acca1312b1255e507895692ab27ec4aa494194162502049c9ef012524fe4f7893e927b27b449e4041805e010201bc9e7006d23de01288f6935b00cc78d4027812e00e4013409393d2024a00dc01b0125006600c8092802f005c04940239486008a4d5ca3f004526a65198022934f296c01149a194ae008a4c9ca5f004525b6529802292c328ec011495d945e008a4acca4f0045255e525802292ab28dc0114941948e008a49fca2b004524f65148022811302240114087810e008a023c047004501160228022808301040114037806e008a47bc9e50045022e04580228087010c011405b91ee016a007c8f7001d23a647b88e8913723dc44d489191ee224203fc96100fd24de4b0893690eb268443a48579342215a42ac9a110a924d64d08934924f2684493491593422452436c9a110d9229e4d988a6910f26cc443485193662142459c9b31165225e4d98896911b26cc446486b936621aa455c9c5115524ee4e289929247271449148bf938a22fa458c9c51161222e4e2888a917b270c45e48b5938622d2449c9c31125233e4dd88ce838f26ec0e3492d939626aa0b4c9cb02d124ae4e5895891db272c47648ad93ae22b2440c9d7110124064eb89569107240444140b9920202e2479c90111e5159e4b68566914b25b4452490592da2572481c96d12a914e64d3853888a3269c22847f593621fd2468c9af0fe9233e4d687f4915b26a43fa45a3927e168a455c93b0b4522a64a085a2914f24f42d14567925a159a29cc92b0a7111464818450914b241422842eb91a20baa443c8cf05d5071e45581c6910722b40e348819152071a0b4c8a502d121e645381688173221c05c407f910601fa43ac88100fd016e43c805a90e721cc02d485790ea016a007c857001d215642a800e90a321440074cd38cfa334a697c7091a5d1bbe34c86ee973b00ec5ce4b53807a2d4a770c0471dc1214e0628852909300ac4244ed38cfa3b4a3c3c6910f0d3af62fa8ebc98eb1a1463a4edf808e3b7a211c2f7084534861c08f1098ab0bbc62a4cc58d3634825dfc36719892ee60238bb881ef00ec07b4bb58d2e2ed2166c09b0599034e01480d281ab00a406a41e78056079a0f4c02b03d103d601d80f481f300ec07c420b807a082a104c03d041112a601f84a8895f00fc25744ad807e12b2255c03f095511de016847688eb00b45df404b805a11d2013c0270095161604e858481a300a40684f1b851a3c6a711c5f31c4532ce0238cb29a3f00d468f4ddf8e46377a68ec0351a39133602384cc898b011c26244c9808e1322265c0470995131e02384c6892300d4248458f814a163a075c03101d52f0613b8bc0975b011c5d6410f8086043a246c035091906c605081b0844301141104493806a124a247c035091d125601a849483ff00cc0ff4f1d80623c726e2c53d1b890fa601a83e89ebf07b40fb826e909319f43438689001e07a442489c3115d3d7617a8ee89eb705f431a8f5980da0fb27abc5210c2926e64dc89bb13b6323a7aac5210ec53d4e26187029ea31c3460b4f4f868237fc4164f4d93b63d2e4dd89b91b4d3d26290857a931b)) (q (ReplayFast.packedGroup 6 0x16a41bc9183141e11c44b08e478bf6391a46dc8db0b51462e067918988e611ac5b95173988a45ca8c0c011002600547d789a7140e27dc8c089c717f633a48c3c8431445460e3fb803500661cbc3655181802a004c0088c4512aa0bbc8bfcce712b945f645689c69f5f45fc41f8a23140e0054009801122fa3ebc4ae517d9336280c3218031005e0bbc1bf917d14b53ebe41f8a23140e266c501917f13ee0b5c0318031005e005400980111f5e25048c09183230b047c4058120a30728bc087819d0c2d46060d8819522de185a7d7c6430b22279c0128ce91f6a276c4ec8ddd19ba233c4958faf0b9d45fe503883f1446190c4cd8a03006200bc17a89fb07ee323c1bb917d93b6277c66e885d203e45ee076811f22f306a433951778ae2186a8bac19f083d45ce4f982ef12a945c608f916f833606c28b6c64314b545ae3ba83cd1039397e0f28e5ea2d303c4428516781ce0caa8b2c06b00d21e728b1c5d31d1f3a3c37251618e6613fa8afc4a5094e2d428aec3e107c601ba8adc1490c35456622984cca2af1664467515587560a3c1d842a9855206f4129515398c60ebc15f8f34a2a307ec364514f8fe20c428a6c4150751452e297804aa2931a0c8a3c2dd119d2dc60f18b709d731a5c75c43d187a21dd440a51458d060b74496514386e60d628a0c03f10e244ea89fc31311b616aa89ec6990d3625b289dc5612273064c5a7513786860abc1a251358b3612642e95133842e0ddc11f4c4b8b7e17040be8c4aa263013427d4f6b8fee3daa897c48521b144b600c801b0085193e3278caea2571ed437d51298b362132893c031006a1712892c5751965448e23085baa243122c4b5511f813a025c26f8a6ca23b193c415511b8b26181a88cc59b1259445e889838ca22b2e7c1895113836e09e412a51118b221744887cdeb100138560ee8e14a21b276c66e901ea21722748475109938e2404302510791e6274a882c1350262034a881cc0b11a144065a7904b115943fe22c856f098943f62508ad698831e6462050fb807e00ec2e950f98d0a24b287bc05b1271418616d83bf20c143d625090f38dc21fbc2e743c5878a205a878c9671dc63fa46a950ef88ca2132876c2e106863e94875c597015234c2874c5f11fe9439e2dd90e588aa438e29e848ea1c3164c2d450df8932433a86ec1ad0ce5436e06485c2a1b317a42dd50d7815203da86ac5ed0b7d434e31085be936717ec4d94c9f993e36526dfc7ab093e36fc65750d189121702867c59b0b9d43366ca8e250ce1432e38a880ea193049409381730361431e2c885ce8e4317ec39050c59202258a861c6370c2d43061d98312a14f429c30a50bf9022211a85ec77d0d8d42ee44680d2a173033c6c050b785f21fe285ac4971c0942ce389868f0f1e1b22858cb250cfe2c5a857c2f7215b1a7c3fc50ab85ee2e8a854c1310c0d341e1008d06a14f068430d50a5843e1c0a676caff19da2bf2630c2db06260e3c1c680cd031a3182851c78510494286122875e87870f0c40a827d0719427e2058409169d42762c0849d09b93f561708fd4a1370e341c882e90271426629d858ea12f298c00b801b0032257284acc391b29424e0bb8128a12318f46ca8c09105d2896287892900b62894007508f831202c409c508d9a963652845c1930c822d3a844c58109ad306660c8312a10f02ac06950858032268283ad0751579420e5df89f4a103200452a507f9f76034a83ec5d50b9e02d407a507b815216742e850798f422c7a83bc5810ced41d631b86431fee2c0282fcab120be2ba2839c4890d9d41c60828124a0df12242dd506d8b3a02c42e8506b890616ea834c8a30271419e0c28672a0cb22746a950638e8e0952830c0cf062d417e2f98ff4a0bb165c06685aa98b7194c62d505b8ac6173a82cc65319be32ba813c647204d415e1748b7aa0ab21ec5a790471a6216a4239846b1aa6414e065884ca0a311c426d4c8b8e3a322a827c471209b411c738504b8d061a0442650498c86407a823c5950b2e2132822c4610d95410e34886c8a08321ec43f885108ce354a81fc1d104d930b646f89d9068620bc0768c2ca07b1644582503b87e22b0281cc139071d40de17b82f9132540d62f884bb0bc540ce10e84c3202540c60958616a05b20044db8c05205940be43d8d5308e616c2816c87b10fe354c23388512057165c0668d3088cf165423385a8a05331c44774fa586863ccc7d280f6a04f221433848c38272230c12a50258cfe2bfa811c5950d16233a810c69f04c21d7a80fc5910ba140761da901b835610da80cc591119d405e16d83bf202b033c18950138036005c02250118e9614c43a7500f917e2d3a805c68f0efa402a3c4c6910f121b32806c68f20171c4c3644fc78cfe1ea47e34c61855a3182804c5711b8934c66988800a00f23cc4f05005862a169e3f785a70d65400e2a9850ea00316542cb8b7a9fff16844284ffd8ef2016c4cc4ffb950229345be4ff989a219c262bcc7918f61acc62b83149fef17b47fac1050bc13fce3458ff18b3e24b27f7c5ed0b753fb63d08feb9c2e1ffa7f4c5830ce13f9e0ee86ce8a8f151c2c74fe5820a0d6a487c90f120d3f8e2d0859f02662d427dac59113b6277c6ee8cdd1f6a233a64ccc9913693f8642e86709fbf2f644154fdd90c627827edc58116f93f6639386c89faf) (q (ReplayFast.packedGroup 6 0x17cc4d08e53122a280c4fb836520560b6440089b718f640544e08863137e21744da8b6b137a343460285f113fe05fc2e38343095e0d02827ce53122a280c91291f90832487451144afa09e0f1c25751f9860227dc033806500c60eac1d983ed23f227dc1b282d9002a004c00892250be6268440089c110c626d45b59203068606a4827522980ce019400983b1244f1edc137520393ee0d9403380150026004421b8d650766480a912ce530206018c0178031024245bc2f052238bda1702729c015002600447298915135548764fb83fd06ca487290cc71f0df5394e4fb8e5314460ff41b2921d0022004c00a89f71ca6288c1fe806303620b641b28031005e486290ec5c705b227b44f38015002600442f989a1100240ac4da8bfb16d63cc44168c651f49468e67389a69ca7394c0088015002627dc16c836500ce1fe433d921d0be617b44d08a031002468c8e4521d80ce1fe401a80310b8248745015221875620fc1f6521d9ca6468c90e521f84d20ec290ec011002a004c4fb82d9240e2734673921b9082269a903c67b119d24562f68ec689b322cc0f444af93da279c01280f7112a2264438886d122a160c7f4846d08ce009c42684d9040a15842574e539082394a8d4c5610dc1465e4fb82d906ca00c40178015002600448cb834301da04842f989a110022704431904ea32f0054009801111ca27048d485f30702465a827c9f706ca10dc0d584350b8e0b644f38031005e00540098025002203b409085f30be217b44d089ff1406200481589b7136a03dc63d8b6b112a0c441a088b104fe06d4906904f03d1394e03181b113ee0c040328015002600444d383ed240e486c2f98e531341486e4fb82d906ca00c401780150026004490cd197024203b41c089a10686485e47289c1167146063e89180a40f27dc0338065002a004c00883ef07e225541d49207107948565f5820aa42709a420b83b0a4230f2c21a520f85b20d941fd80f3068540561e49014a26b279c012833f036a44d2906c2cb040200bc0198705047931ae4008c6b086d482e329849d0b9d48260d481209acb0d941f88d64a40f0b0404987cd04dd48164fb85c705b20d94033801500260044076810f033a0d0c0d183f124070eac4aa4197806200bc00881250252065c08752018cfa256289ad135109947fe2358850a3fb30ec59c51fb982633928fcc3fd23ef210451151f58c8241da8f9c3c7228147c618988d723df273467351eda08e2d3a8f5c7a710f534de1228d36881f103c1a18191105d47a60558136a3cf20048f2cdeb0ba5478e01a80330e561b3a8f0c035006246d28efc63d105e181c1f791dd82560eaa47ac85711e9476e33e8d34a3b31dcc40951d786ce42328eac4430a19474e72183aaa0cf191483351d181e617428e7c5e70bd2131a8e6c65f0c29472e3ff91c9915a26d28d1c015002600442c985912345471e31b883ca03b0fd480e519d81da04148ce4f2f88163cba8e2c43b02ca10d28e1c5331bc547068df843702c636028dfc1671b0146f62f885e0a36f078c82351b18f3e20c28d1c0230cb225028cfc3bb102946063e98092a2e70f0472450eb9b7a2052033c0150026004403389a105ae45cc5119181100226d45b5919f1406468c4fb83fd068646c48de90eb236d46f68b98a230022004c00a91a313ee0ff48c08067134220044da8b6b05ae0d0410087f7005e00cc1028a130e3e08f43ef86faa36346c4507919f14060054009801100ce26848c08801136a0b5c2ca8681115946de8b98a230022004c00a91a313ee0ff403389a1230220044da8b6b17f60b5c4f689e7004a2134798882d18ca3ccc5a751a3a33e280c0088013002a45cc51182ed05ea25744fd83b5234546c60088013002a46dc4d387f7006a00cc8d851a783ca0f1c188519f802a004c0088067134246dc4d39181100226d45fd91731446469c8cf89f305de0bb452d51bb93520fdc17a8954a3030054009801100ce26841b58369230146de408917300ce211a8d5c40d1e6620b28b9d1ab136e30e48b951ab802a004c0088067134246dc4fb8369235546e6134875ea2e7004400980151082269c6739172a36f004400980151082269c03389a105da353c4ae51b58c42170a8d9c3fd068146c63c786cca35f30e43528812a35b1ed464546a5980a24b435285a8a3570054009801100ce46a640089a0a34f0054009801100ce26841b591a7100225544db89b505ea30e45fd89f719ce269c8cf8ce4a34f0054009801100ce26841b583b507ee20044db89b518722fec40b882f233e269a8d2c1a703420eb28d1c3f7002a004c008806713420dac16b89ed13ce009440089b7136a27046028c7b11da2fec43183130622405c1c6838f105a20bc6328435019a06dc13f82ad031a41028d0c1a9023d467e01a8031002a004c00885c30c4218f44a0519da03e281a8cdd001233322bc0f3519780c600c40178129024a040c0d851958d021a0c5bd40678e6a019a838c031005e41c2033c067232717cc8c8c381101d27a64f48312a31f04a40928197036146363bf875ca2671c8c89940678022004c00a8067230721144d3518193520bb44f94faf907e269a4cdc3510e05019e4cd806300ce204431a85f91d8d266e5038015002600444cd8a030b223ebc4d3918105ea27ec0098011002a280c62289cd1bba) (ReplayFast.packedGroup 6 0x164c2d5419793ee065c51183fd067e12bc8bc89e110c62452257c4af140e065c511912713ed0cfe2578a07032e288c32189f707fa0b641b289ed13ce00c401780251dd6394c6618a1b0bf217ec50189ff0b220cfc46f88e311c2301463d890310ba23f44ed91c1203e482c7f48d71106203b40798871023e2d3c0d48cf6867f27dc16c8eeb032e288c19f83fd06ca018c018802f068603b408f81a9036206548bc89e110c6480a8bcc9f7095e281c0cb8ce91445394e4fb8197144612bc7298a06a26b1e7c380512791c23c364ed8ce8867f0cfc0cc802f0062068c08f8eeb895e281c4fb819714460d9400a801300220e044d088011ca726d424ecbfb19d10cfe257819700c600c401780110362043c2138121023e0ae4161849d101627fc4fb819714460ff4257833e893b12bc50381971446190c4fb83fd05b20d9401780150026004401985fb0bee26845018801047a16444da872517f62dac66c895910620d0436f85ce867f12742fe4197895e0c04018802f002a004c008819712aa0cfc7298f0d08323baa786c30100220054009819712aa0cfc7298031005e4614786808d00220054009819712aa12bc517819d245220f2786c30100220054009819712aa0cfc72984af006200bc775c10f2309394e033806500c606c40cc819524410cfe00880150026065c4aa89f7095e281c1b2830100ce01940318031005e268440089b5137e27045b5885d10c63bac48a83ef067e26ac7868121035206c40ca86731ca60eaa786ceeb00220054009833f1356449c4d089f7095e281c1b28801136a2dac180806500c6481441183ec867f004400a8013032e26844fb84af140e0d9440089b516d627044318eeb122a47d466c89b718f6301416c89ed13ce00942c89015067e0d1480f85d3232e422c6c080cd1bc644d423691f306210cfe2578a0700220054009819712aa26844fb8365100226d45b589c110c63bac48a91f5137e2174018802f01da03c419f81211e1a45e248ac9f705b20d940318031005e0d0c0768915024147d64fb82d906ca00c401783f91e4244dc21d80ed24113bae4fb8015002600444d083651002270443189b516d60b6477583f91e42483421a4eeb93ee0d9416c84af140e00540098011134220044db8c7b1dd6280c80a89b516d6483c4e0886323ea0d0c1a080f11ae247e40da8311241b0f2c90d51f98b2220044da8cd913da279c012902d0c82173c8af84a3116e082a6b8c3c71ae20c428fac4af1dd617f426789f706ca0b645038015002600444d08801140616444da8b6b241e26fc42e8cd9032e25544f689e7004a465c078833f1e1a173c24b91f512b2457c00a80130022268440089b70b221a2449651f5806a00bc39284f90afa19c28c0c2150e013c361f78801137a2e6c4db8c0500ce27b44f38065002a004c00886370c72173484589411bc63c34509883d23021f4c3e3814f04de0ec2786c9e7004a3c34344844710993c3678686e8a32f27dc1b282d9095e281c40089b718f640542c889b516d6483c4e08cd9180a27b44f38025068a407c2e986392116190444f887f0276244c05c8de308822d4c25540b9819a02e2775c9f7095e281c00a8013002226841b28801136a2dac9078cd905b227b44f385f713fe12741fc8eeb0012167407883450ba2174c32084a1242a21fa775c8011382218c4df885d136e31ec4f689e71dd63ebe8458b4f0b0219c2775c5a513da279c445919723ea3bac7d75197835a10ac827c0d306253ebe44585a513da0054009802500223ebc069831307960f1c4d3887123c2160c4a086390ced3ebe02a83c91d8f0b3421e4e5387da18e48f08940893b27dc00a8013002226841b2886d093924560d481b103320654901486d879206b4635449d895e281c4fb82d906ca20044da8b6b068603c41a085a5241e26fc42e8cd913da279c00a8013004a004443683cb078e269c8f089410b3218e47f485cf10e221cc24e8499169e080c428486d895e281c4fb82d906ca20044da8b6b068603c41a0920f1382218c4de8d0d136e31ec4f689e7062621b421a419793ee12bc50382d906ca27b44f38015002600441f883b5032e26ac48a85f90bee26844ff880118d626dc4de89b5138206b40d58c7b1a1a2dac43183131f120d0c21a80a910db483479080d31112223c43d886d004e427248ac011002a004c0cb8ec71355065e2578915032e394c1c08a1a9ca70c04032806307060f941da89f707e212bc5038365006200bc4008c6b136a06a45b592050241245600a8013002224546618a1b1f5e237c61c8e529f5f12bc50389151986286c2fd89ff13ee0fc416c8365002a004c0088f89068603c47d78591076a27b44f380251b2a27344e389d31bba235c4678be910c647046f189d503820e34236846304f22dca48ac015002600444db8c39122a394e41f8d95134d24564fb8365076a26dc63d89d5095e281c1f889b516d63e240da8201241e0b6480a89c110c633642c885a513da279c0178015002600940088033134217f421a82cb04fe3c848168641047a173c39284a712b112be4fb8365002a004c00892250be6268440089c110c612bc4fd83f1076a35940d49196895f27dc729808d06020194031904f033e06840ca84af07fa288c41e891510820fb248ac06700ca004c91383a8895f00540098011244a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff44ae8705063a0c6c11f4cb187fa46ea18fc011127e021c02180470112022c01b893d11ee3b643108275128221046588845132619ac4ab89a10c7a179c18f802312ba166466189b7136a26fc4958bfb10ba181c302882f204e19c4339818b0a5a0ffc0ae8b7c99630044658895d0c42250416b87f7010e011402180470116210442289930cd6268431e85e706d6008c4008599136e26d44968bfb0cfa20ac4ac879f0e0532c6310894105de0bb442089a9132618f44228a5b134232b64ed83691e810c7e00882ef0fee1e3c18f8ed90c4218a431583e103fa14945de87e9146e09cc14e431f802220948ae831f0916170a64fc28d04d92dc61b382d91db61ffa2abc5572271290e34b87c70e05288e1be832a9437190c3384a1788e611ac5b846fd8022011402387050e0e256434b87b50df9284e2e985610ba1283e008804500860b5c16c82db135225f44aa4a0783c60b7418a4a03996216b20cbcc9f179500460cb8375002127fe34b87cb237127ee4e68b5893e71ed434b89ed8e3e324a4f3c3c703ca0c62329c4a1064f166431c85ce822b196c2f04093898e179a033c9b517f630ba032c2bd0761018e1fb802e806b04341b040338ca632ba018c59913e500be3d0882c804b15f416587ec802b119434086b2802715f427c40118062004c0088015148625740cb806713fe258401a802506b60d6410989e6804b27ec0098011002a290c4ae83b5004a41c44d08a1b005e00cc1f788011382218c12182cb086900d601280150026004483889a11ca6280c50d8035005e162c27c8497096e12e450389590b2220046f58064806300940338035006200bc00a8013002200cc031832712ba045401189ff12c227b4049858b096e13e24f6c19700ce27b41ad4093832e104c208809293ff009400a8013002241c44d08e531406286c50b8a0f032e00bc019870d08e2201c4db89c118f2218c11f821704862564165867d178e32b418791a1245104560098011002a00cc01290711342394c5018a1b032e00bc2c88801136a336408a89ff047e085c4ac84a100c904567298a03002a004c00890711342286c40089b519b21644012819700ce045424b85d300ca03b4509835b06ba087c25c8413012504565018197006a00c401784f909f6162c08a811f01da04048ce9049012618dc51187c5082220f2032ca1b142e283c0cb80670ba63b4c0768ca280c7019403191f693e719342e840639ca6280c50d80150026004483889a1100226d466c806301da27b49164063832e019c0318031005e0d6c20981b1023d27b6082819680cb019c018803300ca018c19683ec804b019c0188033004a27ca4f3c1010125009650d80150026004483889a10e0a201c4de8d0d136e301463c8a17141e394c50189e7004a1cdc38f89ff12b211c433e86af178e0a1c0f18cad019a033c4f6853508ce137c5bd8867004d27b64f689e7004a21c46a98869230f2dec013849b09b545ee0d48f18a0e3461c0088013002a460c0098011002a290c4ae8e531406339c4e689d119ba21748bd9071004545ee018802f0c8645ec8244e53a43a394a918c40116f948be326882e9ca7005400880131ca62682915c3b323c31f844124e538026004400a8a4312ba286c018802f1ca617b45038cc3136a336408a811f01da48944a091e11c96269a912c5990c72174208ac19700ce018c08a81b103320d6a729c063006200bc8c74a1b802a004c0088363143626ac91289a11486394a913c705189d48961b1921d80c600c401785f9231d286e90e89cd19ba31c49128a1b244e48bc8c35071832e17cc838522786c6065c0318031005e489c915522f86c6065c033835b01da0414916d049140d48ae01780330e6a08fa914ca17141e1c2433e819700ce0d6c1ac80ed020a080450385910942458a913c357023e06640d8521da43a286c1b192269487019c521522780ce005400980111486257442291a2a44b0d8c50b8a0f032e00bc0198da71426085c720823ea343065c018802f07de0d5c8d08438a44316442e9521d86c6019c018803306d627ce19689f2a43718542bc875ca42b1f3432e883ca41b06140c3882ea3c71f6441e4e5386d6257269bcd4b16b1285e01a803323c6286c50b878f1d89285e9068a230022004c00a89a723c6286c729895d00ce0194031803500663b1439383ed0ece1df43658d1916b2285c33d8959139e271c3d0898d17f639943a5882d1a6e2552906d1e31086286a8facc3911f5478e0098011002a47d44ae836b23c547d60cb8067006200cc1b7832ca3c70054008801300ce00c401991f507660cbc4ae83cb134e1e3c8f151f5a3ea1d9c8f15205855e4812904c1bf036a0c42902c2a3086947d600a80130022478c3c78e49134d47ce17285971259449e43888c905993bae0da834093ef19e42ab8584832f005400980111dd626848f989f7224e065c4f98031005e00cc59c89b513822dac43191f5076610d421b82cb03520dec08f823901da08041a35203894216128f9c011002a004c4fb83f112aa065c4f991f31dd626844d38b39136e30e40338031006647e6721832ea3eb065c4f98067006200cc19751f380ce00c4019919787b60cba8bcc46b0b51449e0cb89f300ce0d8c5214eeb832e27cc729c067006200cc1be832c99ef11cc48acfbb01a112be33d87f8867f) (ReplayFast.packedGroup 6 0x88411e527f8f6e2a1a5a6c471169948b622b848ea26b115c914512d8b323e84917512381861fe26eac5c71baa0d8c050809f0106020404285911a62032409080ed021e174491280c10c6e185c53d4f1390822a3a69bc5c7066634dc6eac0a1013e02046a14d378b962a4c0418081010a0d8c1bd9097014a028c3de88410fda2a3c3b38d369afb028c04f821706ea090269fc71717b9172e8918a830e3e172a175c85505d5172e2e580ed1a7e29bc8918a83014a028c0308df1100226dc4da8c7917f635f433d868f0d3229fc4a8848f0c8616ec4158a730f3e44b469e4d7d9a7e29bc8918a830b9603b46f88801136a2fec4db8c050b8e02146be8a7f12a2190c6ea8a7310561e7c37c84c508a616ea6eac0ed0142027c2c884711ba9385e5a783cd10e1379678985ce9afb35f454785cb01da37c440089b517f626dc61c80a50146204c3b386431bca20aa6c8c4610d8d35f63c78d3f22462a0c2e580ed1be220044da8bfb136e31ec60285c70106020404286c70d9211840ee9151212e385c5398483098a35f406485b91b2135f60418081010a434c53d864d1afa20aa70bc0a1013e16446eac5ad019204826a1c129024e02ec0874cf588c233d440945cb9baa448c54185c70c8648b42e885d5092e49fc4da8e1716d61e7c94191350402172c6a1528394564a0a93fd1231506171c05180a1013e020440083632506090400f8217021e049a916cd3f14de448c5418cdd1206276c4df87fd0e1a29fc347882b0f3e324c59c8a669bab448c6ea4d3fa2462a0c392912324fe190c54185c7014a027c03084fd09fe125c2298493250620044da8bfb19b21754076882b105e1e7c050809f0242036c5d5922d1a7d4a0e05180a1013e02041b18127025202ec087893f043a090293fd12315060294050809f0e2e2f7427e84ff14e6125c230859124fe253c4818c05137e16b440080c906c604a293fc5910c86173a891c5c7014a027c93c864324fe26d466c9123250e29bc9418a730b22173c24b872909f94a1e05280a3094243cc3cf87a1150e1df4942c72b0fd9448e53f912310fa00cc54752838da2171c3948e8ca4ff171c3fe92798da2029404f80850e0a1c2c9398a6ea247190c53f8da7136a33644de8b9b136e301463c8707139219f489186b324f219f436885c703c649fc2508a6f25031cdc746527f99b22fec513809513d6173c2ea86e521e616742cd82b10f56323c428927d831e21fa4e4ca730b22173c4e4927b88c216a2019c643144e02544f58da7136e26d44df8c7118722fec42e8ee3102636b40198c8f0eea1dcc3d6906716f949e6531927781ce16fa93ac211047949ce27e915909fd49c623089c8a4df01fc45d8208a4db0f6c17783a88b971fcc2e550e39692438a935c817139a377463888cf0b560c1c400526984d61d8a933c2ef065249961eb83d900dd498e178869524c30cb419486c90d9605e42a5829b00dd497e3828c7ca4bb21644d2525b8c8620ac2e785630955496617d82fd1351495e20b87cf107943ce5e48cd921e51a9e143830d00b6354c49689990d4e06ec3bb868b16f5495688d9253920a277a928c6950d99493e2a6817d00dd3ffe2cf8ffea49b0bbc8b3524b89762f7c6458701145603fc34d8044a49324ac302911b105e157c0c580ab02be0acc43a887f169e228c428904b026e0b9c49652478c7a1ff44db89b5137e3c04738892b17f621742398471223620bc813867103160acc78152458b26472a8a7c97311ae453c35952438e3e490610a86fa9b3f1dcc6cf41659fd219c4339858102ca2df291fca670032005c00d89a8a47b1a4c34a89a8a47719fc3b6824b0e9a0e44479898ea47320b4632920d054e2d3a91bcad31d9a2afa91ac2f30d2e0bc44eb82ef1ed61164919c71f0df11ade016802b0d6d48b637d86f9096a0874023521da3e60b8c428520180b626643bb5177a2ee185a8fbc0cf21ba32dc6c049278a1e249c45151db85b2476a8aec2d906ca0d02406c0a3013e08f44068238a19f1104867512d8ece1fb2008c01122b941c6008912c988300446204c4b8022312a819c0112065404e00890129eef00447bb4f7180223dc2776c0111dd9022600880889477004451d4f6f80223dba4e2c0111389021e008808680870044021408b8022022a022c01100893da60088f68808f004402349d78022275a76cc0111db1329e0088ca69e73004479c4c77802231da5c1c01117052ef60088bbc80df00440374b7f80222dfa5b1c01116c50c7e1e583651c910c7600891f712ae011402387f7243a1bfc4ac831f245a17d44d08707063a1d9c0208da7136e31e4838920109f148b69168845134148b6008831d23ee011402387f7243a1bfc4ac895712c21c243b380411b4e26dc63c8bc503ba1f9411e52298a96123a90ec7e106390c7e008831d063e16ec2a591f7091e11844ab8767008e010490084fd0e0a48745c889bd0ffa1ce44d0521d8e0a1abc33e872512b148063f1831ca3ef1e3c18e51bb8c9a20aa8d0c67f233b47243fe51398e4a1bfa838c0110fee0114023846109e21abc37f92009e8317dc0904edb8a7a1492729c375023d37ae4db8cc2863b00440438043008e022c18f8825108221144d0831d1bd6342c3364deb8c2e2e9c658c16f02a50c7600889931962011402089410c7a20bc4ed8c711986)) (q (ReplayFast.packedGroup 6 0x115c35e8a8b010a1a3c8378a83098e39ec2ef87fd14ee26f45cd8ba4922b0c0c06482390de61af454580830102021403089150d1e1a443498695150624fc29380bb0c2a178453d92791b5e0cfa48ac2390b4a0c0c06486bd1516018453f928b1bda24542d58daf980a34ea48ac6bd15160c0c379823900c216949458a7f1bda305c4e68083010202142c9881314f61da430b8a8723f23c72353c7690d610c0e37980a1047216fc53986bd1516027c094812106c603b41818bab150620044db8c390d4e29dc2ef845b127e1a5434f8eb714fd1a9e35e8a8b100226dc602859123ce49c46f1430384721af454580ff01fa29dc8878dd484731bcc35e8a8b01060204042806104721a4434986950a4e24fc30a8a7b0d4e29dc1818a7301b6170c6b08ba517ee2002181c5990d261a5449f80a70d222a1c35e8a8b0d1e2a0c04a89eb060635844008d31136e301461c90f91bc6205c4098537237e0c2c3b889149aff22340684d618142027c1b1811f01fa35fa181c6bd151619ec0418081010a032406c833f1a62425c4a1926b060622b25d2c6bd15161a3c541867b091229bc38584a10dc21e7c75046a7810a1bcc11c86930d1e1a541e9c6a7127d08e637986bd15162044041808100be021453f8ba51df21a5c34f869d150624fc6d380a7136e30e46d7909703fe358411c8a7323b20f4c53b86a78be203fc04943d38d7a2a2c6d389b7180a36040678591144e02544f583d3142e4a421e9c0cf18f219ec513809513d61abc35386b28473021404180811b5e425c02f8ef90d3e07fc6b086bd151629fc34b8a831b4e26dc61c8811174a08e41b183d1136a33644de8b9b18f61a7449f80a70de619ec2e180c9017a02ec503861714f64a3c53b8599125a0b6c53591d907a54a3e34e8697239d0f4e61c87f70cf6166449682d914ce0f4c37285cf040219341b0841515250f4e513809513d612945bd83d31aa5361e2508d869ac329fc35e8a8b1df21a5c5418da7137a2e6c4db8c7910222e9433d80a50146027c0308461245a1abc27887671ac21fb26d7ca7f0d7a2a2c77c86971506369c4da8bfb136e301463c869d0d3e24fc4088ba50cf602940518061251e47e42e18461245a1abc27885e90ece29dc3f6879f0f6e36ba8fcc69d0d3e24fc53f869715060184539928b0d7a2a2c6d389b7180a4a3c61c87f7252207748fc52918d7a2a2c6d389bd173626dc63c867b014a028c04f8dc7178e1d9c948423994fe1af454586971506369c4de8b9b136e301463c869d0d3e24fc3fb867b014a028c04f8239251e0cb40ee8dc70d661d9c23085c314e62f1c948ca6f0e6e13e46f087eca51f1bcc0418081010a032405e80e10c2e29cc19f8a7a847329fc35e8a8b0d2e2a0c6d389bd17361a7434f86f300be07fc541893f0cf6028c04f8083010a090c11c87370402088453784c70dca128453b90f78216179a77cc811174a29fc35e8a8b0cf62a1c6d487691b8d2e9653f86bd15161c143838a83174a211a379c6bd0de642fa744c68f0d223a22750c0a50146018491686b90d761fb2378c6bd15160294051809f0e0a1c1c3f684fd0de22a0a6f3c6050e7a20aa379c6f310223a445418de714de3a8435e8a8b14fe1c1c3b38e5a9d43029404f86930e521aec27c84ff0bb23d9a748c05f00c21a5c347879c9bcf1bcc3f08ba515061af4545870b0ffa26dc61c8e550de5374e06d85c2974b1a5c3478d6c8de71bcc41c86bd15161c143fe89b71872311453588170fee028404f83b307960eac1d48a631d420dec05e8ba5023d361e39b8a6e9b0743dc2c2480d92621612379c0a5014620d43f646bd8de629fc34786910e4e203435e8ef90146027c6c1480d814a028c04180850fda210c3ea46f3810a020c04086f300c20e9c77c86a3251e3c4434f869d127e038484b8d871019356e66c83268de7361c3518ef9014a027c0308a7325161bcc53785ef0e66356a379d2910de536262c88e928de7361c54186f31df219ec6c48a771bce164425092930f3e1edc6e98e90a527029405187ed0ece34ba6c4c5f31df1361e37986a31df20e9c33d808500c21a5c34c871b150e36a46b68d870a4e3624549879f0d6225bc5fd8d3910551bce77c92930bea29bc38486f315054a4e38286a31df2029404f806125161bcc541870914de17bc6ad46f38e0a1a8c77c80a3013e1a5c3798d87814a028c02f80611b0d356e6ad845b09f14a464048ef8901b1a7c02f83010d4607fc77c8083101a08844048d40a51f17d491685c29df30e9c77c8a730b7602940518083010a210c9478a7f0d1e1a4435c86bb25194a3e1d38ef914e616fc94780db17554a3e03083a71df229cc2dd84570d46123c3998843108a16fc05280a30106017c04280db127e1a7c3ce928d8faa1fb28fad1f5086d3be61d3867b014a027c04280610b4a3be453f928b108a210c8b08a8f152629bc944928d15061c246f98b4d14ee1da4543869f0d3a24fc26380ff0bc54a365478a7f014a028c02f80610d2e1c6c543879d1b121fb4409879f1c5d4a2e22b8492a513020c040808500c218dc3218a770bbe178431e8d3908b629ec29386170d3e030449f4ef98d222a1c3478a830d260294051809f0106021442288430e4e2a3c54987d50fda1e843b386bb22c2204c26389c717f636b44158ef914ed4a1e0a8861aa507) (ReplayFast.packedGroup 6 0x7fc634c5fb18d12d0638286a300be450c5a08a8b06ee350494881fe96831c1401987070e1a2a0c5a08a6ea2871c14051809f22862a2c3838a8306de348a8a1c70506e6203c2f78a6f0e123af66ef8a829c4719f43714337866e27261fb89c914d531b631e882a9393450c0304337866e2a0c6368a8b1c4629dc321883113b6377466e8dfb21ea29bc53b8a8313923af453949c994de190c2d285fb1391388e6368a8b1c4601828a1c03316ed27ee1769142866f01846ef8c6d151508e60198e1080c3299c3518033014a028c04f808300be018411c879f066e2a2c39a87ed108a1d9c3ce8a8f13f6298c1be82412522088491a87f8a503325494649fb87fa4a044fd52918146027c12181c9048133ee1218241039207fa19bca6706d220044da8bfb19d2299c11c879f06d220044da8bfb16d626dc63c87fb104e289c04a89eb10ca0cdc541867d0e0e1eac3d687a1150e300c39b8a6f19f62a3c6cf8f3110f635341e683cf1aa533ee0408083010a299c9468a7b00661dfc3ae875f0a464a3c67d8616a51f020402e928f003a09ac0a9528f8106017c49f815104d94a3631e8ce49c6b11642634c03814a028c3f6877f108d0cde019871f0df6080476591b28473299c19b8a8b06d2304c11c433794ce0ff4416873514ce0ff4051809f0106276c601928114c60df4121824103da08849468a771c6a0cdc5394c038e6a0ff40418081010a18dc31e8a7b18064a0484b4c03874e254219bccdd0e6a028404f85912502173c2e88a63092e03b4601837d1d720cdc08f528d8e6a299c9408a63251317cc601528191c2028c04f915d04020e0412052798bda1782786ccdd1e1949c605f87f8a4d7304c7b251f9982620aa82dc2d9062540d601987f89e2700740a94f11905e3be60c785d09d6f16447384ea5879e205a750c46d0b5139ee1b4834698a310546284e51840245726f8c5010ece1d726f6c0ed188d35665e784269a73159482d4c5b99b22fec62d4bab87fe1eb44164b3f93b627646ee8c3919ea16a24bfcce7193a0cfa4a8c0330c2e1fe41778ea4928b0314752887d85f624fa402c2ef065d1af6291861487a71c6459f423999de299a019c80514e608e453f895114de11c44a286bd15160184945887d1bda0f4c5418697150e00cc547867b144e02544f5897f100e26dc4da89bf18f22fec42e8d8b0d5e1db44208a9321ba20bc4158d5307fe10048f5497f90fa0f4c5418bab0d7a2a2c1b48a6701fa37c24a8c87d1cf52516728887d80c202141e98a830d2e1a642938033151e08e443e89451a7236824a2c23907a62a0c34b8f1112a225fc53f8da9100a29cc35e8a8b0cf620044db8c79128a40d4537870d178d251635e8a8b04720f4c54186971e22254440089b519b20184402928b14e6029404f8a770bfa16444a2497f87a62a0c5d5880514e61af454580ed01fe444453b495187a62a0c5d586bd1ac22a2a1e9c23914fe1af4545870712fe1ff41e989bf10ba356486e89510be229ba4a8c23914fe1af45458707100a29cc4bf87fd137e21744db8c7907a600cc33d809513d62f1c69e8fe91b520a1c4a8497f9ab208e453f86bd15161c1c368880514e600cc547887d0cf6020c04080850ffa26dc4da8c7916d639ec5378e911a7a178c3b380ed104a0414533897f212e0d9c16c834307fa36824bfc033151e1af454583db14d60b841f8897e9cf7201411c80612516029404f873709fd0f4e31b8d59047229fc35e8a8b0e0e1b444028a730cf602143fe89b718f239ec5378bc71d220f4c2ef4e9188b6131a1e9cd590da208e453f80851b521a7c34e83d29ca308e40198a8f10fa394273dce7b1ab13a262f885de9cf700cc547823910fa17c4728d2891b41356611c8a7f0d7a2a2c383880514e629dc3fe89b7180a356453784711bc5356604286d11bd208e440280612516029404f8d589bd3116c266495180b61cec4cc877890970a0c21a4805847200cc547887d1096115c6f485bf12a21a7c4024daf86c208ac1ad4951950e36bc53b8e7b047229fc35e8a8b00c2212c9168de9014a027c27e84bb15061c1c24b8951173626f47284951847229fc35e8a8b0e0e00cc547867b12a139ee11c806110961cdc9164daf8d7a2a2c6f485cb1b5e2a4a6f4c0610472212c2fb922c9bab1ff45d086b29b5f00cc789484b80662a3c11c887d0b8629fc2dd83370d3e1a74402c0db127d0c0e3108804847300cc547868f0d2208e418189db0d7a2a2c3478a830d222a1c0198a8f0cf61c143fe89bd17361ca4537884b10ca12844a8cdb11b41212e03080850d221a4c2938033151e21045498d391d1220aa181c6bd151631c4720868f0d2200cc5478239814a028c041808510821e3c946403384720c0c019806100ba204431a43038da21a3c4a840338472201435e8a8b109602140308a83006629fc34886930d2a24fc72c8a6b060629bc3858ba58ffa24564db86f398723112181c23910ca171c0428a83006629fc34984cd014a027c244872909f100ce35e8a8b047221940198da7152626dc61c83028de305441d74303847220446f4423984721bcc35e8a8b1022018448a8a730b762e9453f922d06061c1c5418e910de10c0e35e8a8b17ae018411c891514e616ec3798ba5245a29fc22b8461060619ec3578769150e1a5c34f893f017617849404ba58b76))) (q (q (ReplayFast.packedGroup 6 0xcde6d08845151621bc6b084cf0066020c04080851d1a1ff44da8bfb066e172c41283db14d63d9473286370c7a1e7c53d86150c2e371422a928f0ebd172e54588650606171c701433780be29fc0418081010a425c395805f14fe21145458e8d0ffa26dc63d886f00661b240ee8d5f14d63a544228a8b06d63a343fe89b519b226dc63d886f1ac2133c2e386430b96437c19b85fd0b6621841884e95806621945bb882514ce0ecc5b84e8d80be29fc4228a8b10de00cc05280a30106020404287050d921fb40ee879f22a2425c1b58801136e26d463d8bfb1abe0d564168a6b07fa0d5271bc2fb0ff1380e2fe85ca9af706ac6bd4c85990a286a6bec63d0ce135a63b78b7c9ac3306c6a8c05f14fe00cc43786c692a3020c04080850c6e18e44a88a7a9a7f0bd420a83589a0b190c2ea8cf797b2323a60dc05f0e5629fa606c2ed020a3032437c05f14fe1d9c3c780bf151d0d565bb8a668223007c0a940bfa06a020c0408085017e2a2c088909706aa29ac17a831f14cd0d560428083010202fc5458111212e45cc042808301020dac84b411180be29fc051809f1026273463888010ffa0d8c382886e817f044405f80c30142027c8c24111822201745a280eb010a020c0408b45212e017c53f872f07962d644e688d707020b5c05180a1013e090c12081dd06220d945338355023d074e02f8a7f0146027c0f781d304792fb66a2894e82230444545805f14fe2e063978bc2968b017c53f872f0146027c6b443a78c8e32ba088c05f14fe04445a281ef127e036c6b083a6968b2d141b183a79a9602140418081074e33da5a2c05f14fe028c04f872b04852a0e073885b86f60cb21d3c2390223017c53f84830222171c4328fee8223017c53f8111074e1cc42fb8e8c874f04445418a6f0e16396a088c05f14fe2044019871902222d141d3801f090639a469f8b810ff235f442d82fe97032a2c04280830102017c53f8e69212e00cc38c86cb03ba170c0648d7d1836299a1d3c111074e017c53f8719006602145c084c50f7a1be25c0cb45127e00cc2e3886517da2e045454beda4e23afa5c0c1111702085c5338e37100226dc61c803316b23a525c0c05f14fe1c640198d04968b017c53f87190146027c0f7927490fb13145a241119526017c53f87190106020404290351702425c43e801f004204446be82fe8223017c53f8a93206a021404180811702425c38c82f514ce2fb44e6894518e204446a88a8a97db0214041808119ed251670189c690fb2fb44a28a67212229ac17e887ca123020c040808524fe101c4e3909117f629ec647882f10ca430a5c0c05f14fe2e042418e689ad307ec6b4527f87822052865c3bb1c91306e1b38c1a9a7f17e402f8a7f0702432a5e1c5f923210e9e02f8a7f0bee34fa088c3a70c6e190c53b8ebf0bd6203c0888bc2a4fb0ff48ae409583a61fe202fc05f1526210c04a4b4d8cfa2d3269dc4591ed523d60769224903b0f6c41243d591ea0f5204ac05f1526210404a8a8b103a34ea741c5f70b7d207661c8c0518f23a0c547881d012a1c7c39b837b150629bc33e8817188a0ecc535924d14e62f1c23881dd0b620324198520381ce170a741ca8f01060204042909715160dac1e58095151635b661e880699ef2d6484b49eb84d61d7a40ec81d00be2a4c05280a30ece1da493f87ec903b2a2c04a87fd136e30e440a8a8b012a1ff44db8c39233e29ac1e58a6305de40d204aca8b00be2a4c3518033012a27ac38287070e1a21045418a6f151e3a0c6be8d6d1d722d0453384bb096a08441b48a770dfa200469b80a7136e17dc6028c3914e620748b58b591b02378c1e78cf6a2c3039c1974e3b980a31e471d5139841e0d626d5c3f11b553ca61bd85f701ce3d1275ec437087a0a941664e3b9e5216a26efc2d90689373e49586049a831a0c0da86b09a071c8c37d48b7916e0822601c4bb22712d063de8d02944f1eb441682af1c450cde3218cd917f6289c04a89eb0fe60b7c16e8c8f1056316c2e88851056649f2030cdfb1c75017e05280a300c2017c3cf8337180629dc5a08ddf150619f44228a8f0e6a1fb46a0876703ba373a601c061066e300c75e4e7f8bf23a126c3c6430b2239fa601c061066e0de432185c7014a027c04286d1150e29cc6f98a6f0bf61ccc8b0915909f92a1e2fc8cd493934a6443d4337939229dc3218a8b066e2a0c38387fd137e2174030833300be1eac3d688270f3e1e845438c03136a33642e592971b0e19dc5fd9203253310046475203944e025443f8859112e24e4901907c9b0f289c04a81ab10fe225c6c3907ca52f1c1c3fe89bf10ba26d466c8a27012a19cc0d5887f112e41f42508a6f0bee29cc2c8929588e639c28a1c85d21b9394e4da8bfb252136a629a86789393018408289c900c20414545833715061c1c2f885ed14de394c53949c98142027c5a34337a28629dc5458da900c2017c3cf83370ffa26d45fd89c9105e18dc7fa4281887610dc14082cca5270dd41ad4e5388e21ff44db8c050b620184050809f0192394a83bc64720ed4a463249235880220ba8a1ca8b0b9636a6030805f0f3e0cdc413871f1516029405187ed18061d9c5438da90cfe371a19bc0330e0a324a02fc061066e1c1402f8a8b0e0e35f4541405f80c2377c03083370e0a1a8c02f8a830e1229bc1bb8d412522) (ReplayFast.packedGroup 6 0x4bd633e87070d5d23ae1ba88eaa5e71dfc3b052f18066188c30f806ea5df05dc2df52ed86e24b7607392dc825b21cc096887e8d4f19fc35352eb86ea3f92974c6930d2a2682973c299065d4216019801b21093aee019865d0cbe3aea971c03325c6198c3308016a5cb1da45a652e38066198c33080191f062682970c54b0a9a170a930c03303f6498296fc7f1068949960199264a5bb459c19692db852e4b660be83eaa5af0a6c14c8330a5ab19c486e8d82a5a700cc5b1875ea5a300cc0378b830a2e1852967c03300221e3c7774d8580660d7437f8d850df54b362b992cb8c3a2fcc30a92c982e238d2963c41707520b0441e4f3d834e3cf2962cc9f10e54b0e41892c19bfa388a95fc61f0c354af61fe8830a5771d8c3ae82c104d94ae60198019002e006c4aa52b18eba4ac43b052b787e24ad61b48e5ca567222c44a52b18d3e4abe15f826ca55b05ec195506f8066122483786c70d96282c2a6829900dd4aae2b784590a494aa6010851f04dd4a9e08583609eeb07bc7ba52a585fa0bec4ae52a38fa620f2923c7070b26491a71ac19d1c694a8633e8d3ca53f069c94b529d8e261bea94dc70d08e2135a94bc19f0c2d4a3e0a483aea5070fbc647527f896e177a93ac7a11549354639b8d5099c316446705271954e0da454a4fbf9f7e0342934c04d09f122d645a88aea487107420d9096a43b08140f3518588c6327a8afc60b0c0a06348f441098212021a8acc1a3018d45363218df30b22276c4ec89df1bba337461c885d1bc636042e78813102e286c2398167094e1dd46c1514b8ad2426289ec0fb010d25164a28812a27702dc09b51359cca30248cf5121842208fa86dcbfb1cc93e7e2388f9ea187087c37d50918f3e38ba81fc92d13b220ca717ce2f1ad5334e25087a119a540d68cf901398123d927fdcbfb120220bc41586050566157c6954fa99eca2a5a52fc67f14bd3e9e2508f9f8e12334a7cec2e11d193dce54b82e115293db629f85269d3b18e43384d9986ca366274ac5911d1b45f44094e5f8346107a71ec61d0c2a05c40a94e3980d218d271ac0c102a538766738aa09c2300cc00b90709c070afc3b24b758b2a078c5ba4dcd87d2187430a81710a9218d26ddc21306b133c60d8817319e123960bc83ec8feb164469a87f5094e12944728e5c9b6300cc00c801b002e269a6d0c4fb09fa150c2494d91857209026c2c1a31759358623084fa9aa3013412042c5858a017e019805e9a6f00cc3318f830032005c91f804500860d8268dc7ef1f4d34462c88f9c969b1c245a64bf58e762fd2650c76d1cbd27be17c89ee8c6300cc0b6806e8c5b18b40358630993f1fc490e4a178056285a641c03f22bd307e3858e92983728447fd4bdd8f2244825a2c4491f3d2a3e2278fa8951715e47b64a7f8d0a36c253bc7c12485155e04e855694e700fc89d4a6f8d363dca533c69f24d124fe221914a8d770bd48a645cb857a40fa19bc56f1c690c0e35d91348473072c64f41d38d2e44f2075c4fb0ad613fa05fc0330032005c00d8958814b344404fc033002e006c00c89d6810b085c58f408381b6031a040c0331905017e00c901280bb2bd45979049160500ce19b8a6f00be29fc39880bf151e36ec04f805d010a020c0408239212e00cc66189b718f6357c74e40a38c8a063c80f409f8066017c53f81dd0b9501760428083010208e484b833714de299c1b28b451516017440089b7180a027c53985f114ee3544050c4611bc5027e0428083010208e484b8a6706ca2d145458801136e31ec16c80bf151e0cdc537805f14fe00cc24483030d96077486d831480bb2d145458a67066e29bc052809f09fa017425d8d3714ed01765a2805f14fe0cdc5378bdd014a027c27f8a67010a020c0408239212e0d945458801136e31ec23e84fd05b2028c050805d22b2074c09080c901d60c5400e81dd2505074e01980ff127e074c3fc4b459b0a02fe0428083010208e484b805f14fe00cc05f83cb0ece1b240ee8b4514ce32841aa4b45810a020c0408239212e2d146a78a8a968b0cdc537805f14fe2a4e1bc89b294d711843674a6398f627524a8c6410b9d08e611c8363066e29bc02f8a7f0146027c0fd8731048521be60f85a88643101c7c4423980be29fc19b8a6f0e620c8453b833714de00cc052809f047213e42598e108643017c53f833714de00cc4378a8f183625445398489206a0c0c36583210b8525464378a8f18362d14545805f14fe0cdc5378033014a027c2c88801136a336411c86c709f2125c2e7881f12a108e602f8a7f066e08e4537486f968a2a2c02f8a7f066e29bc40089b7180a1cc405f8767066e29bc02f8a7f00661b1c437848914e508e623e823890df017c53f8033017e1d9c432cd911bc5172e43786c886ab0d9470e433786aa0cdc4ec43558b962a2c43788431526028c052805f14fe1c9c3f6879f006639941aa43378b962a2c19b8a8f1872339c5a28a628b970cdc3fd88650b96211a432c86f00be29fc05280a3250a29ac53b8d1b0066133c6b087fd136e1fe416b886510de017c53f8083010202143de8e3d0f6e32cc6e2892d0fb220d436485e70c2a07340618a7b127e164c2418a729a370cdc71c4a6b866e1fec42385cb0ffa26f45cd805f14fe028c43780a51b9a4a12430c93b169d172e43780a501461c143858d1b0fd9)) (q (ReplayFast.packedGroup 6 0x1862a08c01d02a6186aa07c41d08360062a01c08f27f30244212517782da054a5d1c08f174602448bb84249b4b2c145918da515cd45de9fc8ba30122023c00e865d0c2a45dc289815302da500ca06c4f10b7d32fe16d8cbea8070084247869528061fe204ac0950e05500e17b841ea7f30084a0193f90a265012501ca030ff9502e34286e2a8132bc43428aeea7f32e8c048808f27f21092a03cac70b222b129fcd4031746023c010801d27f2054c03594058e621232a01cba30122023c010801d09260fa40358153084a4fe632e861897470bec5d1873527f150064ed882ea7f72c5457d8b1315ba128453f53f9a2ee0e6441293f90ae2299c382846127f63c6c31b83ef105e276c4b98c71104a1c142308a670ffa2c9458b8a5f16554fe601093f90c294ffe5928b17163e2cac0178ca517e93c6e5968b2f0ffa2e8478d53f19c264fc49fe8dd520f341e459253fd962a1e8458953fb80422d7c9fcc51327ef1cdc24753f580424fce39b8490a7e320b44ed897318e21acc3fe8b16a7df375458c53ed905e276c4b98c710ffa2c945fa8b1694530df451453eb86fa0ca29f4cb2f0c862c0a9f3c64315f54f963218afca7c71ce42484e139c262c543428b12a7c32c146f18af6a7bf190c58053dd989e20ba9edc69b0ff14f661bd8328a7af19fc6ea53d587be01ba9e9c54309194f4648a8800a79f2d4c1a053cd8a9a1d729e5c06f0a363dba9e4c2ef0ebe1e0479c928fa4ca4a3a9e3c1a3033a0ec29e2c19d0182043a202c7071c462fdc3ff4403880610145a753c38d1e178c2f093c18aea3a429dfc7a50dc54d8600c9360a77b11c463c8c051b164eee5e38b75a0ba16c45ba85a8a32f0bbc8cb53b9a2ee371430d5333a6660cba60cc5c3019230629dbc7b90f7638429dacde30b52164c57c512183da44829d9c72b24c14ec617488aca75f1f1c41e53ad8fee0cb29d5c68f0e321be29d4c1ef17754e9e2f69276a74b17b49ce80e70b7e152476c801103ee0cc29d1c5df0bc2130c0818e10a74318149cfc90113694e760739222a73703fc2f3529d8d1e4a727dec1311f79055e0b78156a6e3198c9b8524b8e3a492a9ccc69b0d3226a29b8c66100bd4dbe2388ea69a6f0be417b831c906b068417a83b11e7a0a3c137421d843a198c3308839106a1bdc69b87f7013d1bde33186610dee087c9b787f705ee4dcc381536f843e0d849b785dd14dd1bde17c8017043e4a9a10ec21d003a43dc37b841b083a3d4a37bd0f705f220f437b92a6843b087441e937108464dcc2f3421d8836107441b821d1ea64e64045869926f60d5c3815399a0e21baa9cbd107071d4e5617b8086a727053c05f53919aa64e3e44e8136a71b0ec415e8360a4ff17a493f538b84260d829c4c41b083a006a9c3c21306bd4e162e181130b754e0e39284b516b94e061ba9378a6ff1c9497c537d85ee083c01a537b803612f499f52f98fa24be29bcc41d26ef04041af52198f7a48629bac5230eb94dce2608046a6e304349a1536f806a0d849539343268e4da40214035883a00d29b6c3cb086d4d8e2618edf0822104c375535fa6be4d8a9b5c2c50dfd0f4e34783d2a6d31304381536797be042c9a353658a0218129b1c1a70af20b1c9b0c0170036264a9afc579034e0b1c00c40d596f6118c06a535d8f961f24708535b8f7e1f047085359916621ca9abc52325754d56176836f1dd13d4e26084c3002e011a10ec21d0d3600643e88f52a6a7006c00b801900451bae97b809f0dd6179a9a8c21f2066179a9a7c84116414d3661b88faa6971f3441e534985da0dbc6dd53478d361a640215345843e106c1ac53438fa21f4c7085341852e0faa99fcf830bcd4cf608f816b03614cee20a883ca6731eec99bc2d30fd94cd66438674a6670bcc1788992a6631c1c1b38802a65f1d843ae81d904d947ae3d491ea983f1e843428c1ea3cb16448f287fc9ba30f6c40e832b01c631da214c643265e205c2148801136a26fc5fd885d1b2e323a214c643085210c46e88c8ea65f190c4e689c713a231c45fd885d1002323c2168672a65b1fa43f0829ca657164c69848b58c2e18540a4851b00dd082e1e59205062235c410588b503d14ca61fe86db265131fe21a8c7f06213cde1ee8f36a65320b4993cd4513b138363d08e0d1b453f3e37d8fcf0dfd436e86d89c684cf099c00c5325835210da991c6fb0e4a1312990c9b718f6357a98fc7030df61c5c262531d904a4c6e1ef931987ba01ba98bc50516f94c5610e8426a627210458145c588c21712988c3751a7d34ae4168c651a55212e144884aa61f2764986c8ed1dcd4c2e0aa806f033e0f7412f83a8a6130e9495753078f721eec00b524f81b63a0a019c033249d499e0199266a4c700cc931401180660042838c03320e131060198c40989700cc6255033806640ca7bbc0331eed3dc60198f709ddb00cc7764f6f80663dba00cc0330031005e0198016803700cc00d4f8380663e0a76cc0331db1329e0198ca69dbf00cc76f4f3980663ce26c6c0331b1931de0198c76970700cc5c14bb980662ee25dec03317792eb60198bac80df00cc0374b7f80662dfa5b1c03316c54c162c89303a3922002980c5950b2e2d4a97fc311062a1acc0b3853710e54bf638381e5178a0a2418852fb8e3a1efc97cc4b90e014bde019805f002e006c00c80470e01) (q (ReplayFast.packedGroup 6 0x51943fc49e58af2006a210c421063e51ac306942d13c93d5613080190d3e3d52883c3c11b2a441c1c6546b863e1cdc27244f3988a2b2a272c549092a439424786230c3a007c27244218e6a13cc18f842128d3188442344f3907213caa2dcdb11d762f5e00d8019002e25b44ab876917ae294a279c31f09e64a2e00f8455282513ce210945f063e16cc2dc86230a92123c279928b28b5519e4298152a8cb0bdc17c808aa8b7516c20f5463a8be371400b9412a8bf023c0cf8dc50c39516e20e81b128894a2e18f84210c4602440468dc50c3a054c5d1c71d10a5108618f854907d22e8c68e928b092a007c278872d084218729fcd3f90cd9108641c81a7084a069c048866d08421fe41a985e292ef25dc5c88c0b137a1ff45798de31601504e396861ca6bf0b849824a5795ea2c0c75b8b2a8e5b05c4272c19f02a50c7e1f78705063e295c272935f0d7250643968483253e516ca0994570116517aa2dd41310761d7ca2cc3a10ff1504e30b83a319911cb652b935f0d725064272831f07de1c14a2d9413034e515ca31872d08fa5162a31d413034e139452b935f0d725064a2d831f07de1c14a2794610af2006ca2fc72728bd516e9af86b909ca295ca09883b0ebe0e846645413a6be1854398944ea81b4994197535fa8ca504c94f84e528c6516ca2b8a57063e0fbc382935f08f61ccc4c9808b0c6e50329afd29f28ae18dc1f790e528c2186c3cf857926be0e9400d876312c2517c33d8697017e20cc4ed8dfb199a17ac9a954659072518aa2dc4e514ae0b1ca2d9460a8c71854a2dc73721c950ce1b487fea827139452b831f07de0fa4a0992870c2a50cca30883b0af2006c31b870509221ccca2d54618ec20e9430d5433858e2d2404444e589ca4a7c52b86b9283250cc212545f802e5162a19d29f14ae139435c831f1072506430b8f5702a601a4957875f106e10924f2c1a713c93d5e7ab801693cb20e421244e589ca4a7c4f28424a81b4f7484249e5863e295c4f2929f1072438e30a861721ca45dca0644e5863e295c4f2929f01220b1ca168b4921c6022427884e50b7e45dc05d861717a220e433649e587d2504ca1689e50c2a2a2c2bc928b00da4ac24f2c3e913ca186aa16c2c71f0e4ac252bca5728661ae4a1693b8a8b3264c31b9458a8bb37f4017545b93424f744c95459905e313c4d05457802e15c49435453972650fc30a4e1985e63862a27c53d08aa1232a19d44f14ae1ae4a198421084a02446e29453104a186c0b790b702a551565688aa705b60e3aa29ca570e4e50cc4235451965a2c945718b01163e00bc2508dfd14fd50ce41c9432a89f023c6e294129bef0b6c6fb544d95e62b445928b01163e2a9c16d85910d0a3e84017544b95ee2b545948b0516462aac59682db06d651263429304a88b04841a68128a8872f8c4fc54418122107aa19ca570d720c7c3fc86170c2a0314a1f4ebf8c6e510252bca571d7e0c7c9dc8151287e18541cc882507464a7c230870528865114a198426a88f1e8441954458c2a1c1420b8b5f003636c44b689570cfe1da43578b91137a1fe435087fd0e463aeaa21c41528861fe422b8a3b0bd717ac7b454438c6e0fbca20c461285550fe6e2845501153afe52b929f1d7e20949dc917702de434c0a98e3509e2007c872848f0c2a3b5c41c842508420b0c607543985da0cb2a08d4110c3149d693a8aa299a72c0458f876919a550468bb85be9d7f295c94f9411084a50e4048866d108e3afc8bb93b8a87302446e294390c3150f622984c4a873295c04691770b7e5044a1c543b964e1e8459054399012211aa08c839282150561bd832aa823295c9dc819f22ee185429e8455281a123a52bd41107d2505452b54359ed228ea52bc31f282250d452b83e90e66124422b861b285b0e8c3fc4a5794ae0fbc2308705285a0fa430a543797422fd252bc3e9282611843828b5f0036005c6d8849112da255c3b48a57172226f43fe8739210950d6a0883e9063e186c0a883a3286750bc044543186d60d9455e542f88ae1fe2a0bc369156150461f49413282210941f4941316be505c4f2c01b002e2794249542d8c6e50ae78d882f13b627646388c390ffa2c5c5928d6b165550a66588824a82302341f4861b2852185441c941109e202445d1866d0bc638d40b78824a8530fa430d94290c2945de05e9176a8530234a088733284f20e4423541d96362bdc5738b2f16463d8c5a654118922125400f89e4a80b01ac03683ea974713942298490863f2e8c94f801928225074a02831ea83b1a54361941c863f1cd418f5425902a4ffe1e58aa0a7eb07c414e431fa8224fd49dc8399104a2e8c6e28615253e0064208841707de509418f93ed86f6493218fc70508c24ffc31b831f165e2afc41783691ced0c7e23093ff0c6e4fb45558ac11ec60c7aa12d41128470bec9ed541197464a7c00c872b2821507e2ec84c4a82350149fa808d282213c400e941ea843273c8cf541f8b7e45dc9dc5411811a008400e848f00d6054c9dc54058d3e50629facba3004250449fa86950d86507400c814f034e18646e2851b2809507617d82c303b709940ed541b882e106400c5415904a0e6430d5411a82a1cc4a085419858e0afc3af54118042124c1f4941300d650429ffd3ff1659505e41c8618a82b0084246806b0a7a5044a09c1a7033e) (ReplayFast.packedGroup 6 0x4394247928700da51f45c49523008602244d3826f293a0ea41d98f7ca8fb0bbc38295291c26216c0ee81ed28f954a61778a671342255c4ac867d1baa077442d55278d865496245940caa470bbc9ed5521a4ee4fca0edc21103b553ee5958b2f16422c0c5938ae50ffa1a14a7d551d97ea2d2c6c953f3aa3a4fca4bbd47b12ee1acaa8fc3fd1579076e0ed8018aa3b124c17786b8aa372af41fe9450aa331edc9e55517a0922bf2523c091148d5456a5285beaa27087c1ac551193b6296a9f1d4a527723714404c08f22ed1ae635c87f88927124c9f195112a2643942478549294a20242df55138e72124a9f1c49327c654463978492aa1f2b8c5968b0129ce323ca86cbd91a65404e8098c44aa1726dca84cc392a05541e8338164aa0b2b4486dd0db1889540e40b83bb19ce2a5aa80c3bb07962a5aa7fc1011c2153f657b8eb7160934de69b87f8a9d32d6ca74882aa9f71e845fb8ccca9f30fdc56154f795fe378c57854f3905e53cca4754f580be38441af54f38f425252a78c5e129df15d426354ed8182010a81dd03b15a953ae56883f728a153a63218ab2a9cf4f7c596503da07a2bda41dce651075486e290921aa9cb190c56354e386d62aaaa70d2b91eca4d82a6fc2ed28ed53760b78ea2a9b7185c30d865d1b8953661c9838d031604e2155c393071e0aac12a54d7802e051ca6ad4bd00dd2f865f089f0a9a72abc6998ab889271cac24954d195de2ba46998ad6a99f01a40a3808904d94d669ac81e6a99b0fc455854cb85c22af2a64c2e1125929be04f8a6f13ad445688a87fea98f1fe46d7869f017702ec02154c58eba0b043b154c395962d6c55b54c18f9e3e1aa5fc1b11e8152f63e7825d0ebd52ee0a68086a72b0be49ca5071a0e2084c1ba8358a97320f4a458614a96f07dc19454b5865608cc197548b8ae6371248dc28f065d124e249891b291621049fb873700d601b429e84912926186ca5290a71ec2434c983932f012217b433654b387ee3d948038390a9630ff455654afa00e0e32a56c3c10725099e34f82670ebd42260a1814d211201ba48dc91b108d52ae2f187f902161a7c02154a58c2a528430d546b8f6a2e3248dc91b239b15249fb5089a042021a5d1d177065d246e39b831f09262e8c3db84610e0a439424794930eba1d8430d91cd00d601b431b86590cf61fdc12285cb02563d8471a9177014e0d84a0294151d8251ac50c8a5515122b445718abd163e2c0455384a107e250c4a528d3511de166c470891b21123972a35c7fd136e26f44da8c7118f231ec4768d0d19b2447ca3554a99a662b32a53cb03164234cc572546b9d825294556836928d552961c983950776528e1f88abea8d73b044fc8a3515962b0c5638ad3155a2a5c566946b25fa437ca4fc2051ee72dec8784ec19d823dca5d1c71d0d2e439451b46ed95fe523c64744938dda522c871949f09e2528c24983e90c3601ac5d18f60a9474ee486994a1834245daa4fc6ed2916438c872848f0c3601ac7b0871f10a552761b7946d044e0d7a652cad1162e2c945958abd0ed2293c6528a52a0e3005c838805f06c1526e1b494311529297e52f8ad3080e2afa52fd499080e297c5655499a9322ada52fca5f159d526655d8f7914a5438e30a90e307d1525e1fb8acaa92b0fdc5665493a1ca123c2a48614a9230fdc569548f87ee2b3a376c6ed108d522e3108d1c8ddb1cdc376545b8cba197ca2d5487802e054a871c61521c6023c6e2547b962e2bb475b8afaa8cf2e444de94210ffa2b42376c31f0dda4394247849100d6152495f91cd28cd51ae5688acb15862b1c56684a11da51bb638e87bd21ca123c248883d00d601b495f87e90cbe19740a98ea3003a005c13882c90dda1fe24f2c4f3102e35ac768431f8e6a0c7a1a5d48f28d50c7ea3d834b13ca517ca4386c3063e522c5c183dd2922115c4208b77084d524615f82b90539279622b84550ec650645a483a50c3a069c4f2548f882e197400d548d956e0d9c5505487863e521c310948b869651ec22a8453108e1f9ca41548984c61d8aa43c31f290b152424ac7370929520e20b8419003619743e1857aa7ef1cac9fb54818c862bfaa2fc1a728bd3da63fc82fd05f63da2812d02515f551fe01793e4a8fb255c6ea89a0a76f38449db85210ec151ee395831f0a924fda7a4c65d0f9a3d22a38c7b70ebd51be32c85dea81b0bbca06528b83463842210ceb713550d2e18f84210d724a2ca0c834b151700849fc8a8b034e006a1a5c34b28e120ee6d68ac686974a2c21086b9063e0d2c306883b0eb93d565688d95154d0d2e18f928b27f2108435c941928de188c2dc85b325e20d2c7aa5479987a1ff27aac41f1cbe0664090823702450d2ea0c841d03623d543fc82f90696010409454138ff228fc1798086a7f3007c2919412a517108439794792516069c9fc842128f64a2c0d3831f0d86195c00d82bf057251f45c18823053951f6a3c8846a8f710843979479063e51a4a37547990724a2aa31caf50b222c0a945c31f2516518aa3acaf128ea2bdaa3bc371065151d60178aeea8e705ec0be832ea8c7518ca38c31f28de10843939468a8c70c7c21086b928de518c36192f10c42188ca2f841f01220afc15c8dc5053a18741f38e6b02a5518e20d9462a8df108418f87311a3d51b61b89438a8d720dc2bd5463a8c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c20880189fdb25b47f6895898b32fec62c93e5005e5202aadc2fb07620b240a780188de30bf43785559903a07f45c1555798e23902aaad2f10b85528e177815129462e4aaa9c4b308bd55460fc92f0aa9f185c30a81490a2e01baaa6c151172645541d5861d25e205f4aa5c53f0c6955262c888171e4e34ca842c017210938c62c88e30a4b30bd492c51b98f7646e2aa3d4191e3d55167ad83acaa870cdc2f340938036384404955418a421ee43ae553f85de00740a88b9301c2528c30f81fd281953ce87b94f2aa7b4554978553b8a3a022aa99c51d003538e60368e38a9e7519c2f354a38c3a14fc932948598c60ebc15f826ea8df21444605469852e0fb2a33c6930d2a010aa2dcbfd005d51466738aaaa86f2c7c53f8b24a853006c0a7861ca7df3c6c5934271a7ce54b2115c22b0e565214138531987962a9a8e6c64315d142960b8861ca0e30fdc81d4f61959e2b545668d7315591086842801908424d4a78dcce7154908ae39a822a94bf5034177828d2a65125633e8ccc863f528c569431b8f6e2d22115c31f239a08ac8f142ff808e010c2f2422d996e378a115c73504e21524115872b092908ae11582710c4216cc7b0848320e2114c116946f0c6e11843828b4314be3c6a116d07104e218841158f6109064bc42dc86230b6611ec22b8453087e008400f863708c21c14116945b0f8a45bc3fc82ff05da28bc652831b024532960fb837b06610bfe16b829f05fe42946528aa716562b441e09536994b384c3fe89b7137a26fc61c892d1a1a2e6c42e9503223e287452c8b2716062c645728aa916424fbc33986710b3a078c70f8ee5030615645a8422d89061c14652422b863e09c497886211ec2120c2dc86230b6641c42308705239a516c3e282d104b645bc164822b045a04a28e6d46904e141c67b0845704e2183451b4f61a39a09c275fc2fb04be0ec2658c2f520e109c639a8270892719fc593427189261154138861497470dbc19542cf99622e8a138c49308aa007c16782710c36429ca144ca588c23c6c75f94972922523c33f876928ce1aba52fcca50ffa26dc4da8c7917f6297c4174271908e19742498455214e006c32c802108ae383c167801f0c363d84034827102d6529418f87c505a60b24115822d04264f1408f521b989e1b0ea79882a859f0b3c249845708aa186c361882492ef209423f93188d73514457042cf8926115430d814908ae383c4238659214e197400d831f0e3e1ae431b845708c21c1470982cf12ee077490d8479286e2cac5818af50ffa16444da8cd9294d50dea3d9437164a2c7c57192e515e550de3fe943729b5486e037825b05a21b0c14e42cf8f8a115c23f806f059e486c361c39d0ff11ae6240806f04b61b0c16886b9053954ce93283a88d730e7435c552d99ca2adaa95c213059138ae9fe8e2aa9b72b845b4945195e22c7457f93f78b2234ca90dc25b2a420a72754cce51575383e853921b298a006a6d2c1d90ff1334e3d28b7c89e33364a9944938e6a124c66984f127ee14f430d839f0fb21d82309c7f70c263aa2278c72b1b4a18dc669871f092613c418f84610e0a3bfc9fb873700d601b429e9287214e26844ae8045008623dc49e808912b225844ab808b2a561ffc4de89b51a1a2fec66c8e0f0fee0d844d48ce5132619649a984a11dca437c76984d70b022e72707d5192796383c9b04eff85f63bfa787c2fb1e1d49be32f82fd02a2484ca2b4da58c2a14f49fb4cd38e3e536ca9681b30e56384c24984f1063e1184382953b0c6e402430d90a719a6204439b93f70a5620941d9839f0fb21fa4a1580190aa2195c6d2953d14aa2a245928b1f28a20ffc20083fd24de3832a9ece130ffa26dc4de89b5138231e46868b9b17f63164431911f27f6375435782871056218693a82b32a0e1e84528877908022182a83ca4d06d6100443d8c1b118e53ee0d68ebc9b4b2cb4a718da4a85708341644da58ffe270443189b519b226f45cd8ae7164629745108a910c6e19b45828da50aa23b9486f8d33173a481405a88b699a7124ca9d9009214e18dc38f94db2a5a0bec0d9872b063e118438287372a7e0ea413280190cae3c6ca1594fb19a61ff4a83953c99a72c945718cd3162d541e70987fd136e26f44da89bf18f234345cd8bfb10ba447c9fd882b0d5e37545fa82b30eea00ac5288aff2a0e2b82a9fd3f700da13c4249953b201254d430d553d936e26f44da8c71187234345cd8cd9102a447c9fd87690eea294458e8a1515fe2b8477290df1a6643c405a8b7aaa77536c249952d05f60c7ca98825f07520f7442355398b223f4aa6dc4932a5a1cac278831f0e0a54e442094db02920bec230945b0f8a09941d483ed05a20b240ea87f8aa730c7ca5c5537964a2caca8e8b16aa5b1c7c24984f1063e1c14a29863720124a1c4d0895d12b225b4a95952d09261caca299009250e022423087051082516aa9ac14907d954ce69987ef0dc954c630a86170a7a0524037552f87fa2aeaa96cfed132554ae021804506c60d9c1af89a8aa53053c1d8552787ba2092a91c2fd0ff144a65a7859d2251076e17d869b03b5548611382c8a93b0ff455c547d95be35cc55753f3a9a62aca787c26b076113c6249831f05de4fcc27885490b724bc49328f0f281913c639a8493103a4fcc177831f08c2548427885b72a4e) (ReplayFast.packedGroup 6 0x29f400881f705e6537c1948ab706c643b22d1c6370b4641363bf822b0c42185c30a88250d7a170c28d87d90c6242241ee91768b471c1439b877f045641349f287050e6e168c82a5603958e0b6c54e53938c862b6282ac7fd0cfa26d45fd89bd1736343431b877f0e76204430a960720aa146c41686e11c46025c24a95ad2b4e0abc54e897514e607948f6c88b1276580a2d1c77f04561cdc38286430b45413682686211fdd41368f68adf15de11c482687ef1ce14136324864708e218dc9c98acd1422293454087fd136a2fec4db88ed180a1dfc4ba9609105a51dc84f8aa303c64132b04ca4d150218dc39d879f105234ac14f82ad2c121af430b86150a36148484480beac1307745c18e710b6240843f980c9072a0e3409583b3061e310c30e8aa3017e148c04382f3065d47b631b867d0ffa26f45cd9597136e31e45f789b517f634342e390550b4647b4b03c6370c2a146c3bf95ad0ffa415433e95cb137a2e6cacb89b718f23434476873b102220a42b287ad0c92581c23889751a7a447c143887510b22d3c44789992c05581e30b812b158a37dc54d45a38ffa415431b867d2b9626f45cd9597136e31e45f789b517f634343138de10b4647b641686e11c46064c15785612b4e11c44ba911f1ce206d48f645a397061ff44df885d0efe1cec3cf85650f5a408432485a32c0b027404c86788b472e0c13a867d0ffa26f45cd9597136e31e468689b5102217fc43a8859169e223c4cc9603158a26ac053960515360b6c45685a308ca126c35784d70b061de2b02cb830c4a00440fb82f327b1580e33e87fd137a2e6cacb89b718f22fbc602847112ea34f473885b12be31de42cb904700ae078c06850558c6e19f4ae589bd1736565c4db88ed136a1dfc39d8a6d15ae2b0c323864920aa185428d95ad15320b6c45695e7105210243708859122e1722af3c6172ba704ac6fb5055958626d45fd862517064154a7c882ca0ab09d4324864714da19f44de8b9b2b2e26dc63c8bef136a20443d68859169e245c4cc905515320b6c45685c9208e325c0da8d410d6614dc3bc50558f5a20a413a8a6d060200440fb94df155e0da482a55cb8efe575cac983dd05aa098caf395d30de226aa89cc2f72271456e77695cb13421e0c79c852325e2456a26ec51b2be1025e04e809714ea128426e560186d62a62affcf6515a157f618685acabf71ff44da8bfb292a20baafccc4f159557de7b28ac4989f313c7b255f599422d2c1e855439c6a550a692c79f1a494eee2388c79180a4eea6c7c5b10b52033c6c755d18f065742af9c2630de2579c4d055bfab7e187213cc9b7137a26d463c898917362fec6d18a7f005e0abc2b08a730936064c43f88bf12462fac6bc81bd0412101c154876d04f21ac2af8c7e70a9d57be17783d72bdb07dc9ec55eb8116149a834c7f30b2e466c0da81b71c4620a43d68395071a21d40b09068abd31a7caa095e9003108ce0bd947304660caa9abc0210d3a4d5aaf4c7bb04cd378634e852308be37847b755e783d6098414e55e59b7a540a26fc02709bd578e34e8523136157866228accabbf311456155dd85e602f419755db988a2552950cb1916422b949508af4abb3146c53351a3a34625728acc2fd2a9a456400b55d78d3a148caa091b9285157560a4861ca51f0bbc947806eaba70a7437881dd03d625d44b055d187ae0b5413181f70539573e86e95cd8ce221c42aa95c192625702ae5ceed13421a749ba4eed8d3e0bec77655c985fa5532ac7c3ff2b1d571e3d584a70dc157162c28670ab87104c2089084ab832d3c2c28675835619d2adfca6702a2268245ad2f111694fd613093f4aaa71a742919552ab7b0bbc9329546ab771e0428d858d090a187c2a755b984ea01baadbc099013610eaadad31b2b671dfc41255b18aaa19c2ad7c58d0a9d4f56aa38f3727a956b60088824ab5724bc2c2554787560ea40a4959ea7271dfcac9826307ba2de437889590d3e0becaa0954727260ebaad2c3ef292a5694a4e55a990961ac282ac6490c8e2d3c44589c110c626d45fd89b7180a56a482a80570012034481755a9905a1eb45a7887b10e2231c16691c4ab4f0fbc1fb83fd158a2ac4ad2c2f51e6e564aad1c5850cf126ee34e89baab43191c3248b4f1d4a21c2acfc26300dd56763b386b0ab3726dc61c8ea4ab3330e48ec5597807e00f437255958efe564c13183dd16f21bc44ab869f05f63bfcaa091b9075e067c00c5593970622d2ac8c51b0a9d381e38284611c0e08aa80dc87107aa406c5a7558f9d4a48c2ac6c4730ee61aba82ac64920a951de1f7949d292a0bb41ed926d18aa052463b881d17060a34a3b558b8aba47522e4c5610b92112c2545589879210daac3c2a90e9d561661c8d6a9aeb2a8c6ba8b12ab07205c6b593feab032b343d08aceaaff03842e1557daafa07f45c190a2aafb0a5c3c2869103ea004428d92baaaf707f45c18824aaf33994562557785c237dc6cc818901622d4a7b0ce651ec155d64c689dcaae717dc59d557181fa010aab7c0e3066155b634386e09153003c454556b95320d9c55755699cd626a2aaac0e92aa93a5e47789db071a20b41228e96aacf0f0416d838caacb0f2c88a46c18d8208aaab1c12b28a9547ea8f8b2caac34bc430b555f8a4e4a1aa2bd457172554eea9d8b5eaabb2b942508b02a903)) (q (ReplayFast.packedGroup 6 0x5b48bb89b51c6a2fec61586ec8b93384c57889750ffa26dc4da8c7917f634f414386c30bfe17227f6c737061e2b841cd94f928b639021cdc7050e561cdc423830f0fb6384c5c9839b163a414c30b8615029e1f843ec87e9103a209455183dd26360e7c1cc836b2a9e144c7f6942b017d41366c58d3d105e1db4a3b904ca0a72b7c38290530c2a43947f793e4a0a728445268a8115de1ff44db8c791b1634f43b3876d103a41369dd8aa28737211c382872b0e6e0c3c3ed8b930736185c30a814f0fc21f643f4882507ba4c6c1cf83990ffa553c28989b517f63c144b6942b003121a669e8767050e20745528fe927750e6e42387050e561cdc18787db1c2617fc1cd861521ca16ec3fe85ed137a26d49c98c591a1a2e6c41480972b2e125413c8afe87371cdc38285ff07361ff44de8d0d1736565c43487a114cf09e45388471223d21a64db8c7915e225d469e828710d10e6e51c87fd137a26d45cd8bfb07351f6e70985ff0c4a2e0c31082750ffa26d45fd8e3b0fb64ff4b0347db937e21744da8b6b17f626f45cd89b7102217fc3ed95970b923ee4782882f195e2b845788acf23da427a3edcc0518f22a045268a1115be2c745778d8b08e225d49dd85b11ce20774551919b01921fcc008833128da06d41b191b3157117264da8bfb137a2e6cacb839b14ce26f45cd95971a1a26dc2388975223e39c43ed87f32b2e31e45f788ed159e17243238649060241a271dc7fd136a2fec4de8b9b136e262470983831c7629f458993fd15ba2c54416940b0dc23c1432382af093629cc45f892320730aa46bc4e3b937e21744da8bfb137a2e6c4db8c0518f240e45f7959710d23ee47828ae115e23fa42388975277616c40ee8e3b154940e66028c79150229345088adf163a2bbc6c5847112ea4eec2d881dd154638ee064940c90d326f45cd89b517f6565c1cd886914cf2bc453887da90d326f45cd9597136e31e45f78d0d180a11c44ba911f0b6239c40ee80c90fe6465c2e487db8f4209e22e4c471154a4eec8db85a38b0621a426f439b94da2b8456b802f14fe368c32186470c920abc42c8917095217242358e70861f211c40887370e561c1439d877f04560c3c1cd8b1f162e2b8c33e87db0b462b445338e3b13b627644ef88d71bf623b442e904d154e0b6c81c8af3104a3b5c2e183b307ee37dc3ec80c902f204ac189806f1bc250c481089a101760be4041503992e611c45e390390d5d41363bf822b09ba56b281cc28714aa286416d81e3119e40044c88fe90ef138ee2d195fe94cf18845338af28b471dfc11585a309ba1dfc2d1931c8fb71cdc1cd8ae30e562c5c18788470efe1c148268af30fb62b4453395ff13b223b430b86150256146cad68aa707ee37da533c4711512286439d8811170609d47b289db13b2277c6ee8e3b10ba16c47f4867302c63ff23edd0532b250e6e18788470e561c1482a839b2bf21dfc11585a32b6a01ac036851b2b224a1c53387db12ae1a749e545a397061834307923087371cdc38290390b4657ec382839a8b471c1439b90390efe08ac33e85a3104a170c3f387d902f21ff44de89b517362fec6f0959100de0f74147875f0fee20bc52d83ef298d168e39b93750e0a1ff44da8bfb0b4657da9bac70520720e6e3fe89b517f61dfc115882b105e1e7c1f7839b09ba4f521cdc7f70ebe0e6c41250398efe2e0c306860f0ffa26dc4de89b5137e31e45cd8bfb10ba48c4415882f0f3e26c4a4a867b17de565c81c523187ba098ca4487f7075d415618788470e561c1482a87fd136a2fecaca8f651595415638292310ffa26d45fd9054a4631c1439b904d0ffa26d45fd882f2462569c2d1c7fd136a2fec417882b0f5a32bc4df885d0cfa26f45cd9597136e31e45f78f65158634f44ba82870b4548c633e95caa0ab56944175039970609d4415882f195e1eb4a7c85a39f723fa486e9230861f168c9ef872b0b462c5c58f88470c6e1dfc39b830f0d7a185c30a851b066e1f6484495e9134203042f3430f8e6e2b8c31b904d15e611c45448a5514321c142ff8b8304ea191c324905315a241541fb867d105a276c4ec89731bba37ec47686b30b6216a471180af0fe6165483481b510aa0c3c06788a32071415631b8b83209a2bcc39b8ae30c92191c13a86250cfa11c45448a5514321dfc39d88110e0a1e7c41487ad204221d442c807f169e228c4478999118a2334166905511de25cc6ee86b30d5e16c4af885a8a0ab414c56882750e6e2b8c8268af308e2295450c873b0e0a17fc82a8aa705b60ed48db838d11f6095400483b51bee10e40d68138a36f31e449691b70d6541568298ad10bfe00440fb94df265a2af4122825d05c20e541c6812b0772310c30e8139210a148c0538086a0a70b543bf95d707ba57ca2d1c72b108e18dc826877f04561cdc38285a315da4f9c56e87fd1382218c4da8bfb136e23b46028b13149229f450686370b8e565456586472bce2e0cb0482750cf61fbc34386890b5639c42369055105a427c8298fc4a0ab1dfc3cf937520a9579e31b959515961dfc30a851b2b5a2a84a4b95e6ac1318dcaca8acb0b8e1ff44e08863136a2fec4de8b9b0c4e378482a9607a92e20b282acb8304ea19243238a4914fa1dfc3cf88290f5a408403f8957119a0b3482a8aa121db0ed41b58434a0ab2e0c3128b6b1492) (ReplayFast.packedGroup 6 0x2a443828af708e225d43fe89b7137a26fc63c8d0d10ba34f486e8fe9050e354c439886b0f2e2aac0f19001140603348c347978e5609e458d8b230cfa1cdc5738b2d15ee1c142d188470ffa26dc63c8d3d0c6e26fc42e8fe912ea0a1c5108a9121ba21cc4598d53113a23b42ff83010f2e079c56a8eff245632e277fc8470e5609e458d8b230cfa415c8264797908e168c1ed9031170618343078eff0f2e48c2871c0af01a5427e2cb80d0a0d31e8c5ce50558bee49da71dcd531c0f40049d88b7a90c3125c64b48058f0257622d1c2790e562c6c591867d100a38ec82a905715aa0ecc596870510c22aaca7182db0ffe44544db80c918f231ec70392fd0b86168a430c2790e562c6c591867d100a38ec82a905700221e5411592031c76201400882790e562c6c591867d20aa415c3ca822b0fce153c1f18b2d0e0a2bdc39b8ae7066e11c4a7e88610c2d415e59686210c4a2e0c00882750b4541564028e3b07be0f74968827917062e4c4c9931b0c2e18541cf8399029e144c3ec87e928564d8271dc8051c764784826c2790e562c6c591867d165a18845c18275209a168a829cd5310e221ec49881ab2b45168e3828af70ffa26f468689b718f6301456a8a5d14422a4455594e305b641746af90170e6e285c0f18ae7236e168c6c7504d8e0a2cb457b87fd136a2dac13a8ad516362c8c33e8a5d14420c0439b8ae703ee11c44ba94df1ce22b0481d919b06d206d47c44e3b900a09e471d8eff23c140c63f0881c9dff09e4594872b16362c8c33e8b2d14ba288454887050c422e0c57b82750ffa26dc8028aab277a3bfa802c2ef2bd93e1e12f81f126593bfe39b8ae69c771dfc77f8b830fb238ea402c2791f0e27344028e43165d20164028279165e3e1c4e68c4515a932e600482e7036e5362402c72b04f22c6c591867d1f0e27344028eff0e5609e465c4eff97261af44c9826b05f63bfc1d7819f02923fb679c95e8900b2cbc58d8b2d0e0a32e4622880515a93e1e13c9557165932e65978b2d0e0a3d8c72d4805965e32e43b38f3902f61ff44db8d451b8e2aac0ee88049973575c7f695e91f0e264c2908cb89fdb053c7f6956104c61bc41d782fb13253fb60a78b2f0ffa26dc6a28aab05de318c1d781a304d6264c063861d02f6552a7c3d5e926c2264c13486f09ec30bec1d74e3b84c6575c81086f1132538ae15f83aa99970b6c4564a67819236023edc5911561172679c87bb1f0d0c3e63c8c7b200a24b213cc72b0e0a1cdc423830f1c2609e458f8ae3164a1e842e486210fb618dc78289db1bf633345338b0097df1884533c7e104563fba434cdf52a451f6e42385c90c420c3c13c87370e561c1430b861521ca0cdc3f085c302da1f6ca7588619c6a179a3edc6210c2e170c05e88250b7618540a783dd26360e64aa785130bda4e1408e89a1210a546c106835e8b930c3c13c8b25163e1cdc571872b162e2a2452a8a191c26211c3828af308e221842e486371e0a38344ed89d912e637746fd8d8b178e294ca1b81b50ece1db424d87db14ce2b423edca8914aa28643ed45c98e0a1cac39b830f04f22b8c58b8af308e22c9458f8a8914aa286470985c915a221a44ed89d912e637ec6c58bc714a650dc6d181b50eda126c533d3bb03ce466c4579057125921a60318ad08b931c143958737108e0c3c13c886115c62c5c5798471164a2c7c5448a551432384c2e48f051c1a276c4b98ddd1b162f1c52981b50ece1db43edc81d1b1e2a9a2e4caf315c6218458b8471164a2c7c5448a551432539c30b814918ee207455385c927e207943ed486195e62c945718b17163e2a2452a8a19170609d43ed886107ee17245684861a7be37cc58047db88e2384c01793f113b627644b98ddd1bf6362c2d48da3277606d48cd45c987de547c1cdc2f525d509e6395830f108e1c1413c86371c561c141cd863724350e6e31b8e1310221cdc382839b0c421f84115881d104a170c1d9931b019214ac3fe89b7136a26fc4e08c7917f6217443185c91f721f6c58e8aa3194220bc41583ff0f4e541a3edc7fd137e21747dc89c110c626d45fd89bd173626dc63d8c791e0a2fbcacb8aa506d6306450389e705be20bc4158caf08020ffc4308b4f21de4bd21cdce1307361ff431b89b7136a31e45fd85c90fb62a045268a11163a413457747db8c6e26d45fd85c9137e21744de8b9b136e31e47828bef2b2e2a14578886912e9172656f8f0515c10e6e2ff8625170609d471d4279861e211c39b872b0e0a1f6c13c93fd07362b2c9138e6487371c141c187fd162a2b749fe8b1314fa384c2ff89b7137a26d44c48b9b17f6368c53f8f05005e0abc2b0849b14e622fc49186151af21404154827d0e9109e6382872b0e6e211c18787db073609e42e4861721c618542e18e41066e05b44da8e3517f61b0c2f393e48b932b3458e8adf142229345408e1315de1ff44db89b518f223b45fd8d8b1a7a1db49dd8aa320621d9ca3b8825105a0ecc6654279861e0e6c382872b0e6e211c3ed8e130bfe3fb42e487a114ce185c87185c31c821f840b69177137a26d44e088251c6a4a7c5cd8bfb10c60eccacb8da31e0a3d84100827906be026404d83630879299e2ff87fd0f4226f44da8d0d17362fecacb8a671e0917267f6830f07361c143958737108e1f6c2e4861721c618542e18e41066e))) (q (q (ReplayFast.packedGroup 6 0x30e48cf89b718720afe5ac8a9684670afc115823304f21edc38288410fce13741f387371aba18dc32e865f0cb220e4af487fd136e26d44df8c71187231ec66c885d1f72383c2fe95911c9e3d246d84e4f8112393c03780df0b85393e3f48e4f04ba54827a4c0172572425c05f935312c200dc4ab88f706d62f2c86f8d3307a243c40f1859d16f5383e32f865d25e21834a608f1c9abb13743f382bf045609e43db8d5d1bc31af430b95911c1d357638284dd0e6e08cc13c87fd137a2e6c4db8c7b187221041f387e7057e08ac3db85ff0c464bc413a90211aba3d247b98b2116322b4c554867d076a0dac16d8d5f1bc20774a1b932d014e09148f1817f1382218c4da8b6b136e23b41f7841d086a10dc1c58abf1e4206b4637c13918de0b327b9c70504661374af24f498ffa26dc61c8f1d1e921484aa0845b0c3a13248bb92229e3b005c00d94369abb0afc978870509ba08cc13c87fd136e31ec42083e71c9e077472b841b293654245698d5d1551393e12e932c9c1f42245dfd1770b85137613c8841057e08cc3db87050e6e137431b865f0cb220e4af487fd136e26f44da89bf18e230e463d8b9b19b221747dc8bbf24de17f44b0895d12b200dc4ab88f70046269c2508d3306d60f2c50783d10cfa437c372859d062206d47b94bbfa5e2183c131929689bb21043db88b524ae575c13a902104c61d7c3b08e570cf614841f78415083236c4a4d87fd247e425c05f809326a6005c43689b7137a26d44e08bbf0796258449e895718f22e6c5b58863199a367c8ae84350562449a15fc4dd0e6e08cc13c870510821ff44db89b5187233649ea82bf23c618dc32c945b2a06184e59093f715e917f634e85231c1d0afe382823304f2137442087e704561edc41c8e4f2b221af415f94772bd10afe13c88390e0a08cc39b84dd10821fa472786bd0fce08acac887fd136e30e41f394610c2650dc04882bf098e185c78e81471c6a01bc0d88bf3053a17f411a81209c9f0fbc3fe89b516d626dc61c87b71c72393c9fc943725624abc28d86110ebe01bc3fb817b018e03b40d193b70836526c7608343157e3ace6228aac89bb09e4420823304f21edc38287fd136e4fc47598eed299e13740a4929704d2478c32e865f24de006ca638db0a99f1edc7768f5b197609a48f1865d0cbe006c00b94ce9d67105c20c88392bd2575c7599457299d3ace7ad94cf05fa3acc3fc54cfa98e269a759c1511d661bc2a63cd4512b94fc63db82630ebe1d842908421082e106484b8d451b61393e34f8e4f0ebd4a5e3af87f70761184e35e91e3286e4a5c7ab44218c26478a119c7e104661c1411587fd084243f60349554884309e4210806d0c3e1372210c06f05aa07dcae887b7204226dc61c884108420a3c5bc8b7f286e1fdc3adc0e110b510860fb9021053a0974073832f05e63dac291943684671f84119827910821edc382842127e201ac03493570eb61d7c39b87fd136e26d461c8cd921fa57a432f9477a112185a87ed43701ba533ca1b82f30c2e031c31b865901da516c80f85d521fa2bbaa2dcb03188a2b1a3adc42127e201a49ab823304f221043db87050d3e2d843fe89b7187250dc0a386170c36197c3ad801705a620e4164822728b5518632f9296a7e31084119827910821c143fe89b718724fc4a8c806f07d61fdc28d94a528294fc642087b7204207dca2d95410ebe1d74a5e828f27e1516e1bd869d275a0364a1b53f18a464fc4a1bd5db134d4fc6aee80170cbe185a6a1cfb925a91086119827910821edc38282ef1a8601ac0ad806907b20524ade928f242632441f7841928c209aca2b85210a46269c4d58959006e23dc49e89570086011c4d487fd0cfa2fcc1b489b7137a26d4011842118722e6c5b58cd90b2211cc235916b17b621cc64f8e5c9a8708ccae884dd84561374037423384f2210413c87051a862bd43fe89b71872311456293f105de01ac0b8817d0466551c909954128571064a0d801b002e26aa9f8c2ef1c721edca8c86350d3e1a7428d89ab0ec24c2406c81512a9a031c13492150cbe38426a1c2790e0a1cdc3fe89b7180a350a9ead5df15c908ce0be87f70465350e71c837b1a864d5c9ea817b02fa05dc19881ed046a04a408f85fd27bf03fc02153d59c724d5c1bd87b72a3218d41f587f70d3e146c19494150ec24f5411c4d4385de350c0bd817d2829350e177837b1c721edca8c86350d3e1a7428d87611a86216c19480c901b20e5c6c08ef70045350e11382351a7e4c248f18ef70cbe45bc2fe8d42a7ab036404453bb8766205c6d8530990724c2430e53b181ca3a0a9bac0cd142d4b463f99014a53f19f45e28a170d5d48c62c88fd0a457098c3785227857a07441104fd19f623f4290dc151011547b62fb85baa3c3190c95e51b78a364c6a8c3c67d1b8d33be7328cef1559447e5b18824a1df0dac5514e9787ee0ed416d8e968eaf05243ab928ea0af0bb47fa8c0d1fca195c32d8080a09b07dc0375031a3ce12945a983449dff26c445a4befa5ae4bc2435c36711711e5e0b981750655168e63c8bc703ca4eea13cc2790e6e2b9c42385a30c6e2cb459187050f2e18848f083b30fc208ac3fe89b519b221ac55594e318321fcc6998bef160921ae42387970c421f8411592028f2f09e439b8ae70b4618dc3958b1b164619f45968a5d1442) (ReplayFast.packedGroup 6 0xeec61c88ed233e0e343b390a08eb709e406a8b250f6e2c7c58b87e125da25ec3ad865f0cb220e475d95e916021fa43f087050e6e2b8c2508c9704020b2412e92f126ae393a3adc27901aa2c9472b80d516562c943f08279162e4bb49de897b04561f9c3db8b1f1bc22c949fc92f120422684580867d0e0a1cdc57184a1092a325c15893ef03ee0bcc3ad53ef95a22a9c16d83ef164a295450c92f127f23d548838275204226844e681bd014e233c12a859b28dd4ef611580d526db2b449b6939d154d4db646f82db0bda3fdc2f08abd01da3662976cad10de62caa727c7e70fc208acac8920307ce393a957c2e1125a166c2ce8b9d16a6191477251299502025c5364a579ad62c0a2d1c0190036255a281c41523c508ce16c8c1881ab168c11982791082035431b86590a0638c439b87050ffa26d466c89b71872536c52b8e41a2522b72718c2ef04f220e43f0822b24063876307953c8a0709e406a88390cb2197c32e86371082168c1198e410e6e26fc42e89b519b226f45cd89b71872384c3828fb91962140c7188d751c3a283456e8afb156e333425090df1dca1e8c5ce86e49c3b1c1470e4e31936a33645b589bd173628745908ae515522c0c55f94a721ea128490790df0b3a1e8c669cb530dc9140e4df885d1f7226d466c89bd173626dc61c8c711c262c5458e8b27154a294450a8ae115762bfc25083d121be34cc372859d293d035639b80d488a32e4c71c94a281ab09e42d187d9267621043f0822b0466384c38280d508a2480c72095ef136e26f44da8c79180a30e45cd850326da295c66c8b1315ba2bb457d8ab709421644718833d8dca0cf44564503972e3bdc30b8615082e0e940498513251d114613c85a30fb24cec42082330e0a526c3ff89b725da09e442087050b461f6499d949b0ffe26dc61c80d50466384c30a833708da11442818e1d0ffd11464208705162a2c9c55287fd136e30e41e8845088db17b42ef40d584f221043ec85a30466384c38292af1c8226dc4de89b518f2301461c8b9b19b24bb4180936d01aa295c5068a7d14922c4c56e8b1915da51ec57d9129102e3a942368ccd0c8a1904409828919a53bae3d2887a94af35ac57a8ae508e2295a06acb6b1872301463c8ef726760fbc7758a0d14fa29245898add16322bb455b88171d4a0da48f9881305121dbc6a98873111a03543f99001254308141a040d5915a34c42d482e301a93bae6b58a1d14b22bd457292a1157e2f1c238876d06d239c43f98eeb23354db61808b15164e2a1450a8af115c245acac68ea508e221cc73885b1111a427a976ce1326da4bb45938d4515494db658c8d4515414bb661c8c791ad6287452c8a8d15ea2b949508aa90eda4ef2957c7e104561f6413c88410b4608cc9788275255e3904af78451936a2dac4de89b71872114270ec9b516d626f45cd89b7187235ac50e8a8d16422b9455f8aa91606125425082d9241e1e8c372886d925a166c2ce8b5288a31f644208e132676478ca4d83ef082e10649f784510a07387458c44519ad6287452c8a8d16422b946d88abf15522c0c250886d0aa20b64907915d040e397443d84650b3611442818d52a55f4bc413c8b971dee4cec1f78417273a024c2a882750e0a526c3ff89b7136a270463c8c3916d6218c9579583157e2aa416c834324f303b493c52af9c262c5458e8b27154a2a145288a1515c22aec9b68d9f22ba081c6bd512996262bb49fb8afaa2332b345638ac3280e34ca7b9c79f0f8a02fc00c801700364d4c4b0849512ad36e6a43801b1b71357663d82db06d60ed480e892d241244a22d1c23304f21c1442085a30cb235743fe89b7187227949574d5d84f2168c41c86590cbe197431b823310821f841158e131c8226dc4de89b5137e30e45cd8b6b10ba3dcc5938db11aba1cdc569920326922afc1f891189abb2c0c5698b19151a296450e8c7b18f21c1455482db1abe328449681e30b36167486e873710a235743b588729ee708cc4f245a3846609e442087050b4639044db8c3913ca3dcc957d45b0e6e2bd42c88b1915ca449e2388e709ee708cc13c884125da168e89385a304f21f8411590fd0c2e55fc7b98152a24f08cc13c88410e0a449c72089b71872279458c8af527e2295c23892aea7e308cc13c8841224e4bb672089b7187227945938c79137a2e6c4768c050b46384c8f183ef0e6e2bd45698b191642296450e83010e0a4f549508471178e1db42d885a903ba03243f9919b036a0944372838d092e0ecc2f385df02320cc2893c23304f221042d18e41136e30e44f28b27136a2dac4de8b9b0fc208ac70991e307de4e7439b911996062b4c5908a8d14b2287461c870527aa33343d18f49157e0da417091191cb93d2617692ec8b4709e442087e104561fa41198e130e0a39044db8c7918723d2489389e5143a29645468b1915522c9c57a8d8b0b464abe39b8ae4a52f2b4c5549257876a0dac16d8c18a24f185c2e191771ee7067c8f14f4991da31ec61c8c7907ce1c144f28a1d14b22a3458c8ad315522c9c1da8d5f05b632840ee873727aa4ef457a92f1053a09141c683ef23c508ce3f082329c1f105c77680889abb1ff44db89b5137e31e463d8cd910ba3ee426e8a1d14b22c8458c8ad315ca2aa4a538b030cfa371c97a836b05b64bf42cd859d03c611bc5b944dd936e)) (q (ReplayFast.packedGroup 6 0x558e1b28c2c9bc357ecad28de12ac62b4c57a8b19165e2c0c9f48aa90cfa582e2c88fb19eca3ec44ec55639bc2569cb059563101d582e56a8b1b207a2aac16d8ce70cfa45f2ab1c5fb2ac537866f08b2116465254af089c717f6323cafd8afc9bc33784afdd5a7123d37862ff8de115a6287452c8a8d15ea2c645978b0327d2524433e85911eca276c4ec89df1bba337446788ed10ba3e6c02e85cf05c20b9c17490dd01da12942538abf188e2f3c42a88510586228c4398425211e0edc0bf8391048e21fa6f0d5a71bc2203a499c9330b093786b0485fb2ac6288452e8a9115aa2c6c582903d15ce57ec1dd867d0e1212846f083ef22c5558eab1960b0fe655fab07c7091bc12e6616b87f317320caaacad60913f229a45638ad515a6501c5658643229a540c4158c8f139a1eb42008ddd19ba452482e8c830b9d564654e9607155155feac895950e1255fab04d6091589582eb04960f2c12584458c94972c155846b04961116064fa4b09cdf315c958461fb960aabf72cbc58d8ac1207a57eab07cb1b207a2b9cb06c67d08e257cab05d5912b2a19f423887092be60eec2c88a0514ea29046f0560995ea2bdc57496078c86404aad2cacd1642569459155ffa29a33a2afdcc450cfa0b848be5563aac62b2aafcd3e9294d57de00f94fd0c3957ce88185a891bb11c446e55f18b22338aaf7caf120922bfa6f6c3ef1bd922a60f188a8abdb078c461530d82564c32af3c01712ad577e1618220a9872feca6146698d2a19a2aeec1fd275a4b5c36655d9810e022c0448db8a987530c58d55d780862f3aae5c47115cd56fe1498295065d458e62380ed22c5168e00b85a2ab6b07740649438ab4f1cd406a55a5a7ca404aad1c1c9008956569f39012ab234e4c809557f87760fdc6718a0514ea29046f08ae8aac72b1c56295631585555eaab85e090771bb43d0883aaaef1da42388b4b9ad62d2c52955638c8637ca8b1d1630ba608044a7835905ae24b2aabc5df066e4b22aaacb050f422bfaaa7d2751555553657087a115cd552e9fe8b1aaa8f2bc43d08af6975f2b345898b1d16421da45d98baf233d54f65ce8c96a5931854964861ca6eb033c9ba5521957a4e5e17083bb233e0fc49cb5019a0322c02a8dc8c12225541e3cd81f30d9953f62b98526a9d7310441286cd052e0f92a6dcea328ca01ac29354d783f651b2a67c0d9010d531e1f093eea9830da455d5441811e5102a4fc41b1079521e047801f0a3a054c30e5483a146185c14b816f00dd51ee84b8d5f257151de832908e918710d421b82a10302230aa37caa10cfa2a8aa30c3f1247d4fc65c1882327df07dca6f52cd8d0a332a756c577259903060608ead0c3a14fc30b53cd851a2de29b6c6870d122134641908b0b9d4cb613394d7011126c629089b0a56f0b8495b526f8332068c09351e38a364f328adcad315ea2c0c55f859105c222b287ec54d0c29429620c95c9010d3e1e3c98ca702925582727c6912a8105ae0ca816b290d38ee29f861c9c63425c1e092b8977f1edc3be842081ab1cac06a475b8c2e170c0cf917688bb2efc30b44218d2250643af82390d99035613c884101aa09e43ad845d1d76108414f86590c6e2c7c58b8e4f1c622c045798df31c75393e5958b17164a1da458f8705154e4c645ac9537139a25cc66e8dfb1c9d10863f082690f8a105c8dc84210ec13bfe75d87c5082e456c9378d2d85fa387222ec27908ba478a3f3c52125da42945b045038a423bfa22ec27901aa1d6c20b8419210a2cac58f8b170fc21174579936d164a1da45a68e3a88bb1f8411582790fce03543ad8417083242141f78503157a2cac58b8b1f26da2c949f78b011a5a0b5c16c8aa721fa1fe422e86a11f0e4bc403785130c293e1e1eb8f8688bb117422d94829a5b105c20c90850fc24db4592855107de140c3828d2d1726185c30a953b02920e641d2851300de07ac9964d2d8ed22af433e8a8914aa286430f8d6b1d1a27344e9859b12e6235c47088631cba34b4353836303ba499a9f7c551157a2c7c382927f15c635ac4e689d312e6235c470886317ea11949ce8aa705b234b655e8a8914322a9c98c94311a5a457421b83130152060c5a953bd8c2a0cdc236536d8a42575cadf475b84f221043ad52ed9e7255023adc0d5163e2c5c13c875b0e0a2cac579867d15a20eec40b89cd12e656344e8885d1bf633746ee89c714aa28643ec92ed1dee2c046f185911b0211c423588ad17b602b4173884d126216148f186370ce14bb63828b2b15e62b441dd8a8914aa28641f78de11c771cdc5714de18cfa205c4e689732b1a271c5f48ddd08e22f1c5a685a90b621dd43f98595071e0e340af81b71c751d6e3ad870501aa2cac58b8ad10776364c4e689731bf63374a8e8769163e09e43ec8de11dee478c31b8ebb053e393e5808a8914aa2864382873715c6128470f84651a66325c2ea87a30b3a350445bcb9d116d37863ad870501aa2cac58b8ad10776364c4e68973138e2fa46fd88e1187254742308b1f04f220e46f08b0107de1c1459586a708c21da456883bb0e6e2b8c2508e1f08de119464b87a50f46350472786172406558a727c3ef15a22cac1dd8a8914aa286497882751c9e2af41709577071e4874459812c9c9f0fbc5688a8914aa286419982091e922fac09694549bc309e441c936c8fd3) (q (ReplayFast.packedGroup 6 0x45b29d8c6232761415e1b890568b9301a42e44e0f8f9e383aa56c2db29594fe69fc86bc94530bc45144dc38d36370aa6ec70710053dd634a8f74a067087c8194f718d3e3dc2838c38320e1526e34a9506a90714bcac5541f8aea507a954c0912551475629791d497bb1a3c5ee544d873a5372952c2ef25493b6e22a8eda80670a6c019504385b645f46ca4c6b87ea06ac63549b98132026c21e48658f0a410a41dc6450a2306ac33940ef920622942e786410a21018e4d995a71076018c420877f137227e45348acd15a22b145639407152e2b54661864306d626dc4da89bf18f2301463d8bfb19b2217482485cf21ba129c5f180ef05ba0b7c6478401190503be51a8a6913f21cec40880ef15961a4443240efacae4bf400480ef20592f8e1ff87ad106126e64d9883b00c621043bf95a70bfe51245f189b89d2f19f48e48da697c72f8c5518a9d1556190c7b289db18e2369c550869120861b1c0fc84871706520a5f1c73b102217fc16d83b506d620044db89b5138231c463c8c0518f623b45fd88631abe2f8c189901703ba033474b904329365134591549b86d6405c1da82db07ee3d94732930518ca56dc5208c60a89b2974548903d2cae2c6a74bc67b1d2e2c8c33e86c9163526e65748a9b15ee26e466154499432295458f8af316022a9c59694e70b220b6c1da83f71eca276c4ec89df19ba233c476885d20921a1c344945521ba423c8368fac80c720ec4d98063159a2b445638acf152e330c4da8bfb070a210456a533d8f4a081ca0543858c863c12031c83b267a26cc2ff8063154627c45168aa5153a1a142c8944906662104555954f07ee190c7328fd313b627644f082e705d233744c488632092173c25384a5109a003c44a88c9125203d46bc807b0356092c1c2944b859a10e2a24cec12c91018e031836b100226d45fd944907ee3d94a3f86eca89326cc420944a80c726cc58f8b01154e2c942c882db0d0a24b44ec884100c62cb299ec83b13662bcc54d8cc3136a2fec4208af707ee51d24a3c59d198626dc63d8d5f1382218c63c83b505b60dac97e81e31b36222446394fb01a520ee4d9964f1076251c63e483b9366593cb28933d2b4a592c41d89d91872516c1fb9449289a10a45544c7d936631f4b294e4f8efa393a63ecc7d15462a9c5548aab0f6e540c4e68c711b4e2004550949b0efa393c921883c98fb1cecad382db076a59541b58801211a26dc5908a1d14b22a345818c79180a31ec2c88d5f062640540ee80cd2cae31f458c56578e0e3e6c97e8ffd253d595616d95a7163e2c0459585911b2a585c4e68461203219ec33e90bd162d594e5798af51a9e2a6ab28c9b328964cf4b27cad115a6353c54b533d93664cf4b25564da2fa540a99ed5a728922a8c5538aa9154a2a7434285912a06585c4e684611bba337463888cf1b02200416b8ec101920d8c026962b083a490c2c5861989f2125c2b785d301da047c99e81b102ee1862b15c83d06b61f143e194fea8930b6cb15836b211a2c845819449164d58ae16d8b1f16022cac59285912c563652b25caf315ea2bbc5008a7115d22a6c578836b198645cc1dd82db136e1dbc3b88c3918f643e41e283130b3a41fab24caa7153a526c9825647876a0d52b22c6910f0a55f436456338d221e14b19500787ee39948038df68027125c009564390423cfc008564193b637745cc563f8ade13f24d9c84513650bfe44e8138839b1784348877d0ff21b2406181cd05fd26ce1c095a7123e26cab1ec2c5048158ee0fd94de9b3716746cd526383ea498ab1cc5490d8d42860fd837d1cbb498c6f0c243047e0b4c11049b39bc242845698b2115ea2c0c2c88843165e4fa4a488f6519c6276c57288e119ba173c25284a71cba26cc55f4e5da142210c5908b03165e2bd42c8949119c62b945498de093672a3452c8a1d05c239741b189b2ac6f07ec9d6562383ba0cc2822d0451bc5587e6ee88e11bc6118c72e50a1a14250de42195a4a1434284421961f1bc2569cb1c9437158e2b54321883b17b24462a1bd5a71bc2587c85096391086588c1b982ed2c1250dc582955521b550dead392610d261a54454963b102e58dca1b563b939a58746ee8b991bc63604a02816f08c20324aee806eac731a443be86c70d92513c0fe81f5257558de1d980d906554286b0f8843259a3784ad390a0a59b2b1c56a95030c86273466e9118a1435824a8189c717f6428433d8691107640f46658aaaa143540c4e38bfb259a2a7458282db07ee436c41d91070f3e1df485052cdaa06271c5fd89cd1bba16446f184610d8e1df441d8b29259a2aaab1ac6910efa58ce36386c9289e07e40f792baac630bb4930562f83f6216ab16c1fb1bba0284365562b8d0a45f2b14c1f517755316a6282390ec54b565638643280e29a44fc8a5b13b627644ef8ddd19ba30e442e8de30b9e205c50d8533094e0f3496a48a99152185ab11d6232c4f1a44b12c77d22a1588e62289c72c3a2fec170883b158158865638ad52a06190c4e38bfb1526296ab0fd5a70bf64642b0ec9cd138e2fec41d903d16521a14467561b86fe26cab0cc6911d3141160ee9044ac2f3a9ca815615a88220f2b08c38113654ab624b857d09e922a630e8e390a7e4b649568634888b11144544de190863782918cb2f16064fa49184de187023782afdc8cf23dd) (ReplayFast.packedGroup 6 0x2cbc5608f6305b23a32427c6430b22339c4e689d11bba337442e8f9b1bc6312487d8fb9109e57027d1cdb1002e02fcaca805f1c22006c00c935306c2255c47b893d229a4a0a3facb0316422bd455f8a1d14b22a349f483fd06ca0b643fa4e5d9b62005c05f9595003600649a9923f12ae23dc49e95fe99eb02340a786170c3a14fc7ad8e390c6a0ebc0bd91591152149c010826e9153148c135808687232ba457a8ab115ee4c9c6744279a2fa2052123c2e11f45018e6028c3919ea378a02ec05d00c62a9c5688b1f16022bcc454827929ce091c33e8685206a2c5c59296451655091e5538b01165a09e4a738b1f15e6164482c83f72a1e3d944ec89db11c233742e784a51cba41244ef885d21ba27844318ddd0bfe33dc59582470f1e0e427ccc78f0d924b3cabd4391a7e207ecb218824848f12944768af30b2229545448a19162e3e6c49682e905ce2dec4288d5311420edc847839104ee091c21c81ab190539761fb8af30b222c7c5448a19157a0b849858363009a381c7cc8b169c0f07ec72e48a980ba018c5538b1f160222a433d867d0d0a2c5c5928e070f0a55f4b2286c10d99381e58f867d162e19ec5688af3165631144e695a72c5922a602e90cd00c601745798ad1160216445538a551432204467b8c450c6e19044e68ddd2032378c6c082e905ce0b8423080c9157a381c58b836f115142f634890bc91530b5c5cc95dd07d605bc4544e07988a274442e89cd1bba271c7cd847108d6381c444892f0b0a19e40d680d0936737742d5405d80ba458a133c5551a85017602e867b00c626cc54b8e9904cd26ce02e8063136540d634486870cfa1fbc1dd8817139a27446ee8cdd10ba378c6248d8127ee43ec80f86710152470c7d949b3936618dc42192cd108a19f496a87270d0a19ec8a887670efa2c9c81a8b28a5ab2c648098b1aa59b2114966405d936618dc031805d15de2bf45668aa30b224b545238b231daa3d944ed89d919ba41240768c4729922ae296acaef159a26cc31b8afd19ee593a8b1c845286d01764d9806300ba2a5c8b182669fbf3f7c824516386e62b1c5629407108a2b4c4218a4715aa3b5462380ed22c64122133caad158e2b14a03884515a6210c56a83fd19c64b5202ec06300ba099a8b1c94f1c87301461c892d1c862e6267bc591188a27344e88ddd19ba233c42e8c491bc6360487d90cf05d20b9c86e8fbe889b2224068405d9366210c4228a471daa18dc966844d188e03b48b18b03165e524467b805ca2c7311c07683732c96164472385d1129e30e49ea84a122c61c14384880f2afe044ca6b444d8c6e31a4838844d16062cbcaf88ae4889b592c22682e120262b02966d5911555099e42188452c11071620d934880c7071458f93290d0a2c9433e8b170cf62b4416d8af31602164452a8a891432018c31b83010bfe51241da865d0cbe3aec3e7829f259a1e1413394bd26ae268405390b7157a50c41f8938711f2234c6b8884906a94b3656892cd16554e1e5b58cd9241e45742e7820519054ca60e28af31602164456890430bfe0c04a2490cd90822caa7d8c8391f5b0dd49c34d11a65246ca226c59111a224b448189d927ee3d9457341c580c618dc2ff8fb10fde1fc4b0e8a4d15de284457e8acd1a220ed441f8b23292a3d948fb89db13b2337447690490b9e0e3c1c6844d20da423c0e28fac9a23587457e8aef0c6e2c845668a110fde339c4e690cd259a377466e85cf0aaa3442b0ec8430d0a19f4180961d15962b3c42287272c6a588456956538f0a2194b28c2390ebd587642186850cfa1fc43f788450e6a3484abf96352c3a585e6ca8b26aaff2c64abf8b1aa59b1fbc18095032c2e43344e6802d1bba337468d85ce9f63018c9668afd15de164456686372ca23ec4591565195fa2b3457785912086593e41f8b20ab2b005c00d95949a4317ec02687391f0219b40d2819b1a41592600b801b00322582acac01913553f061b283550626078c7e052cd80c64b34aca960b908a2b4aad2c6910efa5062acac0632b2a4b3431b8843108a2c0cb058b2eab2b4b344228af4a59b204418095a510864b34b109594ab4b18dc42196492b4a592e8098b04ac9318dc8098af6ab4b1644821558b8b36129469a46dd9bbe1b742e943179aa621cc5bd88b3019a07a418b4c7d87ea37da031c9b3163e562c3428b250cfa2b44ad383010bfe018ca2495a5104e204463e55cf819e16aaac5c9b316022bcc2c88ad1208626cc180958b165556965959633162d562e2ff89b315a22104a245249807e492291cc59324714db63f7936c9a8700a46a1434b8a3a0d2aa5fc04d297d056600e81588def106c37b4835834e20d2967c729259d536e9ca94da892b1c2424a53a586f64e929e7c5930c1502e616f80b8a54f0be4953530b868603cc07893ce9abb00f46ae501bab6e406a924cfb92b9d48e6014924898c3159463041659f7205927e3c7a71f8d1d5e3ab806ea2b305448ac434b88320d2a04dc09b2471346e01f8d1aa20f0b6c8834159a616056292fc1fb24bd41662539058a33700ac8cd548585de521237bc7d30ded025634d80948dd738443754835811a20d26e8c2ef1ba1541e3838a26a2a70bbc8a954db85ea536a3f3c65d0fcd297e0368a5ea7c716e49f14a8b8d3a2a2a965c6592595366616c8d988173165c05c516d8706))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc02295d694d71d9c5354eef8f223bba984ca3b0ff6017424694c926125564397950eaab307ec246550f8d2a1fec02e848d2a1e054417793eb06fa0f5ca51865d0cbe20e400b83b1056a0af411d550f8d2a1a4c020804506fa08fa984c48d0ff64c2402e54c985de1a448dc549180d207f45de5449a4ca01bc0a49484a4bb07ec3674a3b8ff60174246872706fe213c51d82ef24ba203aa1bce4313b1497639381fb2142046c42d4a3b8ff628ec02e4ec58b1a13e251dd3090d2607ec92e87910e4e0dcc931946d1d8a03642a48a3b28a54c2617791b8909f213c246525d86fe30228dcc72f06fa4982604c2ef24ca499c19581fd01c601ba427c6910e4e58923fac6910f0a5564366822b0d911236421884f153a2bf43fa87fb00ba2c144228b0319ce0f2c4e688d718121e7caaa86910e4e52f43be87870d922d2424681dd15260d545594c099606339c4e38bfb105620b431b83ef07fa572455982f506f20d6ca338b7692fb18441d6484fa86e213c55188430b222c8c4be88451642339c4e38bfb18b6323c1598d2092fb2c8c4228c091641213e421884e9153017c00d8e11247e49644be485fa4ba1ec2427d4370ff601743fa884f108a164445491b915560f2c393930905b2339c4e68ddd11ae378c1aa846110bd4c265488a5d0b222e2c4e689d11bba337442e8de320ba34e441d8461297a512459484a10f4a32042e951b98f3e1eac3d68d2124ea1df4a5e8b49254a3322690c6430b22339c4e689c713a2377466e8bfb10ba417487d904919ca20ec7dc8c8091531fec02e87f5109e21143cf8b2f0e4e50ec3c38691297a1df472791b916921d743af8db1091a22a417e8d2119e94af69848764a3c345541374b8b99ce2cba427c8431716213c4ed8dad15552e2e42789cd12ce50dc95e91e1108621142c894c91a662e2c6f184d50ce1478642187f5109e276c8f052bda86e213c4ed89cd2922210c6d6950f1582211467392bcaadb2114597550f8ff601745bb867b1b122114a64cce727d152463fa884f139a276ca4891e1a3c236b4a24520785ea0d628f0d1e1240d4af659793e92579524641f961119ce2b92a24cae715262b02903d61115cd331e252956c90bf077490386ca909f33746ee94370b221fd43fd805d28921c14421884f155621148248aa901da36b46c08b3f01921fdc3498695198e2572427c843286e1fd43fd805d109e37742c88c492921213e6ee8de308c25844a5e8ddd1bc60f2c6fd8cdd0b22205c4e38bfb1b5a2a445738b290942118c34285d3109e1ba40768ac10402217a427ccdd0b22173c32085d30322377482e90fb189237ec16c836516a6587c42786e8a923211466e88e1292152f639390bca8933374a1b85910fea210ca248aab0c8634ccb088a98a893210c3fa9449286d344616c83651a224c9aa24c8451bba312466e88e10b225124a48ca8d165e4fa4afc85cf1526129c25293f1157d51263978dfb1bba378c2309611217a339c4e38bfb1b5a2b9c70f8b28a86f1fd43fd805d15de2a6c4228af523de210c4228af507961c9c46b94372a8e1a443be86c903ba0d545bb8ab0a86f211457a884318122bdaa15c69116ed217e17a885ea7e30b641fe8365261537d66fa90b69813339c6048daca70f1064976536da59e4bb42d18c5398a60bf40a89212a5db053c78790a4a59f105ca0d84190036579a852c08d0cbe383c85252838bf6464639c91909c1f148ca144c538f9e09a4707869d0a461d925bac4172855213e1fc936c8feb21143fd805d10861fd44278a6113e22a8c54e8a9b15422aa4555914d19d2323c6d68a9507de49d417a852119d64a1c0a88f5b0755213e421943710864b3c4278a0514ea29045ba8ae8909f210c96787f518a6164442793e719ce27346ee8cdd1bc639042e784610e66162c2fd849709e9213e2a8884e99d714843dc8a33176e022a427c59119ce27344e38ddd22922fec4274c5390864b3c3fa87fb00ba2bbc5769283072214843dc82f5176e28cc045928702a23d6c67383ab138e0fbc67547f590861fec02e92ed0cda06940d38c530fea2a5453089f115462a7454d8aa1155257fc55547f58ff6017442192ed0cda06940d38c530c6e4e1c5978b21163219f43fa48e585fa3cf48aa88e5018d4e1e967938719ce271c5fd8ce518a62aca9c3d4490b224e1c9f8544998a60e42976c8430ff601749768a6113e22a8c54e8a9b15422aa4555914d19d2323c6d68a9507de1e7c93a82f52b923bb4519895ca5db210c976943796322bd4590867d165e1fd49f48b031be60de47238ae4a5db210c96792ed286e281453a8a4116eb2bf457d8ce70cfa27344e389731bba23845fd944915660de47238ad908e21c245a68d9f0d661dd45ba544985b20ff41b293271e620d0c4168c65016a3e92a1bd2ed10864b3c2c8938727ce4fc667389cd13a2377466e885d1bc639042e7867108c21ccc2fd92aca70f164467389cd138e37748a48bfb18b6213e6f1905d191e11c41ff884ea65320bc41583ef0f3e3bb2993c2d92bf54bb642192cf0ff601745748aef15da4a0c1c882f514664c9c6478dad07de1e7cae48eed13554b3e5918b1b0cfa4b3a96ad37506214b3e57b903d19ce27346ee88cf27c20b642388ac115ce4b361bc8e46a507551c57883cb1b5a30246c951638a42575497650cda07a) (ReplayFast.packedGroup 6 0x11a4ebd5c914de1ed479c89d702923082aa2c8451c7203ec38d86ff0df21f04162826f029e39d4aa24b55897e2d52b22c01b00325642b21c6990d365642138caed15f64f9c5068a4915423ed4138536b95420b6455b4a6fab9257744ff801b0032011c537439187222a6a537d36b14dd54a637d821b03a254a497b497d8c4a4c6c5c1862716c6098c4be4ba78ff2564c5d3878d104958d65768afb16364f9c863562d8dfe0b1437c56258ae615bc37c56218df615dc37f561f8c3a05441d195fb0ff1476e25091daaa9b553456f555b8ade13d2a9ac2fb2ab60ea41d882952a69587614886f0ac271a143a556098a2e153a7d0c2d91f4157fe3498695011157ee3498695011532a617e8ca8abf30ff47bc4bb195fe2a7457d8bb1160532d61488cb5075d57c6af386c70a8201ba3edc7db1565579e36582990d8d578616c836523e15776707814f2b923c3c0434e0f811a023c7075547aa8e2bbaaebca1514a22a145be55d5941a292453e8b7cab23011c02185e6970b04141bc8b851fc953d621294f4aaff0b4c1098240aab35784590555394b654244ec4e378d2a38da715ce2b075d543e6e685e12aa64f7a999c3b32665532634986951355520e39a9192a8731da45525437821a3842a0ecbfb260d4fae16c83cb07fa0d9461b8c2ca79330e498450ad85f642b26f0c1ff1bc14ede49c8584a613204c6738f1b0ed22a8207dc735232603ea983d2c525db527441752c59e0a3aa2947cca70d8d492655f922b99ce2a528ffc8b91535443613783ac9edb18747b68616a16f0fbc01750a583aa0d826ddc2f5082236ea7d1d45d14fd22e61b288b89cbb07e43674ded83f21b2265ac29b07d92f560828cb4979f208c98d851b250d2e16040835c9477010c022835c92fb25f4a444a2989021b1a4a2c3ef2585213e321882f170a3602402d10d1e0912360a4863481f7210c07d41079ab242949a940fb81f62bf4574848d160a041c57f9555108a2c0c51d8afb1ad61da44e38b4d17f62b6441683fd15660dcc723475783f64faa083c0fb160a12343fd805d0eae2c0c427810715660ff457e8afb0cfa2ba439d8a4114ea2814177838306fa20144098945139a271c324864711c22fec41687ad10fe225c4fd83fd0fe6165c98080f7069127ee6ee88cf0b520b9417191fe900b19f43b98775100a276c4ec8ddd187247cc40b8ea5076621cc6a98a23065222f406481dd13f616bc467846b193d27ee44b88e107fa1fcc2ca8851040a0d240e3825700f603da402c3fd105a31947988ce50f5a56845a7807f13a621c44668863035a0f3ca2541078ff6017411882ef020e42da3abca291cea1a743ab40fba612211407d8843100a2bbc5768af72a8e2bc457a86431c5d20164fd9309108a03ec4028b1316462c7455c8b2127ca221e3b48944900b123442280fb13f60df498487fb00ba0bbc1c185ff0b22384c40288871bda3a547218813129e25944ec89cd139e43ec4b98ddd131a31247cd8de31b0211ac06480ad065a07743588bcf15222ca4560883b05c621444928bd517661e8c3d2887e97ab1434a418bd49bdb164450e8b2f27d229645938abf19d250ec82c8fd313b627646ee8cdd13123e6c2e78749094a143464f8924910f20142c88e13110e37b47b187690c8650dc7544ded8b22287459793e9151a29645938ce91fa61db43b589db13b2277c66e885d0b9e437425292c493f71644246837d108a4c2407d8e13108627ec5918b211c86253c4ec90491bda323a4fdc5ff0ff601741c1848d261203ec422837d0666210c44388050b22384c18089fb1c86204c4ec89cd12e637746c080c9287207743588bcf1c8e50725e7cd870dae36b24fdc591143a2cbc9f48a59164e50ec7e9838513b6276466e89892092173c3a580b3094a070c1754887900a16447098301110e3d8c3b487730eea190c50a8a851c8637cc8a6894f12ca2f8c92485ce910f164450e8b2f27d22a34593943b20b220ac7e9876d0ed6276c4ec89df19ba262442e90490b9e437405984a510e6354c4438921038635e2402c5911c262c6c58c954b286e36b21cbc2e510a103ee3fd805d091a08c442180fa84630bbc34f826b24564f243dc8019029e0ebc402926481f7543c246884526121fec02e82ef2ba2041c72e815101f6291c134861d0a364a3a07dc7fb00ba12341779309108a543c0838e5d02a20df439a880f0d3a03ec9838427002e515cade95c90756347401985890c6e3d9c1d987ed25da08c4a648de0846319ec1928231018e13e40768591203e253c7218b212c262c6207dc7fb00ba12341779309108a543c0838e5d02a203ea083c69d108a1fec02e82ef1f46041c2089348820f041c983837d0d3a0bbc00b94570a4227ec9f593ad006602ec3b08397188d27ee083801702a2148430e856d260e1cd41be869d05de27ec378832b0eaa02ec3f68223179d27ee083801702a2148430e856d28ae4c1c39a82ef064a00cc06393b70fda0e5c11189fa820f104c0838c469f4733ac4c98089010e3e8aa87c48d0ff639d402e4cdb8b22336a976caf715622bd47198ce881f7036407d80c6a4571eec13493c89cbb28cc67589930112021c72e4d5998a60064a0d92ec8eaf0bbc1ed875724563cdc0228089010e010c6ac4a2987b628a2a64c0d9022e031a3abcb83103a1e2c3ab50b7a16e)) (q (ReplayFast.packedGroup 6 0x19644728b970dd6130c2364a47829a3db2062c0c50f8e1a5c5239679275e4fe43f384c5246559e606287c70d2e29dca1e56738f8e1a5cb398523098a290c15e87e10ebd59ce34b8a36818b291cb39871f018a1a3c3fc87bd107a59ec37d83512cfd03163de80c52cf159fe41e96672cfe1a648ac567f907a107cb3382c3098a1c02062d6730e3e59ec523872d018959ee04796688e5b20f4b3d841b042e4bdc2b78700818b59cc41e871f148e4b2430e872d033e0314b3d967d86ea3402b3dc41f2cce5992a46d48d100159e6b398a470c2a43943ad956b8f7a20f243ed67910fa021aa46d56b0e1a5232b3cc6990d36021ab3bc615012202346e2845cace71ef432f865d0e3e599497b4fdb936e26fc61c885d27aa27947dc8a1d14b22c0c3398671107606b42c18fdaaccb1f4c10a86fb2cca1c02b2ecc3911da2d64b0ecdf715a550f632e865f013d291e38f8a4696ab1a645aa801a9a5b105c6968088863b0bec18e54239b3643c295fcee32cb9291e523942921ca508c32e865f1c6650f43de962d25ee28ac916808902a24afaa14c68f090638dcb3b87f8a8472394a4990e52851291e52388e50f7a20f420c92f704e2508c30a8b932ce5508e97b92f128460a6e04581510c3a15a416a87ed05365872138c69904e159de17e964eace7589434d953a948f197432f8a470f7a4bdc41c85d92ce559d62c787ecace7170c06d80890d3229dab38cb25162e1da459545d9a5e2187c307825b05a2163c2ec83acacdf085494e4f7d9b62425c1e58f7cacdb4b242938f6d00d638d2a14c69904e250a2b35c1ad086d0f5e177940d07ae0a341d75669907a067c7b6861d08b228aab33c7d12c29599634c84c4abd70b641e589e89cb338f4a998e592bd5598e17a8e1cacc3197432f801aacbf0f2caf0565d9b36354a90dc65d0f9a1484281861d0d3a486a977c017003601020b9c1b102e64bbab2dcd5303c6366ab2cd46125713646a20841f010236425f7c0db0b812cee2fc927701ce0dfc5f785f906fe2cec115880eacaf4394b2b8760857f467c15f5657a1ca0c0c3b256558e364692920d64b2c4a18723e5c7cb2481557e10b83772a8b361477455298a4638f2a43c7cb0ec94f2e30e861502e2521a886c14f0832197c04691e105de185c5d88e3922194c5642181d2a34b1ef497b50a786fe1c82523c69b05f60064a0d87d32a51264e3e98089096a28aa3cbc7970361239620b92a2897f1a6c108962084e31f4425f86f883a703ec13888e50d321a6c34b81d3029e069c79341d383a603ec38d88e50fee09c44c986571709264e33685750af255d22ecc0330fd9074e42280fb0e36239434b869b0d321fdc138863703a6054485380910f82291c71588870bb21c0404090908bb317742ec80c70646203a443c3911eb6557a0e9c68f0d361a640e993991326255c44389a6a19b238445c4b8397063d6a853c42723c1424615e8ca89e4f023404382fd23c138ce66280189b6738cc41548e584e203ec38d88452c96239401082fb198a00640a781a71e7a3c3c73a8f5b072236ca472c0fb04e21c6cb2588450c6e39d484887b51d7233d437d8497279608040a490cd0cb62394b278523214e1d747ad87671e7a0bd48d28b05207a2aac59785cf1e4e2d628d2d1a513b627644708cdd1872458c4099314a34b469461c8ce5249146964a78ce522c72acc3ed85cea19b456486692f6a12303ec38d8e75108a09c4848808d029e2394b27916308b2429c71c8f5b04de46928b1c0fb04e242440a781a70cb620d4422871b1cea592c31b86f90dfe55143cf82010c3640248b184931056276c4ec88e1187249249849315a4fa2aa2848c71b2c96456498a964f002e424465453158e36592c00f9314ac9715d42bc86f8a62b19b49b9962c91cb06940d388e4a3c347841d850cd8f9609a43b28ca90a46011a848c2bd05821bea71dc3fd080228c403f4cf584c61e0c3af427181f61c6c42282710d361a5c022815117260adc30e8e390122144cb254045ac86011215bc1511c762e4a138c0fb0e360adc1388cc519ea023c98a962099eb03ec38d827105f6211415b8cf522b13d66777861703ea18d40bd940c97633d6c30b439180d63d62138c0fb0e3609c43df96250df2187425f921a84e3211415b80fb0e3645640d18413029e42441f78e7519ea517c30e82d705fa140404384590df230ac3cf839122c609c4249caab16522c6c33f90cc84e320b45d8827113b627642c888cf235e124a8b1c71b0fae1b1a848c84501f61c6c8b180fb21224562b25c63504de05f43785575842e1c023e4c5210f922eda72cc5730ade370a12fc25f075d38ee71d8e5899eb39d467a5091829e42428acd62d01022eb437d509181f639d430b861d1eb614fc29186352c9e05ec17e8e2b22b1275e3a4957510590ade07d871b108a57244eb964317ce508c15b49d7908a572407d871b008a275c3df96210df212fc108808a9e1b2ba46748ab098d34fa45818abf1e1a173a022c6990d361a3c0e98993008a008c02389a712ae190c848870093af211407d871b056e008417d8cc50032053c8aa83ab0762074437f84c513ae05f430b49d798d20fb215bc8452b9203ec38d89d72c9e592caa28459285218743e081490df618d415b854d0a8a1fb2b27c045008e1bfab25c6150c2e053cb168a6f88b2) (ReplayFast.packedGroup 6 0x425c6d88a0f166a1c2cab241eb9086210490181cd0c2a251c30b814f2a6605245c980c501aa378499d8d5d07463dcc289953b00de0b540f58f7c9fb71c1c3858adc9efb170c2dd87f903aa046c11e4f7380323df26f0c7c31ee600642d18db112f656144b64d5d839a20f25b7c80107e22dba5cecc4100de209414b86c8928f073430a80911b8a023422e88198f8a105c41e45d985a259d20e6c65d039a187c2c792f10c46210442180c50cb2197c06a8947210a2b8c5808b2516562c7c3e282d10bb2128434287ed15a20eec41c8767194e0a4440c8b17059227343848060928f031442180d50cba073430f858f25e209d431188410cb218dc4a3829f0f8a0b442ec87ed107200cc653829105320b247ed87fd10020d8c109948d01ce0cc24a3c65f0cba196431b9661017e4d4c00b9649003236c438584a112da23dc01b893d0ffa26d44df8c7121e6217487887a30f4a20ec43d45d98cba1f1420b85d8839b0734420865f0cba196431b80c5108603544a3908516562b4414f83bb173a25649dc8483091604ac2c78d5d0ece329c0a389a1215654825cecb1f16022b8c58b84650e12480c2309536928f031442180d5039a21044a3895d27c64ee4241848b0cbe197432c8637173a02fc9a980172c92006470892b925de36c40b58ee509421c2c4b688f7006e24f408f83bb0ffa1a141b189b7137a26d46358b9b19b243cc3728d330f461e94957859d19012e7632e858f0cb218dc6ae8767194e1b140a38089173a05bc178832e973b0a7c5ce84dd10020d8c10682d3047535763e287ed05a201bc0a395ff1d9202225cecb21143a2a345818ae5164e2b4c55484a10e161a1466189b7137a26d44e08b9b21e6218c45b86e492bb480c2e194a501ca036caf886930d2a255492b895c928f073442086590cbe197431b80c5128e0a7cb3080bf002e006495c8db10b46369c4b683bb1ef5251e4a3846127c64ee40958b9d1aba37845898afb15ba2c5456584a10e160eec3fe89b7136a30e44768cd921e6467c699873f0fe60e4a6f0ce131bc22c7450a8a51150a2bfc5708acf1b4e1c1c25089b7137a26d46ea8c791a1a2dac66c90f303ba135c86f855928da4adca4c4de18ed237847d3cda71dd72e8497a4de195be2b341dd870d2a3935767098b21151a2c646d38707137a26d46ea8b9b19b20774a368de0973b384c5ce906900523bac58e8a8515fe2b845678b15154a369c38384a106d626dc4de89b513823b4c68690f310c635742ac84d69dd73e9c5898afb15ba2a8456584a10e160dac6619173136e26d447690f30e7e52b24a3ce130b4a480c5ce8eeb066641a40149337163a294457f8ae1159e2c5455284a1128e0b6c69a533780523e9c5898a7d15f62b745508acb27fe3b941b58cc3015245cc6358c7101ea1dc444990f0a0d343dc7d38b1d159e2a943839068a1ef2c4c56e8aa115961c2c834c2db06d655927d3c76909ba369c3fe870d15bd3bae9018cb196623146a858800973b384c5908a1d151a2c0c5728b2716322b4c554870b0942369c1b589b7136a270476990f310c622de3d18d5c839b210432f865d0cb218dc0628843039a421414f8417116e197c421865d039a421406280d51c6e25648048483250e02224acc5c301ca036c65392e90d8d22de5958b2516022b8c58b967108ca2b8c58f8709160212843428a8914320bbc901958508c2253c4bd8fa721be175437287a301da08045ce83611579119658f8b170e1259c42508b250d0a2cac5448a5514322a9c98c8b592a6e27344e3846512e633746fd90f30d4e34cc2ea86e50f4606d42ce88b6839b210432c865f0cba18dc0628c5120124ee49438149039a120c2458e37127a01bc044896d0046258447b803712b2269c13a88a90e1612847728b3901e626d463890f321e21e8c77541cd818a210c06a8cb105de1fe40e6922d06061f142a193369963052432f865d20d21054658506988c2031442180d51082196432f865d0c6e2cc440089b7137a26d44df8c7918722e6c66c885d1ee63ee46f090690b1e01bc247966105a21fb43b38d7525ea50926bacd75163941a6230847f07223eb44ab896d12c21c345fa4c51818a210c06a88410cbe19749018c511c6e170c2dd80c901ca047406d8ca70d8e1b3c3fb86932bfe51a44d3896112b2257451d88a9166a1c2c16c95649ee71f147b985a30e0e02fa6f0ce13164228745818ae5164e2c6455f84a10e163b9466690df20d2325a628c8432406031406a88410cbe19742e185bb270a039408e811b18a237842c7806f05aa58f416a824305321fb26f0c06d072237847d6c2fb00320994a0d83a88a070dec93044e595460f04590446d88363eb20e6c65f0cba598400c86a0818b031432c846d275e13949fc90f70a061c4c5df85b3039943de062846d0d2e1f9c32c93af09ca4fe43e3949321ee188c978861f1e72163c3af828b0e3e1fb287bc75b275d140e9d7869716c2185c3ad819f0d824562272c7c70d2e19644728503172e1baa236c0c50cb211b434787bd0e263bdc5f3967b22b111b606286590f7a11b438f967a88db031432c846d0f7a3bdcb3c84e50c3e3964b4086992c863db405e92229cb3196404884c32cce43dc72c56819dee020431186590e0613047b68ea30ff159e623680c50f7a3bdc32c861521ca1d6a236c0c50f7a))) (q (q (ReplayFast.packedGroup 6 0x480c35388a697eb188c978861f0c1a3ce42c7895d8ec20a2c3f648a7899626ec06a895d114e3f6c3fe8bf515ca592426e8767128f57a44a34bf581aa25744538fdb0ffa26f46869129137e21744da8cd9136e31ec61c84cb13764a5c26e87672bd2251c95c801726a6425c2d1947b078a3fa447b80371a660f44b2d49479ba60222458c2b50fd9229e551925715991a9e6298d59002e592405f9353212e36c4507893d11ee00dc38584a119860dac1e589b7137a26d46388c7b173633641888d330fde39243728287036a508a222c0e7282a216ca0281fb091d09ce1b8835a83d71c2c3fe89b519b226f45cd8d0d09423b9486f8d3309ae43cc05a80f30fde156466941cd87f62d4a057c273039a031481482730b8e210c0f58841018a2c7c5928ae3039a16942ff80d50d4e4bc430f8f7d21ee2c5cb388709015e0bbc8b987f8815f2af45958b1f0d0a295450c8aa72632339c4e6943112e6235c16c95e106223a345fa80af08891a9e06293bc84e7031442181eb1082035445382730d4e188c97882751162329ca4881fd0d9e1fdc9f1885a91630c045958ae3163e2c045928a8914aa2c5c4588f4915791a9e0e68615240659dc9f190e51b8a023ca5c94d7083d09ce42181eb114e2b44062884101aa2c045928b2b163e1a145718a8914aa28640e68aa707ce0b6c7d7862325e23d54b268947139a27442cd859d025625cc6fd885d0c3a20ec3538b17194e07cc16a81f90d9e0a746e2809104e51a9e38486a7092a078c3d287a316a13ebe42181eb114e210459580c516022c9458f868515c6073430b812b128d297e16a87ec928f2b4455382db07762a2452a8a191eaa59344e389d10b3616745f4885d295a515441d824f04a221347d748a783d6210c062884101aa2c045958b1f164a2b8c5448a55039a229c31192f10c3e09d47be8abd128e0c044588b17292254fc97448b189421c246b589cd13a225cc6fd885d0d4e125464b883b0f4a1e8c90e88b1169d251e5928b2b0d0a2a2450c8aa72632339c16c95e1139a233c05788d711c237ec2cd8355241e07744a38b171f0e2ef483492e8928f12843848495192e1e8c5a948a7870607ac42180c5108203545808b2516562c7c3428ae3151229540e686150c2e2e4c2808149029e251c4ac9203162e59c455388190e122d6484295f5139a273c2a887c32a7623846fd898d267606cc666874d157a1e94129920f201d07ae52f80c5039a40a452f88a705de1fe40f5861f25e20734062884301aa43dc8b9d22d2739229e52f81cd018a229c814c5ed2aad229e42181eb14be187c97881cd018a03547be88a7205243de7c38e3720d2564434984832bcd229e0e681eb25e203143108a5f1efa2c845728b2715521c2c1b58803137a26d45cd8b6b21ee229c0fc8b189efb10547be48a795520dac57280c516421c2c40189b516d626f45cd89b718f631e43428a8d143a171c13a85a50bfe2afc16c90f703ba0c5400a8dc725fe24b405788a6a1ef2afc0628b2115ca1c2c554884301aa43dc1f7927910d543de0628b210d0a3bdc3cf87df0dc2502c24b82010bce177c08c823a9aeb1f5c77b4a5f9aea03140e68a5f2b4e07ac31092f121ee45cc4e68c711e92468a957c2d503ee090a8d1c80106c61ff496e87f729223f6c8bfcb39157145ce30f92f10c46279440b949103fa1a5434983b31c32576287bc0c503d6188452f8d7516422b9459386850e162c0c2508ad3151a28743fe89b7137a2e6c66686e50f464abc7a48abe9aeb07ac3108a5f018a22de45b9503139a31c43fe880121de1c2cb0048b7964228745468b0315ca2c9c5548ad30d0a1c2c66184a1136e26f44e08b9b10c6387c37287a5116d297e0f5861f25e2297c2dc8d75200b07dca064d7583d6297c42186210c3e4bc40e680c501aa35d41f78415166221b44008f87090626dc4da81f318722dac802917f20d3054415b95f70c3a15a43f6828b052a1bc2802cabf1552269c45c82fd02a203b40414d75818a210c06a81cd2b923df4598886d10023e1c24189b7187207cc8d14a5f83d6188430f92f114be10546ba92652009397658e8d6b162535d6062884301aa07344368f871cb921b6598886d1001297e062884301aa0734ae48f7d1aea039c52f4f7d86660bd499d91550f8a1f0c0a788a89aeb2cc47be880090db35d44369029966220049e489b690db384c4da8b6b136e2cc45908a1d151a2c0c5728b27157e2aa458c87a3241e128416c886d1da53df64db8c39107a1e7c6ba95e71c6e1a4c8d14d75937a2e6c4db8c39175e35d4ac18aff15c2125458a4baf96422c0c5728b271fb6387a0f5c1cd018a4ef442181eb175e073430a90e51b8a15a429e84552916031406a861729725104a6d90ab0ff254ec18181470fda0b540374de1ac3a2aa25e5d19f1c2a2f2a6aecabf15522b4c1f88d5c975f07ac0e6875b175d3576b0e902919852ebe42188412406031406a81eb12ba073430a850108ba170c2dd80c9023a4a5c87b8baf1662313640089b7187227925d7ce1326f220f4100879f175e369c3838c4c83d7031442180d5039a185c30a814903d6251e87294532a62329c0f9c69503e61b220f5c1cd0c2a251c30b814f2a6605245c980c510860354420920303d6329c2e185bb2be21b3c064811d0fee519cafd869528d2568c1ae80bf2c92) (ReplayFast.packedGroup 6 0x13a42e0812701920d8c7758ebf154e2cacb3889e89dd72a848f88b189d7f3b4c58e8b210ed23924590421b8b7a2d0410d80889c3347b40244dd38836367e169952a9b3b013493944d780de135c0a949c58cbe197434f80190f9e2712696ceeb0ff932e601992e6982313749c3801697df17dc5f74bf5811e148471e4bcba86249c252fc41b2715270e2b784591ed925a60fa925092c31b3438281dd1821251e20a966292371a3c3fc49199312584a46cd2651f5922d61778e1c914f183c9788ebf1a591e3606285bc8f1314cc338475b95a6332c55445d9964e19fc58c45bd896a117a22ec48523d9031634c869b011102be2fb85bc809302bc3db80c50f1a569c4a3804883d7229c3644049815e07ac3db80c52b4e012404789590c464bc430f8f390f1101264218049015e07ac4208b2b0f6e1e3456880c52b4e117431192f10c3e3ce42ec85210eb61d845538245242a0fbc88345d98bb2421222ec0af03d61e3422e4295a70e4212049ccf5116901260f580af018a210c3db80d50f1a012414a80930d221df472790bd29221e1c364875f063655849968238852b023c4ac862325e2187c79c90210b1e1fb4145829505262de470c8086812701243c680af0f6e07ac22e862325e23ce4049875ba042024429093cb01161d847b580e10472246a049c78d1086031406a891911b227342d18f4b017d01263c680c51086035405787b703d6251c0248ef727f21d6c263809303462fca3adc7b716c2148431192f125963ce42b5895c812702bc0f587b71dee03143ad809292b31af430a86170a36050c79c9088809302bc3db80c5108603543c68049128f1a443be8e4f0a8e1b243af88a78fda0b4c11c404980921e344538fdb2bc924663c680c51086035405781eb10821edc22e862325e23ce48108f1d11b302bc3db81eb0eb620f222ec6bd292611723add3f90572524c3ad86230c3e3ce4b3a48a780921e340628adf15462b34589870d0ffa42544db404990822c0c453804891631df4b2886c8914f031442180d51162023c05781eb0f6e229a458c0af03d61edc0cf883c914f1874ab090990f06297a024c843015e21040628b2115ca1c2c3fe89bf10ba26d45b589bd173634344db8c7b0f1a2b4c06a804916321a443be8e4f0a8e4ce46d8404990822b94250870b14b22a3439d8827092a325c10082b1009236c42a887b1134620ec03f404995ca1c2c52c8a8d143a2aa46af81dd05a608f411d804906ea367484e92b7157d1e36062884301aa02bc0f587b7116a137403687830f13163c52f46a783fa1e2226ec7cd0a422edc90d44d78c421e34a9344cb8d0e562a222c7f3071d07ae42180af0cba1edc06280d503d63aec58f86a71dfe2b444208b2b17ea196432f8637088a480c23084dd0bfa57a44d084cb0d2239aa265d0e5091e1d842a188b0888b035458f86a715c62c042508ad109962a9c26b84448d4f2b8c3848b1705a61a443be85470fd9135e2308ad1154e0b6c58f8ae301aa13742fe86a711b225a44e78f4909ae19dc48c88a70d222f2c21687e8914f123c2a193388d4f34347aa44dd8ece1df4a108b17172219f4357444585b62b8c58084a11512295450c89bb12b22c5c33e87091a6a251c3b3844528422e446cf44458ece3ce4a10815b17221ac40f2965a83d7031405788430cb2197406a88a708c2137432f86370d4e32e427287fd137a111468680172c92017c00c8e1126a644a447b81eb247e0bb441c836089cb589c7ed4445938626dc61c80af0c6e196432e865f1086031442088a708c2137465c8dd30d4e1edc06a8bf509ca2b0c8cf87672bd211144b049c39086196431b89bf10ba3ee44db8c3918f202bc32e865f018a2104453846109ba32e46e986a70f6e03545fa84e51386467c97a89f9158e2b2c0f586911d322ab26e9ca1d151a2b945818db10e16128477281eb0ffa03b455f89bd2c320bb420d8b9b16320d841008c969973137405780c515be32e43fe870d24be2c4a65cc841018a2c8405788430cba1edc06a8bf5114e11842728acd0cbe02fc35384dd136e30e48cf89c38ece57a4044844585e61112353c0c5015e210c32c88410cba1edc06a8bf5114e118427284dd0996148c2fe89c30c361d9c0958a3305da1a9c7ed87fd136e31e497a8b1915964e5c55b46a796422b349cb8ab889cb197c32e86590c6e314c6ac94572cc2592405f9353127a23dc0f588a889bb229c23080af0cba1edc062884301aa2fd442086590996197c31b86a71ba6139465c84dd00323ebe84b8cc3136e30e478e44dd89ba2a6466189b718724f5226ec70b0ffa26f468691291382218c4df885d136e31ec61c84dd053e3fa47d78a0514822b1c54e83c51abe0dac143901d10e22d3c2c0849f09ad3ebe3b3870b0ffa26f468684a11eab135c7a4c57d267132e650e8a8d14b22b945818db115a62aa40f5870b09423b9414f8cc306d60ed416d9115137a31ac0548d0d09ae160464044e58bfe28445268a8115be2bf45518b21159a139405f8cd319861d9c4db89b5137e31c477195e918f623b466c885d0112357c86f8fe9014e0a1c6a9889d19722dea6e9c5fd13861d9c6698fdb0ffa26dc26e8c7925ea2c62669caa31642137466146a78cbe197432c863718a6598435348a7815e19743db80c5108603545fa88410cb2132c32f86371376)) (q (ReplayFast.packedGroup 6 0x397c06d8e8a84bb0304421804904b20314041816b012621043db92f10c463ce411590211f5e4212115c58b0a4225720cbc6970149024e97887b70c463ce4810884109ba024c9c382630fee017c97787610c220ebc16a9469047905ae024905501822d8404180c50f6e256484b88411b62210c84286170256330c4db88ed02d64ae46038cbe82d703045b08843010603143db8959210a21046d8909706d60f2c7ab86bd0032283c7088cc3136e31ec18980c90092185c0a494be810703144218049018256ec3db8841011a314ca4f816b0c464bc479c81b10456578c2e4825d05a257a43fb8611011220f41f78f2907ce0a740ee85f701b6020c7a280ed06c60a2c4008aa715a2065c595428b9d8226dc4da8c3916d60d0c55f8a951b2a2ab20b5c049018a030435e808d02d507ce0468091275e1a5c8ac40c58cbe197402480c503e6384400c92ef01ce17dc0b9812083e707cc06040c5818203140f9c1f325e218342e440c58092031423d848908c2210c420865f0cba196431b825901821edc75d909725ee005c6d8801926a602fc2d18a0f0dfa23dc01b893d198619f46968dd5136e31c43b9877503c64afc496422b9e72535210cc7e5056a1d7a0f9c049018a11ec32f80c102d7493c9d88fed0111031632f865d1086012412c80c10f6e031470c862325e227143068f390b921d8402f92ef04720a2c11e40c58cbe1974421804904b203044208c531ab23044b3092ef008e1e32060c0c1018a210c024825903e6188c978861f0432122423d85b9200a05ac1768e99197256fc11587bd29161f0c35092c9281e4292115c049293e20f43f6945f0b1636e20b5c0c5018207cc978861f009208642dc90050456522c3e287c30c3a05ac794422b818a03040f992f10c3e08642dc90052c2a031406081f325e2187c02482190b72401442182590456517c41e422b88f659b47b685b90c3e4bc431181b11d4636e47a08cb905a213bc3f64219809255cc06041f38182415402440c180920304062821927c607cca4587c50f861874964816b1d1507ce06081f30b66188c10c93e3009211ec062883d28be06c4115804d288908aea20966d297d086602480c108f61224062884110860864a4587c50f86185430e82b725e2053c7be8f728433012406084851086031412c81f30c464bc42dc88b5297e4cec42080490432105c708927f278a043c17e8cb520d1086699d95c91dee043a0f9c0c50092030442182590c2a37142b7858b0bee013427e4153842e4be2060ce190c3e4bc4311822b018a210c02482590182329c0f995e717de1a4caec40c1809217dc70c861f0c4608ac06080c5108609640a98ff710a636e420e883d0f7a1f746ce4153809217dc421825902a601343ee84fe82a701242fb8e190c3e188c11580c1018a210c12c8153011e59ec14c804d043213de0cf84cd9386187210cce1925e2210c420822b05aa0304062804904b23bdc266802108b21704110861d01920904095821906c631346ae4153809217dc6dc815317de38f2115c0c50456210c02482591f0e47b4aa886ce89eb09bc35d422b818a210c02482590bee13dc115814f116a18744e187dd09e913de15b815102a61872115c0c50092210c12c80c10bee08ac9788f7d108213da45ac419107913de2fb84f710a7162c02684fe89ef006c7b9422b8c2a185c5c9814f2a66054c00c8527008e4bbc2c684f682a7162caad40c1818a0124048808d1c32188c1158153003e03047b69177297d054e421804904b2386404680c5045638f4311815313860a662fb91308457031440c4219954e2cacb388abd286257aa062c0c50432038417988431082012411584890cba197c00b87c50c6e096482a92f1116a0b4465c92dd0fda0d8c4a342198432188c062801d0cba197c00b801f25e208ac2dc804909121f14421825905321a8489194be85330b4410a82cf0e020a6427087ec859f0854148c04d0479096638e80d48433197432f80c5002e012411584852772051c03782d10432122480487c52a2a13b4148883905920854429422b818a2fbc0244219803e21040a8928705fa105c1d583910a4d031632f865d108201244218e1d08c2122423d80c51d76017c6d8801917ae168c023870717ca02fa062c0491c3a121423d80c50cbe197432c87c501120bc446c93e3059e188c97882d104b232e410c822b0fda45bc51784ef1e810b3e32e865f0092121423d808911b20bc49dc81ed059d38966d39585136d387606295730091251e2be8e1d10022cac3388e2513c922d620b88b4818b197c32e88410092210c06284610912251c75d8db117ae168c3828707234a02fa4a3c049018a11ec32c87c50112251c31192f10b720b4412c821922de3afa10cc41b04320b22775c41b04320bdc1b04947818a012423d8089201217dc4a395149d7f28bc745c04d1e81251e3e2865d1082105c132820d2a69031632f865d00920314b3089469c3b3f844df494780324bbc02387370f1b17dc27d40c58092031439495ff043717dc83740c58092386430680c51086035432c86230cba45bc3c680c50436229e1ba804d2afd086e2fb804d09f63d9c6f48e8a818b031410d478d9c324bc4168860d0c1e1f1432c88410092210c20b894704b638744538a2f075a0b243fb82d70f1a117c1d980330402035424b87ed09ce) (q (ReplayFast.packedGroup 6 0x71432c804903c2017406280d50c6e17fc4208165060205ac133880105160da423282b50d0a40d4567446590020da415a8cf7114e2ab215ac8a7157d0a2e1b488a71571099e18089b7136a26fc2d98c3919b22174aac901f1f72099c5678b27206a33da133c4a7180a312401f8c390b220a7c342892d04ce378c40b878921ba20ec70b426785ae03b48ad841b04e505ae5008a71147a2bc4a048aef158a2bd40b58b39114e2ac20b5c3bb136e26d46388c3911da3364771919f0ee21dbc6a98267125a173c17482e702d5099e44e87f30b3a366c12894d882cb012442081c50cb2078402e80c501aa18dc0b2859108ca08364db89b5187255641068acf2c2e2a92106c6852a061d6a0f0c0c5099e19640e280d500920a7c31b884103c229545448b2516022c7c5798b2b0d0a16441068aa70b922c5c6b589cd13a2377466e885d1f36431c338883b094e3c0a106cb1f16022a2450c8ce7139a274466e901910ba099c86341e1908203140e280d50cb2078457e8aff1606353c54e85c91c4a2bea0f0c0491082105c06284cf0cb2071406a865f0c6e0ad417785b50b920784400836305a60a2c087804d1aa24abc12182bd041a51241d4806b064a45c20f0c2ef0c461644709829f136e26d44df8c79180a30e466c885d1892431c80f90fb1f72078472e84a70d722c5486e87072b1a45acae646b998723014ac28ea51bc6205c41d8789079a57520f0c0ed1c260a7c5938b21163243743838d8b03c2297c55f41e18e0e129c07880f3169e320c438876d03c1188e5788aef15ea389457645c98b6a197c32e95ff1dde524446c9448856b03140e280d5056a119640088a716610ad60248637038a21040b28591018a133c14f89b7136a26fc6028cd910ba431c80f90fb1f72378c33886730f1215542c2818316c9099e16f82dd1076320a0b2ca0114e228f4578940915de2a6c57a83cb06d6330c72489b7136a31c43b8876f18f6336477188571aa6223c0b288ad0b9e0b7c16e816b894a2dea0b2c7f30b3a413a062c1c500921964420816500ba031457e8ad928b61c2c6de40c58bfe012431b8659038a0314420816500ba05ac1808591039a20043fe82670e162b845618ae50d0a33da133c30116422b3467b83690cf63a6455c41cd936e26d461c8cd927aa34ccaac416b940229c45748af115de2b1456b8af507761c2c77284a10ffa26dc4da8c71187223b466c90f31dc62054a68873f0ee21fcc1c9910b21e1059642081c50cb20a7c31b816b039a286452a8b01163e2b8c59593f7129e337461c8967102e20ec1e68164839b21040e28659053e18dc0e68afd140a290456c8b030e161ff44db89bf1872217440b8673079a06ac0b241cd82d6031417784170092210432c81c501aa197431b8591039a099c400836324c60ad465483a9076257fc04492650c1e151c3c884812c110ad615e82b51801099e2c889b7136a26fc6028c3919b2217435c90c7294e378c40986711b021e247fc877104cd07360e687fd08af3f6c1f3cadf05931c3458941cd936e26d461c8cd90d72529c6b58e4082d7105c02488410cb2071431b8af3140229c45748af128122bbc56b8af50e163b9425087fd01da26dc4de89b52b0a2e6c5b58cd921e62bb437294d121be1e8c0e6816b1561031632c81c50092031402e8841116d03160e286590c6e012420b80c510820b245808b1f15c62cac98c95488593210432c82c9153a11946f542c9859220041458b308593197416484570092210431b8659038a105c06280d5136e26d466c83e688af115caff4465953a351458143e78cb218dc2c88063294d0b264208659038a0a7c31b82c91602119457142c99082071432c886d0517084c98840c595e628045388ae915e250245778ad715361c2c77284a1198603b44de89b517362dac66c90f30dca34cc86f87a30402073406241c5838a1a3c53b41c58092196431b82c910820f9c2678259198a264c17985b50b92071457d8591051507162e48301038a2c945808b2b15a219fc67b41c58f8a07122d9c9b7136a30e466c90c728b507160498497038a188c57f8ac715662c0c1b485b28c47431c4a78903187226fc4f2861190020da455f45c995e62b1457a83bb09ba0d8c1b49345156116d63e2841702a232a463182b524ca16343f680330a824a1a2d9c3bb1e8d13be5718b2b2ce211c45a58b2489bb2bcc5788aed1e8e2bd2164c3e704b20b22167c84116310b261698215059e1f144d688390591115e00f804902a20bf442088871c550f9e32c865d0e3e5992168c59111c233744678341218e19ec68341cd8b3a1fcc1b481cd261507860f08dc685171f4c56e8acb042a024c37d84970cf634d41708ab708364d5212ec2f514bd05ae17a816b0ff108ae43891c30ce105aeaff909106c103164b88ab0818319fc66540938e4a4602041c457092101260b592f101821edc3118f392042578c06280492b76024c041808721120bcc07080c7034620f2041c25d0126012406087b7108609640b592f10c463ce41159021010621048428db125de4ae462289cd18e220041b192ae84bb024c02480c10f6e210c12c816b25e2188c79c822b2042578c04195bb10824e1c608900525de011c2dc85b509f5024e0b592f101821edc3118f392042578c04180c51086012412c809304ba021c41e8199083a) (ReplayFast.packedGroup 6 0x23404884e497df26fc42e89b516d626dc4c48c3913f228d45348ad3159e2ab475288130d0a0da48f987670ede1dc43f6885710ee354c2be8899118a19e433881ab10f603dc3d1855d2b0e0d1a5f2c75b14be03140488be5011a26dc4da8c3916d62794272cabf05c20da41a180ed17e6178427285f1098d2f965698aad17af47f44f24ba5940229c457a8ac515e22ac41dd8b3905c20da44db89b52b3639244768b6b0ede1dc41c7947706852d9602480c503c2251c42089c50f8a3bdc15c82c307de527c048808d0b6a59b47b68bf3025645dc25d929d09ba2d943828cc522b24dcc3fb8147174a27346388801291a0d8ca0a934104752e964f293d50e1a2c625b2cb4b0ffa26dc4da89c1187223b45b5886313ca4f5452c8abf163258742ec82e106d20e2c4ba892d246e06d48cd4b4b95a62b3c5618acb0e1a55da4e2c7c5293e1f724a8c1f7065d206604695290111139600f84e4878712cc74441e1818a01242e381e10786206402e465d83ea51222e4cb2b164a1a142c88a8914aa286458b96711ad63a544e682e505c633744fd888710fe320c4a843c383c2012442080c50bfe251cad383c3138a1f14a4f875b0cba172448a8a2f8ffa2004385836316622ce4557878d809a381a2e4c7c5293e1d6c2e3829f13f228d45348aad0b922ce43208645136e21fc6028de308c21e3485e8ace8f1b2ce44db8c051bc6164434281cd230a43e232ec5910b8e0a7c5468a1d14b22b4c55f82e106d20fc440089b7136a270460288ed16d633644318ecd0686221c8e0820501e2320c3c6864110f621d432e88a31aa61f2e847838a857f07ec15f43c383c203144a395a70b8e0124420829f104e17fc51787c5293e2d0439d83c30eb61f2c279c4f30e0e217e5658979156d13ce3fe89b7187213cc3fe89b7180a378c235847308e236042c889b519b243ec3228641189226fc42e8b6b137a2e6c61c8c4522d629a4556905310b221fc1b480cb125203be64f80ef20611f2e5468a1d14b22b4c58c8abf0c821914383885f0f952d0642986b914bf369c4008369156d28be0628947009221044e2caf5158a1f14a4f89ad956225e61dd8978932745dc30b4947818a20620e6cb39137e21744db8c39180a0da40e693050c82191417282e3169e213440b8ea508ce0f3482946b98d72251a4b8cd8b194242e4438495d8ffa26dc6028c49237e354c14482851b8d251e72e8b2091b31f1441e48b7977a07e4037486d95622ce44db8c3910da140c54d48878c8a4742436c3cb16b238545b841e1809221042e3808d0122031495188e50fa6106c16182b90b6a0784443885310da2bcc5688b25162e2cac55e96710b2219fc7ce4887a5460b0c048869703e62d04b39486d8ffa200438283631aa259fa429c9b7136a30e44f285d922b5137657a8ac515620eec1b48b3905c213744db86970fd103be322867d0b22173407886e516a611ac07747e585da0dc41ac47cb86d2201c4de89b517362dac66392b68cbf073c0ff438b876e10d413b838a8cbb21d44478801136e31ec60280591a62410406881b51abd19661db88708b6b007c34c84e50e0516ce33f8d3489cb116471e41e18d1e4c7a062c0490cba197c06281e12caa03ea15ac7150d1e58b20f0c65f0cba031400c9661002e24f447b80370cb24d4c02495950c6e3aec0f080bf108236c415a88a9257208ae81a822b19ed0ad602482b52b29119617187891f650ad605f8019002e011c0208b39136e26d44df8c0519b221746f193f70ce21184b24857d01aa13e2115c2db23ee330c1b583b5136e26d44df89c118d6301463d8cd910ba218c189901f218e03342538c8101ea0fcc44a8d710455099e607909683c3031475d80490cba197caca80192cc2005c023805f148621046d88be50f7a5924a1e92f70e0a1a3c2d1847117ad07362c883691a9e2ce469889b7136a26fc6388c051872336442e8ee31bc6205c83d867101a214cc1e68fba838b00ec64040c5818a071402480fb0d2e1c8c3e541c5809219640e288410c6e0314629805d01aa17fc1e1841b039a2c0c6a78266839b012432c81c5108218dc0628c5300ba03542da85ff0786106c199829f0fca07840e687fd10021c2c1b582b509ca2a6215ac2b5206a11920e6c0490c6e196414f80c518a6071402e884101aa17fc1e183330b6a106c3f281e10b2226dc0e68c39188a0ccc15a41e183c2369c6618acb2c4e2a5a0f0ca69146a26dc4da89bf0b66301466c885d094e360480f883b03c11f965908d4f26922a8a2dac5ff009218dc32c80c518a601741e18aef0b6a1c2c4538ad68b6b01240628c53158a2e9457a43c38e760f0c2da87dda8b647f455945b5853e17243ad878d007e129c25285b50ffa200436a836b1662119427245b5936e26d44df8c0518722dac42e8c491f7216d23c6c5b3218e1ff4400894f0e160da461c93d5188a0ad23add5590d7347f455c45c9946a29a45668aad167226dc4df85b3180a217425384a11bc620ec33888590f124eda1e1cae915ea2b1455883bb299a0da459c82e12b3626dc4da89c1187223b45b58cd910c60f0c1c6838f1f1206f483688c28b6b4adc145cc45157d099e9a48a9c83c341ec64041c5818a05ae34b8a7682cb0da47c440c59086196402481c501aa03140f0805d02ca2104a2d89cd18e22ce44538ab282cb))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c2c88369100226dc60282591bc634c423080c900c6351455281fb0d9e1e44a06406386d220044df885d2c0a164469889b7180a312461c88171d4a353c40983cd0ede21cc4468c070cf6018a12cc369100226d466c89c30d4603145468b2716420964148870b10a60fbc3428369100226dc6028c49137e21744da8b6b137a2e6c2c88d311bc609fc10387a50dd20d1c1a084a50b9a03c4232427f86d220044db8c051382218c8e089b519b2164444388d9169e222c13f429186d220044da8cd9151a270c4db8c05018a214c1f78d8106d220044db8c051382218c8e089b519b223642c88887137a2e6c99e8b4f11161a1413fc801136e4c148f982d901a109660f080c5009236c4886814f08320bec34a83b10756185c0e5817d1779032e35c80cb157e2aec7128ab6839b30ec6d340cb8d72384c2ff8369100226dc4de89b5180a30e45cd8b6b19b231244e1827f01961c2c3838b1514fa205c0e68ea510260f3412c40cb86d220044db8c051892270443189bf10ba26d466c8b6b137a2e6c61c859117b6221c6f18d3105222a1458a8d451f3645ac2388d43019603be8e08c5281970da440089b7180a378c2358c3922d616447cd8a851a6226d466c888716d626f45cd89bf07f2422caeb887f1246032c07742919872301487c933d1ad6205c8f98ea505c629f41e6904084ff0da440089b519b2270c4db8c051892270443189bd173631e435c8e130b220e0c0628a8d164e2c6446c88870e0e362c99e8b4f10f625c44ae8aa905221f0c41e83ef238210d480d827f0eda371a148c2ef03c203140248db1221a053c20c83b11ebe074441e879f0fbe0a445d7429b81aa01240628aef15ea2ac459c89b718720a6c20f870b15ae20642c587c30092353c4098a9b0ece45443f695fb0d2a0b54a5148538f8620f240cc1e1018a01245ba95952b9244340a794c905f645541d58f591706185a20fc04915de107c2a88af115ea2ac459c89bd17364cf44df885d136e30e451e8a711402566c311c817102620ec1e68d68883f012457a81e1018a2dd4aca95c9221a532417d886c8537012431142598ede21cc10383f90f4a284a050c0491082078406285ff0142599c3ee87bd107a0fbc20f8ba504b20a6c4db88530e261a3c031429b8ffa1c14b34425995a62afc1b482e1100226d44298b6b19fe4a72050c84101422c0c5598aff167226dc6a78c39153a35ac6268afa814303143de883d08320fbc42081e117de096438292f704e20284347929d189a2cc440089b7136a2dac60840a183c21ef4062883d08321c1497b881905362aec58a8b390e1a26dc5708c05009a12e42c580a109f10a6e0f087bd018a20f420c870525ee09c465a8d4f152a12fc045829b294532d60f080c5107a106438292f70aa216441f783691672566c4db89b51382301461c8b6b19b2218c62495b71ad6221c40b8d811a9e204c1e6876f10ae575444780d101e20b9489b48198e0a03140248b190e1a2b9402684b90b16373427c4259809221045f780c50f7a20f41f787fd103226dc4da89c1180a2dac4318c4904b22a145938abb298253dc6c08d4523822a946298c4d1629314e61c8c050b223e6c8b5846b10ae21cc4478c9f068603c406842598ffa26d45b589b717de03143de883d08320fbc0f082590e261a3c94e92f704e230460318c10989b1a3c73a4c1184021a3c55f915d15524a9428142598ffa26dc6028c49137e21744da8b6b187203143de883d0832078412c8ea51ad6205c6c0883b1026353c55b92cf14fa0f343b783690aa2215c43995d5111e301c3f8868b0d1a45a489b4c07936e47cc06842598b222c647388db108c211c45728259097230062c5926897df03143de883d07de01245588b39136e26d461c8b6b17de1ef4024868f253a08048ae8e7515352fbe0248af115ea35ac5764be5819250525dcc28d04dd2d960fd93d8945f1a1417083692609284e3748341094a327a46cc4a711b11f9602f87e484e70bb41394a0387a6085c4e293811771271610b929c84e7040413949c3807e00ec9108a40935b085c9bf494790f62dec0788a1291b319048634819807e00ec8f28a4081834d4c00b801b00324ae42d190970b2203044b645b588e21c344ba8a0303ba13ae064919689cf11c4501423d85b24c120f9cae308e22c5a0f0c843018a236420d823d009221045798b2b018a078446c841715a231144e38be907762c041f78a8914aa28640468abd05c20e3c095861709ce4fe40f995a51a3a569c58f8b172c1e2b8c2f8804d2a1e13fc3f195e889cf187420b82c3058e02340488f6d138616d45f985df2b4e045c08c8d9089cb2bbc5588aed0e0e50ca11ec4e50f9e07844a38841018a527c3ee8ef72b4a07cc3ad8a5f136e30e40628947108213943e7949f03c21f7477b81f30eb6206462289b516d626dc63c87cf1dee07ccad393f905720b0c1f7949f01222afc58c82e10cfa1c1c1b4834301da2fcc2f084c709d6139c11e933903ba567240cc9b7187203143e78ef703e6569c5698e550572023404895e9285a1fb440c909901fe344a3e2caf5135a2b120f9c69703e61f84a0c44e59082251c0f080c5138a1f14a4f8ef707de2d94ad3875b17ca28bc4a380c516ca569c3e2804903c221044e28ef7057217fca4f83ef174a0a7c3ad8bef136e30e44da8b6b188a) (ReplayFast.packedGroup 6 0x2dd459c89b7180a378c230836907de270443191c1136a2dac2c88d31002e006400d893d006e23dc06a8d4518a642f49b64259818a395c012420d8f9a083211ec14f1e1e08f40438759195108f64be8ba6841b14845af9593103e098c3b0420ba75e1f1c34b8419013e14843e489b12579032e1b3823c818321cc6a98851128e03c489b406396f621446a988a104960ef409c8392804b21040f080c5009200940608b1f00ba018c55e933b05ea1f0c842820b029e2ec412c4063809203040128af3018a21045808063129e2c7c46c8b250d0a01744bd896516562a2452a8a190bfe032c553820d0d460a444e68ddd1bc6118406a827f29221b1c36587910cb909fe024827f25d10a46342881710263a9431183cd0ede4cf410387a510e21ba44c184a10e21083659286851656164452a8a19162e17246b587a5139a273c6ee89fb131a378c49291d51765082e1778b2b164a01240f080c5210a44340a7841904b20ec41d983d9048a072c0ec8817139e20f44c687d90f3e584c5de96708197339c16c90191399030606281e1009221040128b0116562c94579956b07de030418080cb15a20eec62289cd138e37745f48d811bc6082c20e90851d3626b40f9420b94aa286455e82e1071e0e34811815f015609447df40cb81820314420956b07de01240128b0115e62cac0f0806312ca20ec4a788fb164a16442ff841508322af48428551189a2c5c0658d6b0cfe27344e388ad1bba0cd438f8de30ba611840f984971801032e5958b250b222a2452a8a19162e59c46b5867f139a273c4fd8ddd131a249443f8de323823e6c8ea887304921d32060c0c5108255ac1f786d1009200945808af3165607840318965107623ec46f8b250b222a2452a8a19154e339c4e689c71bba235c5f495cf20ba030456880cb083a559c842824f04a2092c2a8904081970b6c55e943119963b341f8867f0d1a082a060c049004a2bcc4208b2b154e339c4e68ddd20ba2c042c895cf11ae4c64062806312ca20ec47d88df1512295450c87bd267620f455e943107de0b648ae82d11ae2482490286412081018e595804915e6301461c8d811bc6339c40b8813188a03242308aa707661d9cb388ad105de0cbc0fa81fd2946246c97480d50d8d009642080c5004a018c148841f01822bf4a2d8d4f139a2a7463882ed1002369c1b18afb2c56107423240c1883e018c06282912b4e032c012884103c2164410688010ffa0d8c06086f30b9a023c062861908cb012423281fb1c724b64a6f47e581b2535a30cc08f0b220314ad38e1313ca3f6c72189cd0b1601344a78ddd0c31173637985510ffa16441998a11149a556456685cd139a271c4a789651bba20ec6c08de30192535c7098b13115a1c3423582e905ce003c42a8917113212ac07a85d28de71ff440095a721de1c2c047880106c61644062836b152e2a6402683bb0b16205c4e68ddd19ba18666c08de30192118430c40c190020d8c06086f305da498c39682730fc91cb620e9389002e28ea379c80121de0dac921836306d62a94b15868505ae5932060c80106c6384c4f289cd138e233c16b86f301821074b1546f38e5a369c37985a28e5b02fc379c41d04e508360658591083e018c1488841004a26dc10685cd987227946028d8108a30324a6b441f852200944208b21083e11446d38cc316322aa474c94d701b257ea228c0250bfe210406582911606018c569841f0aa22c9c59086850b2226dc4df820d180a2624496885d05d20b9c22844659326535a228ca59143a2a346c08de31076032422894d716311146235800f109a24a45a791d5049e1e945d4441f908200940f08db1083a107c66182731551107e0f08841004a032c1488b0300c636c420e859104e60832148c063004a21040f080c505222c0ca2d841f139a1ef4638883d100210741b1845125ed0a4603180250522107c3de89c503c21ef4062883d083a4bdc4f289cd18e220041b1845184e2519441e841d135a340439692c8883f1c143fe89b718721c4c4f2429181962104031802503c203143de871f107a0fbc20e8db104e2107c40089b711da0a443478e9b248204ac6f042918e3e078406287bd107a10746d88271083e0a4458c441f86d62aa464484bf2ae10a4640089b7180a30e46f18471135a4f52065c84100c600940248af5158a032cad3829115dd03f61b58a9b05da03f214dcaf513ca073457642919a9e311454d89cd05da31c46d38aed01fb07ec281946d01b25322065c04915ea1ef438f8d4f1536322464980a181fa4d1a031c0250666012442081e1018a4cec20a82f50f8622a4886814f04b20ec45d881d106de34fa012c049108217fc05080d5004a1f743ad80cb00c62aec4bc8ace80c71f741488b410eb6032c342859100c62ab462286f31a9e27344db8a951bba233c4008d8105ae0d8c28180c92c6d0a4656294cd1749032e57a8ad3164e28bc55f40258142012442080d503c2032c5028a7514822ba45818ab315fe2bf459c83690d0a26dc4da89bf1382353c61c91f316d621744318a9d102e3a9440982ef07660f343b3876f10e6354c44b825926a615443e1802510f60fe410380f7068d00960d58d6f004a19e212cc14f08320eaa065c0a110820354062829b0196096455f8d4f152a0bbc2818049247a09fe34a845084b3210405080d50536)) (q (ReplayFast.packedGroup 6 0x2c7cad38d75052a2c5c10e84b309c63db49ca86cf029a568c01a42958092210402e8af31656008c06292e505362b8a13fc02303c20174842827f02062fca13fc05d004a2b4417080c510822cac62283bb07e2271c5f4838f02561332012c05d03c2210413f80251c9e0a52012c27f1082008c1a5802484ff210402e802303c209fc14a87cd0a42310c90a8bb7029205441d282b7134109fe02e8b1700922bcc4208b2b004607840629671004a09fc1d18b1f169a3a2457143a3818a0784011805d00922bcc4208b17004a09fc0478dcd16aa119434d8e8917ce1c14277427f962e09fc25b8b1f15c61c24277402580ba07840628049004a421213fc4c3098242140e7c14f1ed9017601180c500ba21040e78ead1dee0e8c13f829117e653cc1a987f8891b1e4c3f64291818a3ab477b8291091a569c0478049096e15bc25e856b1c7a185430e92c928ca347c0a38ca70fda1b3c117822306b909fe0e780c5004601741d1884104fe04145f944dd987223b44f28de084ff3ab477b8291091a023c2b7827e891b023c2618e590a264b2a1d1c0c50046017420f81cf80ba03140e787c32675073e02e81cf1c9e008c0e7884100ba0d2e1a587c31ded0d2e062961f1c6e147423241cf80ba008c0e787cd0a42310c90a8bb7029205441d2808b056f3ce45bc41cf80ba1f0c01180c5056e177c5f9805d09ba21a408c811710823bdc06a834b05f61fe40e781d5047d0d2e024808b2a7614741a5861d0b12123215bc4dd0092210402e85510046031424b84b70aee15bc25e856b1dee185430e83ef01aa05241d1839908ca18d4295854d0fda0b2c0d98e130ff2073c59993d9100226dc4de89c10d7231e461c8c7b1736218c7ed82b72b2e1b9421d95b7238a0ac40d5887f169e2fac1049309143a2c64554887105b24bf226ec049004621040628dcd00ba023c0f084c30fa22d5404a846583c20314024808b172638e413794a317061bc220fcead28823bda13fcdf51c7903be8ff8ab080bb210401180c503c203bc02e8e57270e4fe413f81a317e60ef614d84c684ff017406281e1004603bc4209387275e1a5c10683ef27f2504c13f42d18422486213fc27f0402486214dc1032379082e1bd823a80bb03140f0802301de041c77b81652b4e1f5c105810d17e6178402e821d0966138c7b693950d9e0534ad1836080bb008c06281e101de082c0868bf3092e041c77b8165009221043cf805d053612cc7b6814d26fa011a14dc29b1c262d2c13982b7164243bc8468aa2856f3f6c0e6429b85362bba105c023018a0784077820b020630aa105c0c500460784077810710823bdc0b2805d0fae569c3cf849704160adc259966d1eda17840a684e3008e07bc36742b7892e082c10ece9119661b1a105c75b1c260734383885f163107365fc87fc83330ccc10e4165804603140f080ef2ad6041e0d1819f099a2fca077c0172c89017601181e1018a012415b88412c8a00960a7910d00423db2011c049004a008c077805d0f8e07340128023018a0124077805d275e4fe41f787c70d2e2b445808af303c2421410681a303322af4170810716561fa438f88df188a1bec37c89cd040213146ee8ecd1b020d8c0b241078d2e08349d7908527f21f1c568804915e6082ca098aa7157a0b8434b8b010b2250c416881068417082c58b42d1876a31ec1898a8914aa0afa083c2e111be041a15fcc0518f64b542d440ef80460094062884101de4854148c5210f9a01245fa8b610c3a38e40a38f39256107362908697176a26c451b85cb0df505960648f1881df03140f0802501de21040118e5727f2503c20e8db12572005c1dd8faf1a9a0bb41b18a3a81df009407786910092210401180c50bfe1f743e281652b4e1d6c72b93f9057e07342ff829106c62cc41b492632ad10afe5698abf06d20a420e6c691155a2ce44db8c051872378c23086c70d961d9c15f4165804a008c077869103c21f1c38988b081df03140f0802501de083442080231cae4fe4a07841d1b62005c05f85a3039a576a077c5ff00920784012873b004621040b287dd01de1d6a145c2e11d2d03be3e280ef05220da455b81cd05150a462c88801136e26d44e08c05187223b45b58cd910c6312414589c311b2221c17083f11d9a56dc8e08343040e08145a780f1113e1f2c82040ef93f228d45348ad3155a4ae45658b3902fe1c1c4db89b5137e3adc61c8cd910ba11cc8b588d91a8a03bc1fc8b4f10e213cc86e416580922104011802503c203149d787c70d2e027c1f793f91cbe066426e87dd0e3e3ae437d84c5040209fc18080ef02ca20041b18211299e3c620b2c9b7136a30e45b58165051503be2c889f9146a29a45698aad15962ce41b489b7136a27046988c0516d6218c0778de284ff3b045988801136e26d461c8b6b246e0d04759425983ba591a11ed321100108369d787c70d2e107404f420b8f0a10843609652820f3b3410093230e05008e01281e1018a01240118107052a1f342908bb716be187471c814902a201bc13f89a0820f08348428e0f083208f445a4023804a078406280491082096410581070f9a14845db8b5f0c3a38e40a4815100de008c13fc69d23c509661998415242a5774454420b804a031410585210fce18743fb815119d5082e12c8419108203140f08025041648fc20c8db10092) (ReplayFast.packedGroup 6 0x7e476c46fd8036006400b86fc951701a413192d2883f166c20f4a6fab224d4a52bc38119a928be2fc9190808717c4026837b020603fc0218046942748dc56982e1157d26c637c939b2c85268691c882a93270df4700498382064d6a4bec3d30982085c38c868f2c422714953964f05ee108c7ba9436921b152419794730b7218ba3bbc7ff07963dea379c5090f461d22019c4830b8600cc366468b94f2008c548400b987230142c98817102616a414481670a6e354c42b805b111e24344cc87770016034418586f30d1624b2005c00b015a46bc23b4777980a164c2d48537125611c423187770de6034405680ab125a1d049e746f3980a16a429b905d0de62dea4bcc00b01564f3c88d855d0a1d25c632186391582008c55a496d9fc2277a458c7dd00461f3a434c37d008b1c6c944804490a7093c1c6465987721962089c3b7247501164218e7f008a044c8e68af68227210c0898845008a4fa43cb8e7f0602429c42993e70c92191c321939314ea2904a2d8ac710d211c44e689c707ee0eec3f985971bba2fec5f48e65071e0e342d8815f055a3e42089c0451cfe21144218e850f2e0bbc98a8f8b0b8e17bc4a5811309a6204c4e689731bba22c431e8d1707464382458caeb15b62c1c5858e8708e219fc06486b503ba0cb2269cb2f0c7a2c3a089c7dd0c7a1f3a022ce7f0e36044c022928915d1011638d8843022601149448b04808b1c6c4228113116237744e680452512516a022c71b0f2e210c4228e7f0226134c6ee89cd102e0ecc177931506564a24022494b8d2e39d2022cddd139a2bec52b866501c6036457f8045129522c638d8797108a39fc08984d311622bec4b69315276a11c48538ad892db404c56348b18e364a22269d2891605044e3cb88451cfe1c6c42185c7214e044c57a8b2f1632518c57287cd1bc6250c4a48c0517f633644808b9112ca3d94863867115a6125c26993151d722c3c2ec8b271056181439e86ae8227429c2e38797108a39fc421811315ee0e8c40c88531bc64c544a18ddd162224044e68605102614043b3946b0fb9044e73f85c70da2044c4e689c713a2377466e8bfb10ba409c6d68c8f1f720acc1f7884f1e1a0bb4774484fa0ce171c8638de313863fe41fe85cc82271c6c3cb8e7f214e044c4f28eb9092e404c2e38acb15862b14a038dd882271c6c3cb88451cfe205c1d988431d0a171c17793150656199406480e301b2044c022894b109e22c24a5ceb90f6a3dc45378f6e909f360466d884f1286125c1f78bfb188e252a4aed2fb1c2125660768c88929720ac674879f27321be24a3cbfb25191b0657f87690d812356a1f9435010e514ca0848b585e24f6a458caed1ad62bc2436cce5156521a657d8ae915b24dbca2d485f8c863382429c3a315aa4f8464e8c44903340f401187c98f92186457447e9a07641c4a5847e79ef22afa3eecf63165d1f3e5838b0f0ed22c2a3e6cae508e22c623e5c3fd15691e5e3cb82f10d1e46e23cbc7970f96114c73447cb8d1e1c6c68747c98c323bc23e2d0711f111e5e347871b2c9e0bcc8dc42b5a7561efc15a41af820206bc071811e8f2705d40ca81b08eb74994242939c8eb333941fe90cd13b50c7698d831d0755097e17d825e8e2352dc03744f3963613cc7a88b2c89e7133c1d18af71bba16a457b903d0b262c442f984f2893f07f4037431d85fa0c7218cc1dd0631126e24d849f16a11a2e8ca868b0eed1bce8a282dd0eee08d6346892c844f125c6b0412985da0de407385f91506203c113823506b204a493787968de356d42d646c195664e5c56346b9834a199a2e6c859122e164480f85cf1902002c255454b8b1a17343df854b0fd911e63fb845e821f11e400d84b1021d19b63838da717ee325a333c667004619b232ec6610bbd190630c85aa8c471ff459546198b26164457c4043804207b493188d50032010c25b8da08b9b12e4087c58709f1004e31c80128087010c08785c983da083c11f4013936e26d44df8c0519b221746f183270ce21184009458983ba531433d86b28a3b02b40b38b7289e70e0474280fa89df23848f74465a79a4d5a0c2c18503060d0a20fc68b12590ef61718b44874b3d3478243a395ee572c58d434b83e62bca15bc36923f50a563489150852307f436442679c22017c133427f8f9e527a106d3af0836083210ec71922a107863b7877110e5059600d8017003225b20a6c8c1124a40e2062c92d12960d0204fc6e117ee50ca02ec59106ce4cc44db89b518f2301463d8cd925fa42e47cd88d9110e2df2024c2510719008e4218022806b235c1aa402588b21312011c023018a210401a81e100ba00940249085013e2fcc0d18e568093012490a87cd0a42310c5b08bf5028e38e431a90fd2561027e0f0805d210a027c01a8025004603143db89591cae2a2c1de409f806a01740248af310822cac0128ad10046078406285ff275e1f1c34b84c309760fbc04f820d02fe2af462283bb12b20b844e689c71c7237744708be92a320e3c1c6815b048a1d7c3be87e103e61bec2d882010156457409c81079fae034201ac0250046031401a810717e6041420f41078046031401280351d5a3bdc02e8b2500922bcc4208b2b03c212dc2b784c315c6187458f92e522ea0a4458b403580ba2c9401181e1018a4214083827f157a04345f985e102ca))) (q (q (ReplayFast.packedGroup 6 0x8fa0f3c7190bd506ee0b690850036006400b8369169505960b690850036006400b86dd1b62353c0b283691681059636e8db102da42145af89b71872204c344816d210a1b746d88b5f0bea4d840118a7b2b36005c00c801b1a9e270443189b516d626f45cd89b7008e24f447b803700be1dcc425876910e6354c43881651192290c37e80bf0cfa06ec1dd89551152079c17192a083cf19f44a688b31256079c7ff8dd5125a0b945bd844108861b943708605040e15943d841bb886a0b3490282a70dc5061e2fa9361004629ec2c9816d210a1a2400d8019002e24f447b80371c22017c0c383d5135222a44aa8267181e0dac50783b51a62200406789b71382301463d892b125a0afc43185a928f635c43028447037614bc18b43d58036005c00c83d512aa0b842fa9361004629ec0b6908506d2061c2c98689127a23dc01b8801136e26d46028c39125624b45b585a91e3a181c302867b0bde111c7c485010a5e02fc0e0867d0d0a3ef42d1816504ea1e1495d43d582da42141b481870bea4d840118a7b0b26006c00c801711ee00dc1ea8a0f05ca0b8c6988801136e301449585a90c0e18140af84431f7d0f5600d83d5254a425c0b6908506d217d49b0802314f6164c00c80171a62200406489b7187215744ab88d511b6269a46ac593235d157600d92a5212e07ec8cb93bb065d0f560b690850dba353c6d841878bea4d840118a7b0b2605b484286890036006400b80411c22061c4d488a912aa099c1b583b51a62200406489c106ea218c992811e830f006400d80170bea4d840118a7b0b2605b48428689127a23dc1b48d31100226dc4da8c0516d616a40c389551b560b847c48191015224b42f78447017e18ec5a9418782da42141b488011382218c4da8b6b136e31ec2fa9361004629ec2c98d310192006400d80170aba269c344838307aa10dc21a8163030e23546bb8355212e4a9446dc3db282923562fa9361004629ec2c9816d210a30142d4892b06d21a2400d8019002e24f447b803711b623546a98873113a21ec8af8f210886327a46dc5f526c2008c31d8a7a87ab0e0c0b6908506d217d49b0802314f6164c69880c911b617d49b0802314f6164c0b6908506d234c40b38801136e26d45b5855d0d12006c00c8017127a23dc01b83d50c76235246dc3b300360f1c84b92a5282923562c98c050b5224ac233852f0c16457c055818d1142227c4288b4f193e080c1a043d586d234c40b38801136e30142d489b516d624f447b803707aa354c507915d205624b40e0844716f515762fa9361004629ec2c9816d210a006c00c8017127a23dc01b8b5f136e301461c892b067e16a475295db188a204c40b88a9051214dc6a98873113a24848af84430aba327c287874112591a262fa9361004629ec0b690850036006400b893d11ee00dc1f786dd1b622d7c4db8c05187224ac34489ab0b26205c7528d4f2bb6204c2d483b3079a425c454853718c6354c1fc83fb025621ec88d855d279d1a2634493530032006c00b80471c22342a36ec5f510824d82344c3ef0bea4d84011801b0032005c46a89a70d121b7413396588dbb425c00b88db18aa1dfc0aa817110391a262fa93610032006c00b894112aa22a41fc83fb0bea4d8400d8019002e283c0b6908506d6008c53d85990d1202fc2f793028d1317d49b088a90036006400b8a0f02da42141b5802314f6166449e88f7006e20044db89b5125a2dac66c86870d12192c5a7884d01e21b724a0c3ef1c22017c4a0946091ab0fbc708805f11aa59644a0c37506bd23560b6908516be26dc61c85f526c2008c1f788a907f20fec46a8ce711b7006c00c8017212e4a948f0815500d20f6478a48d582da42142fa936116be26d466c89b7125630e40118a7b0b32006400d8017008e24f447b803700be290c05f864b10f6339c84b88d507660f341e78c631aa604ac3058531102523560b69085187a2d7a14ac72b052917d60b6908516be26d45fd88270bea538400d8019002e384402f8ce5105e26a492c8b868beb006c00c80170c6e190c53745ef8cf6006400d8017008e017c52186ff02ca1c6433f89568bd71a3c37f44d7920626fc6d342b58c6e293a0b6c01b0032005c0b685eb0bdd05b600c801b002e011c02088db2c921ccc51d923f0cce0ad42fa884309f6109c2428b61128205cc26b816d11a9135e00d8019002e010470885b91e8105b600b86170b7e05b4064917709ae56f45ba8db096c3006c00c8017056a236cb2487330082011c2fa884326c213f42be8a3b247e4a344ef885d1af90ad69a988db2c9217ec00c801b002e011c02088db2c921ccc51d923f1b4213f415a857d01f6210c53d9361190a4a322f7c8db2c92006400d8017008e38445e685ef01f62d842f248db91b62e0e2fc8a5691b71cd400c801b002e26ac46d895708e228ec91f804700be21144218db126c22de44a080fb03a61c0443489551c6234925bcc5931bf24a3246dc0190036005c2678a3b008e010415a872711b6428484b48db8032006c00b91830032006c00b89ab008e0ad407d8a7b0b2628ec91f80bf0e4e0f2c5bc867b0d0a2eec0b281dd297a0d5423088da96f328ec993923e9477210c1bb8a3a96eb597c84b4a3b8036006400b8a3b05ea53d25b0c8430cd52d7e00d8019002e200459c8b4b86d62d0613389a89663) (ReplayFast.packedGroup 6 0x2c3c31c8b0289bb137454a4c8b9a662b6a5d9ce6b1466021a0a3c147010d2eb62c88c9910012e162c88c5a96e7164443742fd85f60bf218cc8250d9e0ecc18c4b5581ce51b2523c59923b527be4658ebc89df13bc8ae475b85de1d6c8b349718c0e18140af844316e503fe07f93468d130de42f98ff51686130c4b881a70d121fdc5c2497193de25c2344c5f31686130c7fa81a7170a2eb417b82f90d1125c69b985dd084521f6073918e8d831b4431acb8301f5144e39a8bc3018d13de4aa870083ff1c8c1bb81fe89bb0ff4555449392e22aca1c0c813102e3c6c3ee8e2f27fd074e5d880c6822b0e0474240c781f60e04390838101f61c8c01181d31a2e045406384f7192610943fb8ee8822b1c8c04882151a061c0434c8bb30989031e08a80fb0e46008c0e98845002e21a476080c70c6e592c32b867b0926296c4ed89d9119e30e44f29462818f008c0e980fb0e46045400b88691d8212fc3f48d17108a37345aa808710fa19ec3fb8bb309ba04ac30e8617099a144c3808635040205ec68380c713b603b447088cf06921f6a26ec4930fd213744ec86c1191521f60118be70df2490424b812b148d045601180fb022a1c8c0e9884510d2124c43e863714b6276461c89e5249217645699463048d341e2498ec10fd21bb46458a5b0cfe4fa44f2964d139a1f6c470915d1821291e24987e909ba253c4ec96350d83296c64786c127d121f60478a471a0e3aac43e4d1781f6008c0e988450f3e21a43e0895509ee345c08ac5f30206045268bc49319de276461c89e51a2d13de1c087230046085c0808ba516823b5427b41ffa266348c14981fe948f007c0478a469a2f176457a8ad324622aa2687c3771d09341e34c869b010d33fe2608a2a99e305e414b832507c933ae1d78e2b04dd338639386952751337e3979192980708446014cd58a124c5a663c2db11a133162508e8f1a651cb6a07872c997f18f45754cb99612164c5774cb595fa383457f4ca99566166455a4c9f87ee2b22645cc8f15f532169178a9c9903031c0434c5395aa0b6c5554c4d880e511a621c7291ddd30f636486cf0d26347c4124c3b86f655ba4b6c96d1ec9304654e8f950c86301e0118aaa98031a44b184bf981c6424a5fbd2530c0d2fd601086952c5125ae34781fb043a3104410956e85e71a3c4b542f185e20bcc043490d81c62e8a3cdc90d1049037606e808685231e6c1484bf389c24f4a5f7c49707a52f662bc8666893f127c1944bcf8d221df47ec4bcda636428a5d9c72323250bf617e808697630e0473f4baf8aea069400b47778eee40dc1ba80a1842e1c7c77480a11a012e9e10b871f06de32249aa80a1814236123bbc2170e3e1a643bb836f05da36149aa47778e3e085c34c86ff098212d457386fb12aa114c53b802113e62c6c55587770e3e085c34c86fb12aa1bfc25a8ba708262b5457389f3108a0ddc4078b2f0fba467c4e685f909e52e9e38f82170d321bec5d289548eef2cb43868776974b0dd49bb4777960a2ca433f836b0eee200c59789b7136a31ec5d28ad505b6332c1da88190b320c4c58880c923692e9617a8edf06c206748f04b9380421a6c7e74b878d7e170a5bac7b90f76005a5b7c4b31685017e047805e88d32134234887096c30bbc1d743d985c20b6456983d915512d7e3af85730ec5202e40585e096bb3e846724b538822487a5a5c0e502fa16fa5a0cb5d1a0129ee1f78f5c94df0ebc1d4819f084d28ee41d8671026e249e2a98926941f41947d549ab8832105c00b40df81be021a35ec6bd1726021a4d4c26b1ec1269e3d68409105925f688488128d0f1a1c7f84957965654145964751ac9658b22a0c6970a824aac3a84689a6e61c0c040808b834e3ad2044c5990d11021e043808b0112005a3a8c7510df1011e38f87b50d2e211c3bf875f0eba24f437c821108b2011c4ab806d2a46172a4abc71f108e1dfc34b87b50ebe1d7449e86f9042229dcb12801712ae08044f98ac1165a0da40378a8b15aa0b845b7495788b2011c0358069027e4aac2e58627179e185c17e8f3c92ab1f043df8016929b193458749418972355a49ec697225523de34b8f6e8cc7198433184bb0126005a475cc13149d236e56382e1156523561b88fe4916726d45fd89b71256379a454c7bd191521266098a5a8dfb1e3c66746e38b263a3236ed22f17b200c2344c64d19be48ba021c4b3008517d60f18009140e0c440b3907e82a7106c20e8153002d17be48089c68bd70dec026873103f6140c9318e071a320bcc23e964e8b4701347fa810511d6066c678455d938a25f410b83d3175a068c1ae84c127290f5638687fc84cf1d0430241bb8cc6198400b4187807600f46ef8a3082db20ac159882e82cb164c3268e92817f107400b405f8122109a020caeb1b022be201bcbfb1202477a00dc76f102500663c485a8802f006400d8017008e017c0b285a303ce02fc0208689037617d49b0801b0032005c507816d210a20044e08863136e31ec6b888ed0602008c53d8037030e166413388a912aa51ec1da8df7125a0c4c0558848830f006400d8017030e26ac0238e111a164d4a133c9b516d601040b690850d124574102820710d633642fa93610036006400b802314f624f447b920f01e2320c193404182ca168c39581650b46425c0fd80190036005c020805f06f6)) (q (ReplayFast.packedGroup 6 0x3b8c81383811e62266a25fcacf0ed22b2a1c0c7730ede2c5215cc4bf1016379c1c082b9099e1d9c38f89ed1c321fdc34c8ee1098a13341bb80a0897f202c6f383811022008c3e78c5d083a106c00b88432ce21c7c70c84bf092e20046ad89b498bb210c40896711a9e4d546ec480b9016388426080e118ba40cc1b0871f1c0d317671084c101c2202c0868d549017388440884c31016005c20e84131c22211a405ce2109820384408821f0836317438f8e0706ba202c4234c5d9c42204420d87dd0822087c1f784c101c218dc2ee835d06c6204462e96711c2338444274e218702386270ec6371022005c330882f0fb9386638f9574933705b46fa47bf8fee266a1c0c9550702379c08687bf191237623dfc8110f7e353cb3847bf87021a246f343818f7e011440887bd0fba1e7c3218dad13b230e41c047bf90221ef43ee85c712aa1e7c15c96711c321c3478544cd90221efc3ee89ed102259c425f88011382218c4da8cd905961a6434d87f70f7e204410b87010aea387407694ed006213343e74e1d842e32241b08dd907de484225fc7bf06d612fc4f68dd917db1a64ab88c8885730ae46ef44e98b322fb42e742b990221d9c04983772ce20dbc6a78dd88127085c97d81550e3a3ba468081a3002e255415c957f012613a43f64e199c3220040808c8906d6376270cc9b517f64f9c41542c99fb60b2270bc65b0cae005a70acb130ed22c72708c81110861f74b038e0fa906379a022c373008938366ff8cfc9c17210c3ee4e078982130c0868e33021508d617182348ea30dd470340ff8bc6177c08180ff0ea1381e0828b411a0213040704df59bea2c543ba95d69beb1dc43b495d49bd71da43ba8a8516fa2c7232ac6551e21379e57f876915f53786578876915d9377e570876915b93766a1c8aa09b9b019c4004d15939a271c6388bfb100234544174dbd9b7a067400e4dbda9da067400f4d7b8ce219cc29a8d7a9b7313046d8c549091d32be65787ab2351137e238870d0fde375469e81e503c640044338d530a6a137a6cdc84f1a9e2b426acc1e30d6535363d58bf08ca3194491a4a2f9b0216a482e918a926b125c193472186f21c82427c935022a17ec4228ad3126a1c6c5178ac50da229a456185f3158e501c6ac8acb0d1e353442189cd138e274459f8ad51bba337442e8c8f18b6190c1ff884e9ab328bc56284711bc637744e68d4d908a2b4c49a88692a052a4e51f8086945f2ec449a46758c9219d249aca2f126a366c07d8ac9158a27e45348a35108a35645698a9310862b5452d800b13b1114622885aa926b366c07d8ac9158a21145698d4d10862b5431e8935128630146ee8bfb1ad325944e6882f1ad219ca6a6cac31b3603ec564884515a628bc3938d4d159a540c4e68cdd0ca60de448f8ac69a9b366c56280fb1592164c5178acd155a353454b8ec106ca211456995012c9a36c471f4d698856205a6a6cd4d1b362b1455680fb159218f49468d6913b536c634281dd179e2b3a6cdcb81145d3656b1894d724c6360e3498086945f210c5174d618c7238843294a2f9ac2360c5178ac29b07520c5638ad50c86360c5568acd159619f44fc8a690e1212846df8d9519ba37ec2ea90df2a79365656a9483158e190ca888d839ac235f62fc8d6a9aeb27348b589c98c86276c4e490f09ad71cd47044d699bba24d26b0d48310862b5456680fb158a2b245658ac71ac22b0c2fd8d691c162ab26b4cacd158a03ec564884315aa1934672960b15aa2b2c4fc8a69229935863268df2901f17e44074b3b967603ea187c1e3061e45126aec21702aa0d826a1c565054e21ea4bcc2f1065d24d62d285930b5216ac4fc8a69108a2b4c4348935158611c47508acb0e4e25e4944911892f3164c4a78cdd187224ac4b38ee3102e204c3038673051202ac0c09390926b164c4228ad3099e27e45348869159a24d44a18c051bba24044b289cd1dc618143388817102614c42a982891b0524d649a8978921311dc484858492f3586c5654935908a2b4c2c985a9067e169426789f914d23e6c23589351ad63a948b58d53113a24844bc892b12ca27646a188430c9e2b524bcc5930c0e18144bc813700fa143a49acac50b2627344e389d11bba240442e833f0b5211c42398d590c0e1814055815f0a2219c409b85530b0a24d44514d598c7a35364218ad497431c341ea8ba114a534b6752801b1aa6563c8f5882c96fb5664a838b7c9a4b059c2d8400b980a002c19f4d1f86ea168e2f885a29a3b0b7c0668314861f1fbc3f9830e9a33412c35886af03c611a268bc6990d3602ea429c2e110a2213443f840310a533860d2935c998b164c75744d189a216a2634c67d198925c6014897098c3405c6304bd5904e31a228ec0290a392e3607094aa8f8b0ccc3e246f38042338215dc6850de5065e3e3819684330aec10c42f785ee2f525a9c14b1e4d2436176890c91ef1ed447b48d585ea2d4a3f2c2ed11a90be63e38b8c82ab4e0c070c2f702a9021e0708086828b0514043413f827e021a0a5c14b010d042e085808681af035c04340db81b6021a06cc0d9010d05460a880868187030c04340bd817a021a0aac2f9010d029e0538086803f007c0aa401d803a0552334c2ed11aa041420e841b26f619a43f280869a0f12dc2f885e484ff0244046866704fd2d1e0268b469933) (q (ReplayFast.packedGroup 6 0x2d8c4bb4c4b908a2cbc57b8b051522288452e8b2301f62c44329800b129d30ae073875a97af1a5c7b445738ebe1d8c2b98524972b0ea42098411002d2d5e5a28604941f16a42308a0e91cb0244046866711c9203e0a9935486f30de440746638cc62d5a5c3c12b19011bc663c8c050de21aca35ecbe912dd08c62fe823107de30c435e4a0f8e2a3f2a3f3c7b50ebd1f7623586b28f9f1fec383804716451e6e3cd8e2b0c2e186c2b880168f37053c5ca47698ca221ec8f5911c8eb700cc0fe8c4b0b820cac24182f080670cb401983308bfb56f4118851b0f02187c30d85fd02a100ce3fb803305e1131676c83e1098915fe34a8d82898b18ac76c8c4103fa131419787f705e2120c36644c59db207f43158c410b72131225fc2ef097e3b64310881f03fa1e6c19784c58d9a526c6c144bf85de2074620879901d250345c387f8882f18ec2bf867087030bf43fc43398d26042a139c2c72515073e12283ae82531a640854097902204a4b3880972506377a094c81102521f7401187cf0ed2025c6ef8cf90702353c6ec837b0672073c13984bf0fce18e431f863b1672379c6fa89b700e601dc61c800b13ca1d6c6f041cf8672204409487dd00461f3c6a78dd906f6025c6ef804d0e6e073c45382ed082a1cb44f2858b139a13f466e8497096e0c9c6f341cf902204a43ee80230f9e353c6ec837b0672025c6ef804d24de1cdc0e78e1319f20e043f38d911672105c0c180171bce162c25b84fc897f0ce440881290fba008c3e78d4f1bb20dec04b8ddf039e384c67c838104e61f9c59c89b7030630e44958de7102e27941d9875b18c63784095911a84e70dec0268737114e17241768273002e0d6c2c59571096213f219cc81102521f7401187cf1a9e37641bd80971bbe013439b8339039e384c67c85f70be213146f08de70c6e004c67b8b391b4e12fc41c87e7149229f4177835b001603b44a7901e898b204409487dd00461f3c6a78dd9012e377c39b81cf1c2601341bd85f70be237846f38013098a2ce467b87e7097e0bb420a962a8ed30f3c40b89cd18e21da4400487d86f621f23b4c3390ed21c1c04b8ddf102204a43ee8023079e205c39b89d110ba0d8c1b4836b0fce376445382ed035a19cc31b8fb725d60414683872c8ed30f3ca3c4129867204a44da8bfb175626dc61c8381074e4a443b4499b879e35b2094c0971bbe20444008b3906c61f9c21485a31bcd025e04b88110fba133c0e781292ce20b243fe89b517f64a4419c8811025259c404b87dd136a2fec5d584cf039e0b2470989bd173635344db8c3907021da67528df4812f204401187cf012e133c0e781292ce20b2419c8e1319f20e048ce87fd1a9e0b5c4db89bd137e060c6ec8b9b10ba379cacb960500163784261d3a7273a1fe42a4922c812f204404b84c30ed21f7401187cf0b2617b46f0480b8dca0ac43704769839e384c19c8811025259c426782c90ffa26f45cd9597136a2fec4db8c3919f20e046a68bab102e0a241e78df500e21004ad0882e812f133c0e78811025259c416483391c2633e46f387fd094216644de8c710f9e34345cd8023012e565c66686e50fba0ac4aa58d4d1ae9130e26781cf102204a4b3882c90ed21f9c40587cf0b2637842618d6d07660eec1e584bf1bb20bd4458c37122cd130e40881292ce2133c0e7836b1bb23fd4261939c9017133c0e78811025259c416488b11ada0dac40548b18796202e82b8dd88ed31fcc26781cf102204a4b3882c90672384c67c943306d226dc4de89b51ada2e6c5fd8b6b079e565c3b487cf00461f746b98caf081e37ac58a4769902204a4b3884cf039e0b241b48d6d07963764a1989b71872279417785931bc20f2c6ec86eb87661b061bd9166899b47d440b44c3a24a2d0a094ce0f0672204409486c10f9d04a640881290fce0ce425084c5064e33744ed8ce51c1504a619c84a1039e384c40884c31bb20dcc26687cf0b320c9c4a78e4302523782266c6c10671131632186391161130e19c84a11022210c3ee86430a2613a43e7412581b6049214cc4b308f60a620c1c63903050e1e2c98e42830726dc4da89bf1872336442e8817051224ac2cc85d11ce619ccb02892d0c0e060c0598d53070e4e3a19cc1cf1c290ae62cc91ca839f20440e7967105721f9c19c87dd09861f3c94689d91872339c4348dd8898720440e781d32ce10ce640881cf108659c20e7c81105721f9c1c08b39136a2fec5b584c5039e0ce43ee95f919d23cc4672959b105a31946f386371bea0a7c15880171cf6130c6b14339898a0e0c40882b90fce2ce44df885d136a33644db892b18720e0401187cf102e581414483cf099a379c31c8599244a19cc3038339141d133640884cd05721f9c59c89b71872205c26281cf12aa0ecc6a78dd905de18dc96387690dd51336262881100461f3c6a78dd905de0ae43f38b39136e30e440b83cf0766073c4aa89bf10ba26d45fd892b0ce219cc0d5842b099a005c70e876989861c7c4d844cd87020a7c7158df50256154c30444c590220ae45eb87e6839f204415c87e7099a379c081808f167226d45fd87690fba131467287cf0c6e30ac26081ce8ed31ef45cb44cd967226d45fd89b7125630e44088ce90fba008c3e786390b32353c4f288170c0e3764177841907664772262c63d136a26fc6388bfb10ba) (ReplayFast.packedGroup 6 0x26d45cd8b6b25be565a4c9c023148a164c0038a55046228b438281fb100226dc6028c390b5229ac409461f800e29544088231145a000c520803d007600fc4c98ed31492187c4de89b517362dac5118a311b560d1451a87f10dca39d4385857f147217a48684a23800e295401f803d1da629241188a2d13730bb40fd8a82932729541b48a310fca509c7fb4231800e29541188a5d1082353c52c461f800e4202118c00714aa0dac11885fd984a061a118c827000e00fc01e8a5506d63b4c52488470f1e20044db89bd18f62e6c63a8a510d221cac36481dd16ee357c51a40078462001c524884514b200f401f85fd192e35144bd45fd8e124a0c51c4231908629740038a490006290401e803f145a17f43d08a510462325c3848993147108c64228a5914ba25ec5cd8c3913ba08c46228a3484630bbc0018a410da242b43fc869d0462291431e928d105e28c41f7810b188d08c607d823102a2021c30f83d725e117f64228a590cfa1b4401e803f0dd225ec5cd89dd1cca20b4415884f07de18f452280fb2b0a17f452849819cfa28c2003c00319be2902001c00314ba210c53489b9148a29543858707147229240038a590b3200ec01f83270c7213a44a791e7145a30e41b1881707662a02003c00310822972002cb3120e5000e53489b9148a16644c0803d007600fc32685d712a6240c5cd89bf18ea29440018a550e0e2924348877d1445000e01f803d137229142cc803b0c9a175c4a98b9b18ea253c4958c3900f2001c002800313c6211452c86050c0e299440988170eea1dcc0b08a2494cb26e45228599007600fc32685d712a62e6c4228a59007a31d44a7892b1872278c5324a69937229142cc803d007600fc31c85d7129e254c4958b9b192e1b943738a490cf61a143cf8a510efa2982532c04f1026205c3028607051214c40b0920094c34d943ae49b9937229540118a5d007e00ec32185d5120626fc6d38a49007a254c5cd8c7514a21df43488981144745446618a2c93731b4407d802314ba26044dc8cdd13b60de46748a309373008c52e8643007600fc2ea4981807a00ec01f87051446292464b8981120626e4522802314ba190c2ea49b9937229543998a39007e00f43828a231492325c4c089030ca5288e4dc872714a926e636887fb01aa29142cc870516d243ea4a6c6950d2635d21cbc2e3072d1ce60278cd9203e03c45fd8b85105e05b419d91008d17051c64045a385da085c9aa836f1912361468b832a899b24ac88d414184d6098c0a581410a3201ba113c08d011e2e54537409d908a2c3204cc94d160501d6494850e80e7124c8b14071a8c62f52029c6cb08a62eea028c1bb2745013e4dc8a750b462a2461484cd01f629e46008a910c9a29c4038807300a201d402780531836026404e8e9d1ac2259c5368ddd19ba1ce42fd804d1bc6089c86344cd937229d4038807300a201d402780531852306c2d18a89013213349418d6114d9133661485a3151229e459d8a610d1617e42668d6b14c926e62d18a891372211454649b98b462a24511837d14c20d8c1e5934d1371288e2d18a8914461cd46194a239852168c5448a7101f629e4b02896712ca21146ee8c39151a0cfc622881719ce032453483b314c20bbc5114c298b462a24614886914c130a66148a8d2c0a35144b244cd98522a3404c83fd06ca0f2c2664c298b4621145444c018b46210c5444979898a170c2458483002225e25c9c57f0b852a0639881fb06521fdc66b82f094fb051403745a38b46384440045a386d629841b48a650b462a4453e8a81042e4d54644871f02a6303490c8b930d3255c253ec36914ca168c548836b14c20bb44208c291519168e1b58a6106d2299403a807300e2014c04c804f013a01442d18a750c8619dc4b3896318e22fec5428c1b0ffa1c1453e4a859bae4d5253ec099013a168c53a86430cee258c5fd896718e20dac530836914ca0d8c1c28da7150a300453e45a386d629841b48a6506c601d4039807100a6013c0288c0d042e306c70a870b0b4629b270ac7fd1c2326fc42e960498530d8cb02896712ca31c461c8da7102e29f41d98c289a7734ec0704e0f9c1603824dcc3cb1371382e23d85ba8feb1df43f3429190ca1fd414887850d8e53142b9853d289e3b64ad647f58fea55f2670c47b0b81178e34b84c10e06177c67085e298971c2c3fe4b8b8d2e46b24fbc9f70ce5295e40b8813079e1dcc43b491f9f16318a279ca570bf217ec62584f3139a21145c544f395ce13cc48f956c98972aac57385f310d2312a48fc5fb15ce1cbc57b891f15820b6466f8b050796339c1b28c4b139a38fc3478ddd2089247e2fd872f06ee247c5738c4b1aab1a3c1e989c50ddf355422cc4590fae114c3774e078936325a5a8ca5514322d42547c69128e11f9e34b87e6921f0c6c247447780462912223c4470c0a431c2978a8f0ab611dc48784aa9beb0ddc3cb8d9501f537ae2298a2a9bcf0bf41d74cf380220ca41978363019233ca6f0c30b1d61377e9ef8c809bb3131490145118c7e14426c8c68305ce22b26c1d51329fe0d6a6bac0db0b81358e31088249ab70a5c0bc806e9aab03843fc479b82a2186c8db879a9a9b3d0c5744cf98472024476d4c639bc6118433892ad218d15ce34888650f0a53143638edb090e11f404882390ae531762df85bb01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x13e0278a569663000c0278e069523013c5a84a8d809e480226fc003009e137a544c003009e35ea3b4c003009e1da2517c04f000628ba429c003009e214a540c04f0006335253cc04f0006346253ac04f0006350a4e4c04f00062722539c04f00062df24b8c003009e25c2005c003009e002a538c003009e34b232cc04f0cb111a6027800308d117d602785f48937000c027849a8a3b000c027851c9343000c02789a08b9b000c02785cc94db000c027918880c7013c001806294d7013c9ac422b809e000c11540c18006013c06042bf809e000c15f405d8006013c02e41e1809e0782534c04f1c752996027930a838b013c0e243178006013c18b4a5d80063f0252cc0031f6529560278ffc94a3013c9f849fb800627ea526c04f00064dd2524c04f00064a7a522c003009e4ad2520c003233528f6001804f2b8128e602780031b1d28d602780031a55100e0278003080528c6001804f1f7928b60019194944b000c02791ea825b013c001812c9447013c8a64a17809e4c024f1c003009e3fea4e1c04f0006491a4d6c003009e34a24cec0031ffd026e001809a9327000c0278a168aaf000c2ab4981809e29ca4a9c04f190521fe027914090f7000c82348778006400243ac04f00063f1a439c04f00063182438c003009e40b242cc04f000640ba42bc04f00063f1242ac003009e3e92007c003001d21460018854909b000c426483f8006013c7f1472d80062142390c00316f519b6001804f169d187e001804f10fd17f6027800310f51756001804f10b1136e001804f10e901fe001804f00fd12e6027885688ef013c43b405b809e016a207c04f10e50f46027887085ef013c6a942eb80063ed213dcdfd092909c62508cda830f000c17540ffa9962b4203ccad1158e2eb4562407781b24f7c091403f809e000c47682e116b6293c2038fd52356103c2b28fa500fe02d405888c5125a3b9c1ca827b20c500f61c6839502c2423a01dcc412af500e617885f701ce3382001c07714aa00fc518836900f228b401d8a5d0046291401c80e706f6000c52684db030e290424385ed01fe4e749d3875b1b7100ee03b8a55007e28c401e803b07fa485c73d407980ee295401f8a3106d217f201fc03f14ba000c526803900ee295403c836306d628b410b82ed16aa303c9c0934503da005cab884db04e101e603c8a41007e29740118a45030f166403b8a55221e43ea03cc03f14ba000c52680390bda3fdc37b8050807f000c526803f138a1e7c38c803906ea3654516807714aa0dac3478801136a2fec7328b77146900fe01c8187007e3814520403f80ee2954524803f14721c3403c418780ee2954524803f14721c3401c8003149a061c6448a2d06d61ffc4db89b517f60dd468082d705ea038451a84c108a60ed484a8f651482306452c864d0c4229120c3c07714aa00fc51c870d00ee29540828a4100f31ff44da8cd907a100fe0018a4d042e1c940aa803f097212d403c83751b0655c434d8d8480f3000c52681552cf900fe0018a4d0e4a085c37f8dc10d3255c41ba8b4080730bdc0c38a5d147a01dc52a8003149a00f401d89bd136a34345b58cd91386121c51c803914921c643a88a3107fa39ea01cc07714aa00e401f807885ef01dc52a8003149a1c7c17b8a3910021ff41b1870d14921a3c1b58369145a58c451842f780ee29544008003149a1c7c03b8a5506d60da45168a31042e322445392fb29fd061e17b8a41000629340c384871471061e0c38477145a0bdc5208003149a01dc52a87bd0e1a2924347966f275627141688f53146221045cb8a5923ae28d20c3c4db00ee295423b8a2d05ee29040018a4d0ea228c41b3880316da061a26dc0030e3e293223bc003149a0bdc5208477090f1c9425d85f101fd11de51e8023148a164c0018a4d00ee295401c803f1472121c2d489491a1a136c382870d14921a3c0fd87bd00a64eaa17bca3d00ee295417b8a3106d211da243c003149a11842388e69149111de2e3807714aa443c4e142f78b8e28f403b8a551386240c4df8801147a0d8c03b8a55000629341b58a2d05ee0bb49aa8a39268a26b439642f78b8e01dc52a89c312a634340018a4d007200fc5018a4900f31c34828407780ee336417b83d1148101de4e3807714720bdc5208003149a00f401d80791462429c51682d906ca0d1447089db08ee33a452e4477907e339c52c43d1807600fc2ea92250c8611da03cc0771472000c3908a4c80ef01dc4218a5c80ef013c17b8a41000629344228a5900f201dc01d89e3007e190c2ea894f19ba30e44b389db1fd236b42438a4910d23b8c51683d110e20f2c4ce8d930f5d121e4228a59000629343cb8d45145911de23b8a5c85ef21142f98a590006293401d884310d229745168d0f130108c61ba82f6800f1e4479f4003846228b40038a55007a00fc30f8a59000628c41b48ed3149219b4382870b14721bf43c781fb0fee41cc3678a3d08c2121c679466d800e29540018a3106d2288a001c003148208c4516866d1492535c1b782f701b21a4c74c466d800e295401e803f0cd9187e0038a55007a00fc3368811046228b40038a5500062904524861f06d228c433488468c3f292430f8a3d000e29541188a2d144a264c3ff89bd1ada2e6c1dd9597146a19ec73a4a25800e42fa511c00714aa00f401d87ff137a) (ReplayFast.packedGroup 6 0x30b41b288691531382627992831ad202744fe89d110ba271c5f489cd1bba169498a87e9109e288c238902719de3cbc2d485b10fe6165c1dd838f071a057c1568d898272227c3364d69944613cc31e952d1a1e2e3c6028ddd1ad1343e9468aae9447276461c89fd134202724fec5a5102e03ec98a88692a01268627989d91872309439d881710260a2449589db1bba164c31e86050c0e14c40b089fd171e0f2c54c8869134127f65068a8c934313cc4ed8ddd171e27f456f8a2329062b62269c9db13b237745e9800a84e32114022d283008907fe4a78cdd180a276c6f185ab08d626820b2c14b0755045e2398de2822b276449589db1bba16ac0af8606813319440b6866c80e3164c6f1894317f63364480865102da00c430380b103890116022807113e62c8408a8ae517062bd41388b191086134c6f9948316050116038804515a60bd41388377013205946878d0127b6045c0ff416580e20ddc0228ad305ea09c42ec8843022a02745728b8315ea2c645978b2128761c240b28b030be604147fa863712890266038804515a60ddc13885d9164e2e0c57a8843022a02742c987cd15ca2c645978e0d164250ec38486f112f627647118201216e481a022c2710bb204540388b8315ea2b9458c8843165e520c58180991c120114590943b0e123622706c04500e138265c18af5022a09c42ec809d0b261f3455482db2be51c8e5c78af4822b01c45c18271018f03ec4f980c680e304545728b8315ea09c458c88430be62c0c9f480711be62c82038c1150be62e0c1388af50f9a1c8c5c1946310862cbc55f886915520b647048eb9092e01c2704cb8315ea09c42ec95f2822b045455f8843170603ec04e827115ea1f345bc8b2e9acb289417b4885910a17f4ad547979c1a3f5237fc3030ff1184e0d3808086f31a3caaf42718e4e1bfc55f837908b2210ca41946315ea2c0cb088ae527d22cbc59080fb0c26338c82c809d129e33741fb840107fe09c449589670cda181c44f90dd23d11166347955f19260f4c22c80e08dff210c393948327d22cbc581961115ca0ccc1fe879715522f0ca318ce500e2338c5ae89db092e2c8433d88e11ca21bfa3cbc84329062c0cb088ae5165e17e4a31879719c62c82228cddd08a131ce6b28c731b5517ee2fd8e089c2b4da47b44df5811a10648f04d038d26115436346ef8f2258e231ac16f1b79074e0e988431f15144e06680cf14ad074e01184f31c42213c0e984930e6a18d44348c111a8a237c4ec927d29d208043cf893d253a144a0e9c02309e6388442783f70e6a2e0c07d89f3042e074c6fa8d030dde1bfa6face15004613cc6fa93e50d1e074a6fac735004613cc01789d9212a56146088df527cd38865c193149c3b17f45ea4e1595fe190c31c84f300460272708d33d12a529964db89b50d0e2dac5324e07897a3bca6ffc28d1db135d63158c7684bf18ac6ba81598c523b64310931b02b2097a6fec489129a39b243ec7370b1a13fa3ddc3752ae20d72110c221244e1eec3af458787ee44b2149c0e502ee3d12120c04d06f62fe443e423f88ee2332092c8970c3d03ae02683750b0e01bc075847b047e083cab88124847f08fc14982408b0f12142c384fe950f3e0435c86670336049a4e4c63d0c6e3e345758ff71569247e0b788d48d134a447ee8d6e813b02745c18aea86fb0df4543409d813a2c3c39a88431bfe2c244348a9f19ce27344e88ddd19ba21743448adb0bf6121c48f4689813a2c3c42184f31bfe2c244348a9f19ce27346ee89c9160e11c49da85f30d1237f26ffc8430e6a027458789c9160e282433e928315b62d3438487750ee637fc54f928915f23e2c6f94dff88e2339c4e689731bba2f1c0f18a38923f247c57c4dfda7d62ad26f4d2c1105902763fd809c9a431e7c8e349c99392210c2794bcf84021e7c94e49c99a422a7c0fd8b8115d64a0c56d872f108a2c3c4138a0923261e5c57c87c916123e2c2508d3319c641645e78d8719ba0ffc5858771139134865c08aeb0e5e2114587882723262be43e48f8b19ce271c5fd8c5b02da348223cc47905f9376e048808d0ccd05ee0bd83e306552f2630f8beb0411174e3f98bc919b2174a6ebc92b129d3706489861e9b730fbc6714c2b891213ec27f856b1bd241ba2fcc5f906fe30aa6a9cd530a1d365649082f6800b1cc40024d8f81ce3b644118ca49b07198493f4d7b85da22c26b5c0870b7d001640f80048b7b1a642de4d618c6e18f46ed8b0c9aa7248c336403381ce0dec0fd803298c3122c6304d438f3e2712696c6910eb934ae9468dff23650d3e070834f19011d6e07383710bda1d6a694c5ff16063264a5383270f7a346624b93aa817f106c05f4ce199e21b3266bcbe712aa430c00b4cd58e5241ca645cfa91555320e349869501b130a617a8c29002d001e0fd836f000e499a630c7910d9d311e05a80f69867288450887a1142930a620991e0984b025c409494586ba0d6c100894488db041423692e2981f0bac4174c0181fe22b25eac7710ede0bda5ddcb0129ce18e40118b0c950342a45404b7da7be178217fc1ad03560bfc17b4b7b936a33644de8b9b0ba70cf42e9407580b601d25b4cc8b16112d6e42888a296a306ac07b4b4f879259aa5a0ca9d0b322a7a59dcf2515dd295e39082f6872f17f417b400380060e5a39cc0030e71)) (q (ReplayFast.packedGroup 6 0x27da2d3c5a90b620324b1185a69373027458689b91c4b0da455a49b99c3e0bb404e8b0d1c4a2b6c1b189b9160e0f544db8c391c8938961208e1e9c4319f46578a72848317dc12090549c3f0274586836b153d03ae2fb873701d517ae39881fb01aa58c42f54e0d81e2254a704c3fb0cd938066a082e306811e361bd87310f19327e31a83a898df0ed416d8383013a2c341b58e011622327c0c08e651eca31946378437086a483453a88891b1226dc63d88ed062621cc6fb81ad210d362604e8cc3161931be1da82db11fa23ec46b88ed06260e346fb82ad031a02ac0af8d8883030ed416d836b13b627644f088d711da218c189838d1bee10dc6b8843502c60a840c080ab18dd380604e8b0d06d620044db90951bfb21045874df1918e0b323a8c09d161a1c1c4f98b08852b02744008b0c80370274586801b139a31c43fe8b390e0a2ad43a88b091a3e1c2c56d401b813a2c346fe8df11026006c5838767052a2c2a6f8c09d161a1dcc2398813139a25cc6ee92f5161237c455a93b5042e02745868c0d1bfb353c54f4df1813a2c346eccd49167136162d68aea99531a3442644bb8976179a38bcaf51a9e2bca10dc7170d1e086a1abc3571b092f0e2dd85bf090a037c037479b85fa1e6a3e3c70b1c3d099e4db892b1872204c133818288431cd455e8421155d0e8639a8abd0bee17b455784930742240c4df842187aa330c55b803315290e860118ab519522acc19393f3092e1f1c34b923283af1c7c75c40c38ff220f43af83a10ebe1d7421081d7066e120c06185e6901719f464b880b17911cd639a8bc31562031c4228abe9b0f0bb45c44d2d8bee37f268dc48b1bb10f0650c8aa70782206c4e689c7119e2fa42cf85a1071e559c099825110a532e644f89fc97eb164c753881a96fb204c40b8ea5051214dc5464619840e0fe41a045f99382218c4da8b6b07f6061421b445195361f9457440d599064eb201dc5f9163e18642288801136a2fec6178b09136e30e42d28f650c6e4f9401d8c45164100ee06a878f00763e642f886950d262df201dcbf50076340c19b8c3da7be179a01dc6150c3a208c0b8803b187919be2c1866f0cb210da2fcc5f915de031c4228b208c3311441f7949d292a1f9430c8b2119722c7c2fc80c715dd32e6228949d292a0fbc3f28619164210a457e461986e2302403582ed108a0f6c58f88b106560ca457780c90076186469844518066361c68d8451161232e41f7949d085a34b431e87e502562bf430390c51a11361e0198aef06c62c840638b1f06d22ae417694d703f6320ca6f9261076635a638294789a5b0fbc62a949488a300cc5778d1b161232e42288845163d11461b48c2f157211444ed4d1b806603ec58f8369157230b637e8b3f9906535a511c36905b226dc63d83131382218c4da8b6b1ae221ac20780a92175283e68f8ade93970b6489b43198b86032418c40eb81d6229c00b49a181c6320c5de497f8a0a1812399c707109635dc8c34727835a389a38ac0991116339c4e688d707961c5400482dd209d1c6e1d387a716391c5667389c7120220bc200816d0796026430f889f133a181c4fe91f10def0b7c09b44ef87fa13ba379c72d12490096b1280248bf702a41a144d385b20ff4ab14379912a18ec31f866d01ee44da1b9c6f703750ce68638c491a363a720e4c41505ea0ddc70086f306b6058619c8b76818f210c0b084f3018e02740e4837306f20c0431e84d3105e20ac0b686510f3e17ec4b28673204e10ac30f8817111a0d922fdc63d0b2630e44958e4310263094302867b1be10de61b985930e4e0de44ec8b3f0cf6390a1bcc3010c7a404c427816d0ca20de41d9881713a20d9442e8889204e17f21bcc2f50ead0d962c989cd138e27446ee890110ba16ac30390dd015603420e4c4f3018e027431e90130b2605841bc8365039218f4809884f13e217ec00589d88bf70bd44158cc924e90d961bc84f3018e027431e816106ca27c4a378aa115461c6c75291d922d60f442fd87050e662a644d08dbf013117ee279863d0e2a17ec3a2c7ab01311c6e4e68ddd171e4b3454c436589e6031c04e863d20260d921bcc16109e6031c04e863d20261c6c1bc85fb105e0fbc1b2837902c213cc063809d0c7a404c42782f5154218f42c9833313963f941ad8a9d01da07fc824471589e618f441585fb8bf626821bcc71b02c213cc063809d0c7a404c42782f506f1031e0b084f30b4a03ec98a884f21b6350c06343658c7a164c0e4cce70796271c6d98bfb120205b432886050c0e157c336889f13fa25fa0b0c5a502c2027498a80fb09e621a4aa9948303a5058626984f30c7a164c1b28161039216a423094bd260d0726941836502c213cc31e85930b4a1c54347882b0f3e3f3437d849700a607243a28767141d1d16279863d02da20ac4178593102625f46c389cd138e157c4808607031619b444f8745149e16ac4fec0ab02be04da3a2c79f0da213cc31e859313ea2abc5598cff0b52278c053846310d21d14426914715290586279863d0b26250c6ee8901139a204c40b82890c0e05843b386050a621404417882b02da062c3cf873d0abe34b4aeb4365a50613cc2d28a231ad2027407d931513fa213c3f48c39191e38347048ab715f60b842f98c2d06ca21a45504e0da62a1fa442780fb09e62abc56c82e10be6) (ReplayFast.packedGroup 6 0xdc404d8ac9052a273463889b9161e0f6ca6f429581362b241778295065101de03b8816852b026c56483b307b6205c587409b8146209c04e8b0d18de2a7c14a8b0f01360d8c1b48ab505da29d45888503137a26d45cd8bfb1eca18dc7c58105181a179c64482010dd6332424b8b0918ea2c2a281c2ed28da027458687fd0e0a2e4c06a8502972702745868b071b4e0f546c68b0901262b6a588c09d161a31bc54f843300d607ec58386eb1b4e0f545848adb18ee024a53ac09d161a31bc54f82ed16ca2c1c37587118ffa369c38285a316111bae583809d161a31bc54f8827137a26d45cd8bfb1eca18dc7c58105181a347c2f38c8904022b6c24b8b090592325a219c2ed00222434388409b813a2c346378a9f052a2c3c05183f70706209c50486eb15d620044db89b5137e27047298c0511da2fec5b5885d10c639947b28c8f0f3e3e2c588803f156a0bb41b88c0d14ea06b424f806b00da14ac2e5809b086a0ecc1db832b05ee320c51292d31615026e1fb809b0866227c1e882772135127e1b882ed0022243424f4a75886e10ec33c83b3076e0ee453a832b05ee032429985b096232c1c0518827013a2c3440089b517f63d947c5863707ee323c7328b6b1ca626dc6378a9f007e2ad46068201020a02745868c89161232ac769403f98ca0b8401f800910a91bae14a8b0f013a2c346378a9f0146209c40089b517f63d949d28f8a8d7f29d46f84295813a2c342d393d08147028c7208b0f0b4e02745868295153e20044db8c39188a39d456440a39c822c3c0518b07052a2a7c3fb89b9136e30e440b83b31906393454f46a58afe1afca924641a7be342a2abc4c509162e4a28ec2e107e226dc4da89c111da2dac4318dab071a0e3c21b843504ee02c417f420d8fca02fc08286611a0d06d61778371082a24346488dbd06b5028e28e809d161a028c0da90eb1c8906d6051851d013a2c3458887071612083455a83691c9237f2051c6eb15d62c4404e8b0d01461c3438386a915b62c241068487156a2be41b48b7281472c440da809d161a1bac57587fd136e028c3f787f10d4906d63b98dfc81472c443758aeb0a3a027458687fd136e30e44e088630c82028c3e485570b2a16442cb87f3136a2dac4768295153e28240da8437109606ac17f840f071e225c56480f706862ad420a87e4836b26d45b5809d161a28241f787e5156a17e472b840f112e1cb407b8345040a06d458489751c71155e7528dfc81471904375809d161a2bac3fe89c110c626fc42e89b519b226f45cd89b7180a147414a8a9f1622282449682d701462ad48f982e31c5e0fe472b8d21035a4374738867908d621342ab4e578eea37f2717c437109606b4690ca6d1ce1028e04e8b0d1f36282410683711612028c57c8c0d0fca08041f780bf080a10dc21a884b0aa206ac0d682a7072d028e1068b09013a2c347cd8a0917b6028c71783ef06b60d640768201203e34842024e2f886a212c8e082f70bfa48141538404814706ac0518436922b06b44fb46419622169c6fe451d8dd60a547228077813a2c345758a090b4e20041e683cf136e301461c88130ee6103c44680770b5213ee84f85b080ef2a7c2d3809d161a20044db8c3910260dec1e68a09079e1dcc02d8939081e223417b89bf10ba3014230847108d62b6c4fb804d0e6e06a428e81b30012034432085f100ee12cc27d451d9872204c3b98877235e147469846eb9c822c3c04e8b0d052a2a7c72b8b090e0e38bc4db8c39122a2b2417786eb102d245648a8e2e9caf3904587809d161a0a5472c83d5136e30e472b8c451591395e7208b0f052a2a7c3518e569cb32a7c1208ada9caf252c61242d18d360b4272ac721233139463c4804a997720941d98c188de71bcc286481f903e32ea727c825197732ec1318ed8852b0a54722cb0f1c8321045884e3d85be1cb214ac09d052938ee0b183129c73121c56d42af96161a14588864716161e8441690110e9e29fca0582af08921434491898087870f0c9ef4e318bee2f0a717c09d161a169c3ff4e1f8d764cec13481ba9947537438383631946502a6c9cb0b144a20aa0acc62b02b1317e2d3809d161a317c57c4a4382de0072381c649136a2fec5b591ab14690a5658685a71c95083610683731bb60a5410b8d9315920bd41b081a5175e4d0c5218dc30e06478434c94ec9b270a546378e1e852b20e4106c2171c5e2b243de8841253a2c3c58385a707760a544db8c391b26467c5858767041a290c2b782f89c5f1ef499d4e0b87e20ed416c89b7136a31ec4768b6b202a3664767831324120e3c0668189027224b445085950e592f0e7058bc29c4b0f6c2d14b6995b602745868b0916d23b9438584a10fde03b4372820106de0d7a70fd355153d317662e80da9b770bd45ca86358c6a0ec26b4c59d125915e616381a70af2005a53ec2d92355050613482630282005c28a92a914f926e62d382948ea30c942df45a7813a2c347128e1f0b4e2c1c0fd809d161a0d8c17694df076603546b485028b4f387c1b18811013a2c3435185a70e0a1c343838adb161226e455a82ed0ea2024c9aa8c89042e45940d1835725f6345c00b832b25ae36ec1f549b9813a0da458645a7813a2c344dc8aeb1c3e28243fe89b7137e31e46028c3910ba45ac72d8773102e0d8c1d983cf0862169c02d84711272))) (q (q (ReplayFast.packedGroup 6 0x42b408548758af6005a3abc2f517111cbe42187448e2b125c2744459aa2e2bba1bbc69d0eaa07260a283ae806321141bb82f501420114063931503922bb4500801b06ee0bd41c1884315de13cc65f84590062476440b916b079e0f4437589db19ba520c72387c929a11bae3278098806327344e38cdd17f620bc1f7835b01da00c422844598796339c6d98e27138e1eac0d68bfb0e2a10b441741c9808a031c98a801b06ee0bd43fd8757102e273466e84590e8a10540e4835b11ea2ba222cc045018e4c5465f882705ea011406387570e5e0ddc6d984590f3e551c34890bd0efa391c3754757818e0ecc1e58757153520360d58401086d1f2e230854e8f67213c568457f8afe026a3a2c4f316591b16285850514ad110633f89bf10ba26dc4c4899f081e105c3b585050f661d22157c8011382218c4df885d136a2fec4db88ed005607940f18441055e1fa46178ad5008e2b041da8df71652407409a8ff310a6105c5184441936a2fec22088ad0cfa2c8ca4a8c2e8883270443189b517f626dc63d8593133a167c2d088cb109a2144447844115aa0ed475e8313035a034a220c63d185e20ac3a29494855f26d45fd89b70d4627cc10b871f0eee18f4617816d10560fbca47879f0cfe1e9c37d892d0fee1a6c34c8599133a0d8430f810b1e5e2b1a14ec3dd04c6082214cced91785097e62e85be832b0a6417e80db27be3a2c640819502e5095e1b591a684130b5414e41e994aa1de45a781ad132e10041ff907700fd028e17e825e813b0ecc98d843d0a5606b417b409b8b8625e424586c52b5901061e8880c8037006c0518827013a211a00dc09d161a006c54f836b01362b240518d89136e26d463c8c7b17f64a440208b09074e2eac33688bf03d219f4157873b041210143cf877f0896110416e81e311024bf412b444b8d3e27aa220c0a3013a2c3400d8a9f1b1226d45b5820924fa2ad450489b717f64a440208b09175607a433e836b1da61b7c57c809b15920bd424b82af0e0e0e9c33689bd1736301463c844b115a0b7c4268b31087e110456d810b0d662f441868d8488972824225884d1466029a36fc95305be35a2104c2af0e7602745868041161207a4051801b153e36244da8bfb25222eac1d389bf10ba26dc63d8c79102228241048ce517921c1c33e836b05ba078c6a092fd21ba375419ec53714a9082604e8b0d00822c240f487070146006c54f8d89136a2fec9488bab074e19b44db836b0c860824004800d228a0c3c45542098146190c04e8b0d00822c240f487070cfa006c54f8d89136a2fec9488bab074e187c5f58b6b137a2e6c1b587cb105a1b7c10482d911720cf405ac0b510a91f2e00d8a9f1b1226d45fd80a300822c245d583a725220ff45e447118e0e19f41b592fd0e66079416f88291baa21342208c9a855f02745868041161207a438380a300362a7c6c489b517f64a445d583a70cda22fc4de8b9b136e262463c809b104e2c2c7828ca11b460aa415741e98146006c54f8d89136a2fec04d8ac9104e2c1c3888f8b03d220b41f7839b0f951e1e10481bd001a35e20f4c0a3160e1c44321809d161a006c54f8d89136a2fec948804116122eac1d3861f112e17f445789c110c62dac4db8c7b01362b241b588290f422c2c3488b77156a0b6493e88b91ae208140f490d706291c460208b0900362a7c6c489b517f6026c56480a3105e20ac78283ef0f961e7c58582f526521dfc348875f231a05041d585a7a6360c7639587868083006c54f8d89136a2fec051882700821f2c2d38f8b10561e7c18e89c5160d1baea27875c863b028c41385a71f162be402083fd07fe0274586801b153e36244da8bfb252226dc602836b063a44445c2861f1b02225c06680f4863b028c04e8b0d00362a7c6c489b517f6209c2d38f8b10562be404d8ac900821f2c17a83ff07de4a444df885d19b226dc63c8a0915d62ddc5c4869b0d322c2c6c980a70f4e24bc33685fb15b65714295831d29da35722fdd0df0e1a213465081e321ba21d22d3c0a300821f2c04d8ac905ea108e1f792ea869f0bd45bb8b890d361a645a9810b26a20d82020c0a300362a7c6c489b517f6026c5648c8f105e2be431b8041156a01de08282f51fea179c26093631fca0d84211811d069e052c819404181460274586801b153e36244da8b6b24fa08044e0886306d626dc63d82d91ae222e45fd8a7d191e2be4416879f18ca2d3c948809b1592282442a8009016a21c44968aeb0cf617b470a401b81362b2417783010146010455a87cb00360f6c360809d161a0da40518aeb167226d44e08bfb16d6218c9488ce9105a319403b8d3105630ac4444834701a2059cb354347815a17ea158c8930bfa435c158834680ef1fcc03b42959a623ac403bc59710a9006e04e8b0d00822ad41b480a30f960c045048b0f18be169c5758b391b96345400d8e53136a566c03b881717f60f3463282948b4f028c02087cb161e317c04d8ac90a070bbc9d3939d0a924994360429594e22a32020c3710666026c56482ef0602028c04e8b0d052a07ec5838041161e169c40089b7137a26d461c8b9b17f6336403b85a50482272441783ef0fca3ba45b48af880ef01dc5874041852a07ec583837101362b2417783db065622c40648aeb0a0626dc60285b1008211c468f8ada8a0702743888b0c852b) (ReplayFast.packedGroup 6 0x2eec3024265a7561c4c01240fb8d221edc3be875d2296074407d81bb02d7086494240fb8d221edc3be875d107a03ecad287b30832112c00b851f0ade30f207dc0310f6e20f41c1884116560eec55e82e107de008c00d8ae31432205c4e689c71bba2fa41c6824504ba2c5cb2b8b8f15e617b49ce85e1154e2f2c0768e5f01f605ac58f425d8efa2a3a0e8c0310f6e008c00d88411656069441e933b1fee2b4457983bb102e164c4e68ddd0b5211845df834a834b00c4236417d8efa34b20b0c47b08bd0246032841505ea008c0be808d01220d8477582bd043e0ea41d888ff02de007a048c10502fa008c04884151b760b040b0417d85ea008c20a87fb034a36940be41a5a3c2069464f406580ca1fea0b0cddb2675019620a82f50046019431a83a880cb019420a82f500460694160933b02c2376a0d2d1e104de01a46de4065882a0bd4011817d04ca01920bed3c710d10196032817d267606940868844834b01940be933b05ea008c20a89791a7e0d8c0d980ed034a20044db8c39102e0ecc64887c3033a005a0d2c0310046006c50c8b2516022eec2cc8f8f129e33744958dc90c0e18143b88741125a3b8c05b86c482fb00c417a8023082a25e469f836301da006c31b81bb06e204645808aa719ce273466e8f8e8233008c00d8801136a33647c78d4f1539019620a82f500460694032886903a24c42032c41505ea04641b0817d00ca47820bec11904ba05f2114c0230036446c57a417d85ea105408c884f2676069400b856d02fa0ea40b78ca7045105f6427933b034a005c2b682f5082a046479a82288233105417a802309ea00c4076884f267618dc595841505ea008c0488dbb057a096c69f836302fa33aca768dbd02e204620bec023082a02446dd825b109e4cec0be83ed1d321a4c0858dda82fb00c44278023082a02446dd82bd1a7e0d8c076933b0c6e2cac0be95710233041408c906b1606444457a484f834a105417a884f12c226948f082c1076126960118dbd00d205bc76e86ba92c3105417a83610f860b12427c1a5082a0bd4011884f10d30ea452183b0909f069416088458f86005a421c2df0d89069620a8023011e02343fd81a5033a36ec99d8c290bae07643eb87d90d911fee17a84152525059617e81648c4700c431141418ebe05043ae422986b60d846d782290fd91f2606b8c808e6b1ec4306c5d5134917ce9128b0288f33adc6c08461019211e461082fd190111e631b860d0b9e125c4dd84791901177e0188b2b16064fa426b85ce8b7309a42088d9e89e71ef470c44d3806228645688b25026a04c436244bfa73a15243608a83274a499496d44558e0a125c36b84f9106211844ed8ddd1bc50df62fb8c2a853b085c0aa868f2a89054e20a829d083a006c19989f11552540ca8089cd28f23374638870510020d8c1be8a991a3e01340a98a9d182243bc91280ed045643242fb8a9a86fb0f543858aa1140643ba14eca971b362b4a11bcb7705ea075464081510296005c2088361043e19ac8e785e082472cbc2f6812315820bd47fb8e05020a2ddc2ba845b03aa036c64090d3029619aa0eac2f503aa52041b04123965e1d14510836902462c6c11b8aab05b20dfc4db8c7b1312095c1be80c901ca0c54503831318ee07741d983c91ac6209400d8ed9053a082459482450cfe24b42d0899d0d8a103c3b5874c86fb2cbc3a2836906fe43546ba837c86ff20043a2437d965e435476c8275244611842f690d3046e2aac0918b1b0e8a0da451089b5137e2dac42e837d05fa11547c2847b08a62ca4076810315ce177c4e58ba10c6e19ac2a88a8886fb488ca178b2f21aa0564911862b0c52048c9ef848f1902052ca5f423785de0f6c3604123824605ce1ed84be82471d141b485ed15560b6440089b718f6048c06490c106f9048e3c78d2d0bda435491186290c56120c17e815927be4f0c640814b02e6048c0908237116d0df606480e5188220942dc894d12c21b1a0e9c70918d103ee33e83b507e222e463988df035a31ec49686870b422972063c4a10b3234d2022ca310c1100c642184f3108a01140638031109e03ec5c18a9b212a0fdc4ec8f65191e18dc0e9905f0be6134a07dc031109e21a41bf88451c8e01141be80c701f62bbc56b8c450036273466e865329062ba2397c02300350c5e12583168baf072c5dc4271812e3722018c7fb0e5e09c454f89db11c2337455a80310bae2e0404b40318bae025c06380310e6a2a34504931515de1f246a68d111536586ca684ab5992a2a7e5048031151a175c0e99306951b2e0c98a801b19be175c0188735108a210c02284f3012e4a0253ac8c5055129c69ef93c2943f0b6452e4a09976228240638270941309c44348a9b262a006c01887350ff6339c4e38bfb251a1cba4f5c7670a0225f24e4c69704d227fc2a094868baf210c2eb49b9a56603da2ebc845008a031c5c18a01262a006c39d80310e6a0e0c2798cbf250233944ed89d919ba30e4495881719ce0ecc1e683cf15360bbca4187c9147e2ba43038605025614c41d58e2b05ee0dfc213889d12420cac0bf80d9026e10fc078850f0ab6175a1bbc7f706ed11563fb82fd08aa52224cfc75d16921464505806e8a9b16ec50f854d0a7e1d72018cd7d006113d68f08dbd00d205bc27a497983a218d478b48af913a0bda455c2f51466)) (q (ReplayFast.packedGroup 6 0x3dfc57d417586d608ac3838175159508ae1b18b1321de0f5491280e31a122b7c076917a82eb1c1c7ed8a0d1f6e2a84115824115d9054e5698b19160632645908da70b321c1c33e89b5230e467466c81dd05b64894a538aa901da0dc40718f1902ea0cc209fc13f0ada2b4c5818599043104fe0188b2b162e2c7c58080ff0cfa04262cc8e8c81bf00c40a28f3902b61e0c3c087671082030c3db80230036037c0848b2b162e2b4458f8813077619f44e689c711ae2fa409f80ff157a30041f8859305160e34579939d04820914b2b413f9a3e0742084c15b0046006c084856d143a2b4c58c8b21157e04fc10c8da71f4e16942d0859f136e11841708c7b273a2aa41da8a5c827f2b4c57a859304310426011801b020a042466987f901c204fc0a985f11fb61ff44db8c051872204c58c872315c9054e0828ff51f6206ea09fc5ed01ca3e12084c10500461f9460688390b961d9495585e681bf1edc4208f39028a1fdc34f869d02121d4c3b380c300461f8c06f8661107a15ec1f79441096e042c06b8c81025605bc48681d119a6054c7ed836b2cba399a084c109027e1f2206fc0310eaa1a7434f867b028a3ce43b3884101861edc011801b002e09ac5958ad316322c843838dd3157e0b84a1989b718f224b497a859308c22bd406f922284d7005c3aa81451e72030c3db8dd30062008c00d87671026273446b89c70d3a1a7c3fb867b02b609ac58b8ad118022af4145939701ba04ac6ef426b8ece15b20dcc9cd18e2135a0a2cf390ece030c3db802304d606e45cb83ed0fc205142b683d98d2e13d20a2c1b90fc21edc79c83ed172e09ac0ad87671082030c0118b19157e05141ec84f516410f6650e85c70706008c00d827f1cea2aa21bbc92d0d0e168472a427f86d21c1c3ff89b718f24bd433e86b11382218c4da8b6b12560b640f181e5125a1a1c30c85a1133a213445088cb081e0b342978d6f06f204dc304414583723ce43fb869f0d3a0ddc0a281791bbd06e6018826b0f023ce43b388410186008c00d81b90fee1a7c34e86970eaa0ddc0a283b124ca0fbc20a89ab179615b42a88801143a2c0c55f8b2107b229920dcc26b1e72056c3b388410186008c00d842104fe15b450e8b191606326455f8b211f4e16641b4867d0e0e369c5bd9187233a26d44df89c1094a06e41728cd910ba218c39092250f120cec39982f68adb352426bcb39156e369c55c427f884209ac3b3884101861edc011801b0e760bd499d841504fe18dc3f0856d09ae18d440989cd19ba31c4400836306b603b47c786108c6b21043b3826b0f6e4cec13f856d0fc61f840618b1916423e9caae846124d1135e31a8b1916062c8426b83268c6b1cec6a48813139a3374795861195f6369c676456d882a0bd45d79292884309ac3b388410f6e008c00d87e10df2125c21089ab107a18dc4f9856d1e562c0c6ec8ab28adb253c4818c39137e204c30844218f6e008c3f086f9092e09ac3b388410186006c2ba89412676108422fcb0315ca0c9c48189bf07aa2c62210c813139a33746388b39092610848b1426b80620e0c79c815b0f021d9c42080c30f6e008c00d873b16562c5c40989cd138e274446b8cdd1202217422f826b0cf619f43408b1f0ada2c045dd826f0c0e18d438e8ae320da3fa451d463580621edc5dd8de5160115b601880c3162e1edc4208f390f022cac01187671026273446b845f04d619f458f867b172e1f8427ac9c917ce005a22fc03102b6008c00d859916020fb422f828b05de28fc1bb87f8851700c455e859f0b42164c3f98a1926320a2a22fc031157a167c2d085930fe628641d9926505172974553426b80622104595802300361d9c40989c712021e0479c87b71d1a0b5c14583ed157a0b64553926508be09ac3aa8bb288bf0ebc095860b0a022edc1bb8764883306ec41c8f1e87db4cec70f891f03750a2e018884116561d9c0118e8d05ae006c40989d110ba271c48089cd19ba0e0c79c815b0f021edc39d8b01177609bc303812b016e0a2c20a8c9107621f84932875507da2c7c33885cf0a5a129451d43ed80622a9c5dd8b011656008c00d87150df10a2e018884116561d9c0118e8d00362eec3db828b05ae3ce43c08abd05b22a9c932837717650b06386912685172edc4f5844a84cb12fc9d3425d8ee6060a10ccb21157e0a2c58c40c18d021a0c06041eb8e6e367207dc03116022b8c5538a47162d030e061825d04d21edc3be86910eba03ec20c80170a3e0e0207dc0fb02fb1cac85e40fb8f6e1df4348875d00463b6c2b8934a81871a443db877d0eba097401180c30e521b2467c90bc81871a443db877d0eba09748a581eb0e0a1edc348877d0eba030c07d8501108205f4011801b0ffa26dc61c892b0c0a1664a2d417d8046006c64c87fd136e30e46228f9681871edc348825d02fa20f4a2c87b702fa20f4ad2877d0d221d7412e82390d921b3480587290186513a0bec77d0f6e1a443ae80230376198410c8edb02fa1ca485e417da2964a1207dc03114321a443db877d0eba140435180230e7603ec0be8af304ca2104595826f12b624146ee89d116fa4ed2132c7290046099429d85691a061492132c5f1009a13f427f84b71db503ee34887b70efa1d7407d803115c61404011801b16022eec2cc8265163e34cc6eb826f8062008c00d8b010b32) (q (ReplayFast.packedGroup 6 0x5404187b702322cac58b8b0126322a9c33e8599102e27344e98cdd119e218c32982db05162b8c3d983750e6e01342fb8a87267504660ab80c3108204fc0418121136a336408c41219002369c1b58aa08233055c011801b0186210409f80150106037c3db822b009a17dc090875d0d3e036c08c41218e6e048429e887c824314942b4963e823317dc0268023003616fc2e084850c660a4c0bb8363024203b42f98d4f18220462115c1831a9e2a743298a9882af008c00d80c3108204fc00a808305e2055c12086c11fb60ecca3c8183aaba117a0b2cda701ba26dc0c18dc882af00c41788b2b160200c412086c115c60ecc714865282a70f3c39340dd8ee637244be89650a5a19c205dcf8f0b3202cc83688d1120a181a043c0870555020e0188b1f1642353c55182f100622c7c12086c115be0ecc1649478802b005411580150f6e037c0ab826b02ca04fc42080c30176020c34e831b1c0d02ee1778b971356005c41e92130c6e04ac0a982291632256c63881d681071edc06f815708961984041856b1879020e3db80df02ae005401188410c5a198422580c3010619742f084b70ade02ec248854f045d020e3308023108218b40ab80152ba21edc06f844b01860e04041806f01ba08be93282ef281a0caca5a822f0fd9020e28a854f0af6138c04142ab9ad636c42e0401580621edc0ab826b070605942e3813f1082030c011801b0e762f2c1558c1500622f2c61c922b002a339c55140159872204c40b8c3918f2008c00d88270e760ecc1e593ff079e0f344f8946f0ee61c1c027840f13460be416b82e300061064535883d0d6600544d5846b1532360c54d42f98e0e1ffc4da8b6b137a2e6c4968619133a08147848ed30ac61ec2155c0311796287458c8b21157e2aa4383867d05b21ffc4db89b5138231e463d892b125a1a1c5b5886325fa168430c81b9079209fc52a85310a6e1acc0f1899d109a22844658379059a18246b78136837316842c982d916e2078c4ce88cb1d7a06b452e41578062059409f88410186008c00d873b02ae06e47608bcb196228745698b1916422afc18f8aa9076a1c1c33e87ff16e226dc4da81e311da24b45b5899d071a1864a8d41b98556030c420813f02ca055c011801b0372075c4db8c392ab219f45698abf05c224b42c9822b15e90aae0618841027e05940ab8023003606e40eb89b718f230e4aac870719a23114115800b158908ae06f80c3274e09049ce8549121d075e6d3917e83a30f5455741b996322b2c0dc8c4482af008c00d873b03a2055c0eb822b15962c4c1dd94791a3e3f6a115c36f045626dc3fe8da70e1a283a115cc392ab2311433e83871589075e58c8af50b260b0468f8ae483a3008c00d81d1143a2b4c58c8b2115520b6c1da87070cfa0dac88a87ff136e31e463d88ed125a1a1c97e8d5f0b2616840f1899d0e422304444910505550746a809509136e07445898aa106d6347c7ed8d6c83a30f546a78d1f15310596018813f1082030c011801b16562c5c0b29319186e23ec145826b0456075c0e8428b80624c6440b89cd11ae2a9c58f867d14322af45e582d906aa233c0f181e5051626740d689ee84d71edc99d85b9037508ae01888411656059498c80c3186e23ec0118b17027e006c115846d1fed08ae0188ad12632205c4e688d7138e2a9c58f867d18022af45e5828b07e22d3a0b2c0310046210459580c3162e04fc3db801b02ca2b4462283bb139a271c6ee8be904562b8c5c78af302ae03fc55e83f1071a0914b2b939c82af28fc011836f05da28cc0858a9319020d6c195819f02ad08ae0188b2b0482075e0188ad1188a271c58f867d15e6164c68f8c0082cb00c43db81650c6e20f44d5822b00621edc0b2863726762af409f8301004621045958b1f01862c5c50c801b03ae0f3c1e682f915e6164c5a6877304d50be601888411656008c00d80c3162e075c1d993ec83af00c4177839082cb00c43db80df05de008c4208b2b027e2c7c0618b170036054c41e933b13562af40b2836303ae2b8c17c8391902e27346ee8b8f04ca2bca17cc03106020ecc1e783cd22ce2bcc17c87731699059601887b71082030c06f8b2b00460bbc0a9933b157a04fc225883d2bbe26ac1f78301163e2c5c00d8165102e204c8b583b3079e1dcc36082f98062286420785510cfa2bcc2c9826b008219c44fd896684d719f4384960d11ba0b8c535416580620bbc011801b139a37740b283b30d822bcc5c7822b95c6075e25b8e8882cb00c44e98863139a3774177843505960dec6a88ae3171e2bcc54184bf249a17b43a841538046006c0dd841904d2484c1d987610256205c28085ef0c1104fe3db8023027e054c5cb871f07b1054e06f87b70d2e0be40b2871f02a5065e457813682cb037c09f89ff0f6e112c17c86971082008c4a0871d1aae065c25a89ab25560bf40b28bb30721054e01286f8827f037c17c87b70d2e1d7c011813f0b9601b495581d6828b00c45958ad104de17bc622413f8d2e486206fc0230f06051406f87e10a8224f42e58bb481bf00c4011801b018621043b3814501be04fc1998f3902a628645958b1715a22c7c5808bbb10260eec33e85991b92389c4e689c7119e36444a781ab05d23cac7c7817581ea1294428889882a704fc1998153102627344e88cdd18e221743fe880102ea) (ReplayFast.packedGroup 6 0x19c24b8c4b137a2e6c25786e480cf138c1098363020a061c87785e726e2385c62594e300ce006a045c36309c604140c390ef1532158c1af82f501c2067c0e485e7011618dc62589b517f6322c20d937a83930fbc27180e105ea1fdc54c8363020a08c40c390ef0e16125c25e8337017e538c7d18aa51c063daa0cfc3ef06c6138c082818721de1e7c2bc85e70aee312c05f89b5183a538a0c3c2171a020d7c3fb80e109824da42bc85e682ef138c1b185c7182200940bb8aa3030e26d41ea8aa112aa27120c3c5c709c60d8c5fd8cd9030e173c2e8849701da0d7c68082f501c21efc64587d12711061e27183631682008ca718c8b14f620ba0bbc5c718963b944da80ed17f633641af8d3307de2d046478c068113171c60884e30402085c877808915321c2c25087fd137a26d45cd84f08113138c10b8080804b138c080836326f20d7c01290ef06d6138c2098c8b13b631c4316836b010100962e384e306d604041b182171a024de41af87f705ea0554a7183ef033e069c6458a9913b631c41ea8aa107a61c6424b80250112049630e801a81af1c2c62584a1136a3364879907d0f561eb4092408186c6138c2f790ef02ee2104a71804d0e6e347c6088a9d030e020409089b7136a26fc6028bfb19b221741c28aa50efe318c54d80d703d613fc04787b908f64324225957081af15f450d408193e216e406b8a9b154a164478288051fa6276c07680b319ba31c486380810ff9061e68f8a9d1822013439b8a9719160fdc4ed89df19ba31c442e8da7154216e454d885f203e125c07684fd168e15f477a417782ee210455541778be22a742fb8a9b0b2230444f884e306660d8c0bb8aa51e0a20147e989db13be03b40598cdd18e2217486387fd024212940408a9705ce213444a883b01e902063c784a505ae1cdc45383330706061c0d980810d8e310c364847d263622dc2eb81c8810301343498fc30f760fbc20980810b1611520bbc5f1153a17dc54d85911822138c39b88a706c6119406b8aa102421c1c4e189b7136a006c6028cd9203e03b40bb869f0d3a054423c879a82ef0bd43bf9541002e104c1ad40d78efe013439b869110ca42f462181ef08fa4c6c45b9571104a035c0bb811e88cb1dfc41385f1153a17dc54d859118221cdc54b8c8b07ee276c42f8cdd18e2407c3fe812101da1b5c36a869110ca40fc621857303de119416b88b701ae1a2a2f7c431002a538c2b784e31a3e17ca218c5ef003615bc87784e30862553c0489509136e312c54c8d1f0c162a72218c5ef00362a942b790ef09c61844a718f070c7a277c6d9885d086219ca308caa5012254244a789b70c22347c316cc4b15311846a8189c712022a5c00d868513e22a745a08c11064e59344d68607094a0b9c3b787711461182eaa780912a1254044a794790dae0c9a2f7caa50ade43bc271802329c6553c2f785f388522a722f7c1051a3e2a6438587fd137a26d45cd8bfb1e4629fa050c71f19261fdc05045b99a5a12242fb8a0b194d15be554836b04d50b162bb82c50faa0b1c1b044c78bce15ac68984c68ac7041474f454d8fee1a6c10f86990a5d15063498695021514be08583608a3f4f7c3e442af876a52ba018c031055d14560189078878300c41e044f580621c5a271c031179512d60188bba892300c46b0446d8062300207fc03101fd117e0188a9080f300c403c4421806242c220cc03112ad011e0188046869700c41a541f3806207ca1f6c0312ce10f6601895c2879b00c480c43a18062547a1c8c03126310e1e0189430870300c4a2a4085806202121bcc03120e90d960188d26863700c450c42f980622c92155c03115790a2e018884684d700c4595425d80622b8a117c031160108ae0188af2831b00c4553416580622c7a0abc031162d04fe34b8e9081bf0da447540dd8062005442340c3a52205b42fe40758b22205c71389cd138e06ac6ee8cdd17f6316c2d585d120f63394027c16d03890056018873b104e008c00d80c3108204fc00a804f1032046450c8b2b162e2c7c5808bbb15e601d46f9815301ba118406f8de28233209c40c80230036055c08c8b1916062c8457a81831b4e1cdc026801282af00b45068a11140228143838eb6823304645778f9315d22cec0b28aec823304647db863915fa369c005c00b136d04666a7800b12ca26dc3398671100210c440b89cd138e0d946ee890111124ed430289210f12110c80140758062209c40c8023003628645958b17163e2c045dd8af301ba054c6f98ae30e6e037c9da846b0232259c4b28cdd187224ac325916b00ea09ba08cc031143219c42be800b009a253c49a84f881bf250c6028ddd19b225944e6864b0ce245ac02040838c0a182c0c6913a809f04fc00a80df1082030c3db8083087e1a7418d875d0a02055c011801b009e2c645818c99164216649d08da6809f008c00d8d4f0456013c57e8aa30c720462115cd4f0046006c7db8afb154204662cc8e990c0a4e7c26b404f8046006c413873b0e0e19f46d39479136e0f3c1e68c79187233444098119009e1dcc74c89a3081e15341d0836900060be20abc0310d3a1d7428f85010042008c00d8b2b162e2c7c580826f028a19f42cc895b120a05044d588cf13a20b5c8e94119936e30e4409881719ce4ffc54e946f04b9020e01881570046006c0618841027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x458476c828d044d01ee14f80170f6608ac17c831b05ea0f642598101031a01ec1b18fe506be08bc10785991c3630a202fc7450c7a0ffc41889d912562784431898913b637ec46b87b3045619fc18d808f00be0bd4259818d00f60d8c0cf816502c209742fb80eb07be0a4c4124161892a1c241178e230402158a03dc8d70cfe00045a784b9081e228c4ce816100f512ce17a83db1161017e115874500be065c40e83db05de45846ff926c832f0aac31e831b031a138c5ae8001169e267420741619086233a03dc07b0e9e09344ce86090dee233a03ec66b0d460fb411580450cba1d1417c876d0ed619fc34582f90c7a20ac4ec892b0a1201f43d9831b0c0a18240b085a1035a065a0b0c2f90a12154431e882b266a27642c0892b1312097430286090e9e16640958245045e0bec98d8529075e1fdc17e84b302c11a2e335868a8d6f06b40d583968d1719743a2863d05f21db418d8c8715111a0e17a86828cd7197417c876d0cd61cf43a287a90f4e18f418d86091256259454446839686041459e8b768cd70be439e865d0e8a1ea428a87a70f3e1a8c1f680450f6618f43b6876b063604ac33583ef08020e8462a8a250c3e063433088c705ee06b41e486830c0a257c4318ebc8d070bd418d8599133a2ddc11781b30a9a4782335c7450c7a0c6c41789df10ba2a22330c18d06c602841c340458cba1d14330865d0e8a0fdc1c1863d05f21db43b5867f063623b4495866b008a1d0c341868a808b19743a2863d06360be43b5876d0cd62624495867f008919ae495863d0cd51a2e30384d3207d1a0e3f98603072901163a7860504a2167c022466b8f4e1ea439e8609026604c41cb46658872093c1664445925623b48548131088919864ec8db68cbb1a8c42083ec89a71ecc17384d28caf24ac32e85c58a161812167c0972626025c16780971c26195c9a78841164e02442e28af50e5e025c31c809115a62c9c3b6876b143a16643fe8eb7136e11ac32e45c58e5e35ec5aa80e7052e077496c818327ae17dc2e2465d925624b488d82e71461196e112811e8caf1c1c9a7463590462e62319c8f506b518be31c867f0b320f5438689b7136a46744958cd91b220ba485490df0d8a01121bbc06506ee20dc2d1c9ed09571a6c5f64377a6aa0192133c5550b3212ac48b889b01ea41b4303406580ca1ef43978015154a06340c388411552200413389b71872542461287130d1e1fe467f82fc80cb00540324067868208146bb837680cb0634551806515421c1c03388411552078604b8e2c80cf019c0c6406580ca0782218c685240a4efa1fdc6850f462fc21acc1f904110786420818d030e3144554406595460054552818d13e21cbc1c18841155210c40328359152a1dbc3b88b39136e26d44df8c3916d6217440b83cf17aa07841e8889d0b461fcc4ce8619040a0d041fd842b0cda18ec33945a3925608d487c82e50d8a020a1acc015031a2aa42188dca84cf27c454e8c1104cd0d3689e8016853b20040c642678b3226dc133876f1b91068e2c9917d102d024e38e82ed06ba0d6497d834d0346345c00b832b0822024c14e879528090a761b789f3053a024c96b806f0f3a0f8c2d144e78e1a139a161cc0d05861f92060c7ef01810ce631c833883ff19340ff405d85b201722e9c69d133d13a631c84e880030b7400040838fe6020a1a9c7f10ba505062258140869b0d341a941af86e206ba2ffc5ff0c6518b62ff866a8c4f17fc317401d8bfe007200fc5ff003d14a62ff85288a4b17fc292461b8bfe199200dc61b0035185630a801a8c2f185c00d4625a976006a0a8c1510035051e0a3801a8c43189c00d41438286006a307c60f003505260a4801a829f053c00d461d8c42006a28bc5170035184e312801a8c23196c00d45218a42006a2fac6570035148e291801a8a37146c00d40c18fe20302038c64d00e1018e16d806283ff16640ff4001800217d215fc2bf227d060e0c1826a84330864135436786ce29f2305c6b714f104562c9811481e703cc70644e589ca08aa0dac72b116d026e262809a8047008c0da45f38a6624221abc59312fd0d4e1a983568a271c1c8c340298052144a234c0e10f75001e3948006805b00b423445ef86f625aa2a5c71d0a9517ae0168a6c805700ac53543d780da0f5a2e4c02d14b110ce1b884328afb1c9440742918d220a422bcc69926d115de17a8b948ae70dbc2e444ff86de58c227ec737114d13c61ff8a6881170dd404544bd86f617aa257c7bd253911e6841831a85f718a4897415985f60562164c4cf059111963e7874488ab1a6c6014047802a011a10ec68f0439106e877816486a3530417c41efa9c61d120f5c9af063507262298bf2833f25540504177842e01340bb418786d6019a045c105030d022697586130ac50206361882b0f3e4632033c4e306c6019c54e8c11011200940458a99009a02040bbc1550e4a3404abf895c8117019c54e808902ed019e2718363020a347c54c818721de1c2c0458201042607243cf819f25d607ac17a80e117362a5c373849700ce4cfc1fb94e28393138c04582131532072497580e103de2aac7c1883c83df138c54c8363020a08c40c390ef011607240f58b9b25d60bd454b821304021c2c1fb8da300ce2a9419b8f6a83d726f462541c989c608041b18105030e43bc38583ef06a2) (ReplayFast.packedGroup 6 0x62c12981bd001a31d46d187090951062e33689230cfe2ea46bc800d08922f2463a415f8c7a164c7e9412d8222011417c865d025a164c33f91030b261d1431e876d0ed619fc18d85ab119e256c88d815f0972228c2c988cf12b6276c302911b0e7a02ac09b818b106504b602282f90cba1d143b6876b0cfe0c6c096822f096a1644467896713b64a6486e8d65105504b635183ed02221ecc32e8767070e04b41f7805f07410e1e40e82ef116a1fe431086130d3201bc0a880d907ad04b6022865d0e8a0be43b6876b031a04b447e89db0407063418d882d18ca071c3cf87a90d6e0bdc3309588838f4a44512882c825b1db43b58745090e04b2097c0770a7a10443e0854d218504b635185a5069623846ee85c70636417451c85b1019e12e423b8899119a022c155812d059a0e1c45c868901ed04b633f824d03c6080c0e341118d46011417c865d0e8a0fb43b6876b0cfe0c6c27b812d0c6e18f432486470ab606342bc83f7025e235c1ca840b0cda093c467867f0b2e16542d7805b097224a44518d79027204444c745af8b2a165c33f83bf20c20e340f188f1001e26344948d788817235c1e8840b20c2078c43d439591ae19fc3d488cf2046165c2d7412f831a0be418d88ef131604bc1c68395077e3592097c18d07060be418d824f04a219b443d83d1019e0efc1c0812b025e185c092845f0c2610fca7e8661227d15e60c687450c8e192417c867f0a2a15e21cac3950e9e04ac28081248b5f0c6c336845f07a2078c83045799cca0fdc1da89db13b2233c81188ed0b2e15e41c6455b8e8a191c324863d09ee0be433f831b07ee10240b28515005e276c4ec88cf204623b44c485970ab615e6127825108bd156e1c68d7907723652204c745096a18f432386490c6e09cc20482f10982179c4c1842589821c7c5154409855622d41fb831b0ff21a6417f85e701b2320409586251ea60a7c33685fd0d6e19644638ee711da23eca2542ff8ff21a6445a94ed1a2e185c310861300222544037427385da2e9a096c2f90ed61db432e804509ee0e0c33f8409025a0bfc0c6842526aa322438f8217280604341398e330af2042a29ec6110bea005a212c745045e16441fb88cf28010bfe09687450eda1dac33f831b05fe10943d387a9011608bc2c888cf198e23bc60589032b9e407c1e888570cda06241ca442585fe04b43b6876b01161d1433f831b045e16442d988cf198e40fc4c58c0b1752573c2ad885685ff1d141fb82510e7e1d143b6876b0cfe0bfa205c0cf1bba235c2d786ad20c10bfe18d903f106621dc4ed82f71bba235c83086ad147104b60968744855f0aac2038383055e296a01ac03513b504b6155876d0ed619fc0968251048e0024203831b0b26293c4ec89df11da21741ca82ff0ce504b6155840708161e9c3d4873f048e0c6c2cb859510ee1cb417b812d077252ca205c31b207e20cc43b89df22860bda204c2f90ed61db432e804509ee1d1433f831b02ca145420482ab189a101c4ed89d913c240fc6fd88ed10c61094180853d081621ec43b88c905ee0ee40d686650719102e128840a8a7b1aac7848a40884b0aac33f8c4d13b6408c46b8407207e27843b6876b06360634212887700520bdc1df80ea884b19fc12881e308170814441440985f219fc3b6865d0e8a01143b584f70a2a0594205818d06360be43a2851508120e0c3618fd107ee0ed480389db13b2277c2cb859505fe0f34476885d1a3e0e3412e824f04a241dc396812c88170e0c3a282ed1fa63c142c889db045e337421244098b26233c81f895b0812102c540860489ef14f43a2851505b60634173838301fe0ba416b8e6513b6277c66e885d0cd618dc25a87f909ee3fd43f285e70be2500c748466b8e8a0fdc28a8165070619ac212c74506e213dc3f282c3128a109476a870905360972335c31b045e217c86e84a514ad13de076810509ed14f616d818d070614a607f82d7174d13de824822e822323cc1ca40458d460fb411582f90cba1db43b58767008a1874412827b09da13dc2e185bf069e185400d81a102de3c4c088944d11fd13de24a84910b7617b43a2822f011e17dc12e44ed8e8a1ecc1fb861d104a0ecc3518293092a12442dd84ed0c2e04ac2f6822f191e276447680e7070113b62b884ed0bda199a276c17901921d143d983f7076618441178c8f13b6235c073811b023a3b0c075871f1a45125630a94a1003512468048dc51012185a149c7450c3a20941d985c30b7e0d3c00d816f1c6a187400d812b09221ecc1fb8293105e0aac4ec88ed19120e021a7d0090a7a4394a4586172b5a13b40b78ec28527187400d849102564c3c417427b8c3a20941d987450d460be440e931b00fa08bc25a845d04ba023c10785c30b7e439423f86150036507c0a781510e3e084427b420f8e8a03240cf8b77074230d4075419f8d361a6406d40eb831a0aac271905a811f0be40b2851504f60e1203ec61d0e8a19fc351831b0bda0bec86a85bb04ba439423f86150922036c2fa8611002e0a7c03d816519663c143848e0513c236fc1d084e310c61adc21b407b8d363da202fcb77069e1a6c2a686990bea054461440458d460fb417c865d0eda1dac3b380450cd601f402f829f002e1d1431e83ff10622764495822b13c2218c4c489db11ae1ecc17c867f00f6065c40e83db05de)) (q (ReplayFast.packedGroup 6 0x6340b4cd1b093d054e3478b76825b54341c24111804608ac16b800d02ae0be43b382ab01fe0b6417182e5031a05cc13587710ede34b4145825d04d60c6c397812d045e12d40a9840f0d8a1cb4088826e825b039c3fc86a52445049e1e185e081071e342714023801a049c13580830e8a008c16b815705f205a409681c70396250c5fd802f123605920e5c7f30ece16a423082f30fe616ac06482d702ca00bc4f0886310960d8c1838def0319071e16b83ef25d60e820b4c7f30fe20b5c006815705f214ac29885370b52250c5fd89871236059428a802f1cca1d3c1f787b3026f091498d83a8825b1d1409b812d0fe60c6c3bd805b1322265c4cc8995035a071c49b88e913b6277c4f08ddd10ba218c2d585a913ee059c231843700060db2096c7450fe60c6c16d82df025a016c4ed8ddd2b9d04de3a2831b07de0fdc1d083ff08021f940c682df05ba1fcc3f8877b00b62644ae788bd0e4228942fe894304a6141c4c3874e824f020c07ac8110515020e011800d02ae049c097818d01ea0034093812f031a1cbc18d82f910220b5c0ab838301220aac17182e501060cfc064962e81071dc44a18ddd120227347528bd50d8a2274041412f90221fcc3f8904305b21ecc04882aa824f008c16b800d02ae09ac093818d05b60b643d982ab082a4baa093c2d7026e03d633480fe80471fcc16b800d02ae12d4093826b01ea06340978745004637742d580c929ae03fc09bc3db16c9008e397818d0fe60be418d88fd12b6259c303860521ba144405b850b00461ecc26982e105ce0e24425884d11ce0db2011c0b706360e0c1ed81370046228400182aa825f049c07a818d001a09ac25a822f02ae1d9c09789db19d23d9441582ab0f66145459f849f103a1c4c377412f896a08bc3f98cdd0ba202cc0978a1b12c612740b4412f99ba173c2aa8ddd0b52134486785f281eb003413584b5045e1fcc0ab82d9055603d449788410e8a04bc0e5822713b6377466e85cf0aaa13442c2422790561e7c4e2851483970b6416f88410e8a05a425a867082d308bc3f9896712c633745fd8c5b0caa013a097c5350a6e08b450d40f585b212d411791f705be0b7413587f3001a0be418d8721025e0f1c14180f5027b21043a240f5827a23e407a8401035610e207ac89301ea28947ef413d97f6316c061412f85be0b7425a822f063604bc397874500b614d42338cb71435016e02d89990ef504be3f986c50c0a256c6ee8cdd219e16a2093c4b5045e0be418d88110ee21dbc0a98bd500b612e42078939111e04bc3d9812705b20f2c155807501221d12093c1530636063409382ab05ca000c0688d8119b6301424c84a312ca5712093c12f0f66204417c809106e21d140938dad0f4e030a097c7f105b633da027c7f3045e12d402785d0824f1fcc3f889db13b2377461c8e430b56205c185818c8223375c86f40458fe618f45fb882a803b054434987f8801b00343f981110f66011417c865d0e8a1a8c1f6876d0ed619fc18d8767024e007416c82dd05be0aac09689db13b227846ee8cdd1bf6262443185ab06160c3418380cf0052203421a8437097211dc17b85eb144a2264462914f01ea2f0438290490e9e08bc2858507089204bc35b8165240a31d2096c301063600bc416929118ca20bc0e3814d02ca1ea435b863d05ee227c10180cf079204f40b488fa803b1d9c17c876b0eda1a8c1f6865d008a044400681270f661d140c6881d003a04b48cb80c90ece1fcc1b882ab1366276c017928d070e05920a6c82d0f520582096c7b3031a0f6c16b81f106de05c40958745055607dc03786130c7a4954946401f8c2601ba00ec1110f661a8c1f68767103a0f6c17c876b0eda1974022800d024e0b5c3a28329065605ec09681f1029a072c0378613003e007406c41f196c238ac2eb41cb85560b9417182d706560ca43a2831b051a07c453780d9053e10fc426964102c34a44632866c829b0b5c1ed8b9912862fec0178ba702c904b604685d7044d049e16b87b30e8a0be41f783a1024e063440e83db06e249b462a817106520cac2eb81cb0866023405e801f0c25049e3f9831b05ba0b7c20083ff024e1adc2fe84db05ee228cae780cf079230146ee887912ca04f431e90dc824f1e9c323882b13b627646ee89892b9e11dc17b88c50e42094c2838ba8801b04443d980450cba00342c8822f024e0fbc1cd83a0824f049c15582f90cba1d140968165005e276c6fd81110f660bd4022800d0b2208bc32e8745025a14540b28d1f02c20972093c045001a1644117865d0e8a04b428a816502221ecc17c86a307da1db43b5876706660534323883313b627644708dfb131209349618349068231d438480ed06c6125c12e84e30be20134093881d17f245bc2f2424d8e8a191c2ca85970a2a059417c831b040a21dc39682f711820aa45d48553035a4cd20a6c591045e16542cb867f02be1db418d824d0c9220cc4ec8989072a0814396814c872b192441989db11c205fc961834906821c24076836304ba17c402690c8849b057c18d8a1728ba16442ca876b0cfe31d46d187090d5612a44888917124621ec2ea850d049a2ea4441898e801b19743a2812d02ca044402282f90eda19fc46789db005e1d1417c81650a2a3f4c32386490c8619fc496897b119e262c0af83fd07fe19b430f88bf1226) (ReplayFast.packedGroup 6 0x1ecc8b68bfd09c113de0e88369136a2acc5568bfb22d913be25a8369092513861b184d3274a0904073803303a2055c15584b5045e097467289d911da1ecc2709167194a1fdc1788ed90b8620943f087d708a61dfc37c808e89c30ecc0088ee70c5204ac2e1847f05e20cb40f68c8089a70f6c92641d186d2074455b419383263be20f4cae1142a07a2265c34701a512de31f866c87f30fe470444a786d627044318b4f1445128e0378ed90b7e05e441242c787ee20cc16389d90496246224fd603071e2b1a24ec47b0b79126e395925c893319ec1b2875e891b052423b8f7102a111de291869d0eb9103620687ad040e37a221fc69b1d0110e63fb869d02a20eba20cd30d0035105631b8614880f101c3ae440b8eba33d4203c51b00dd0426084822e87db19f40b243d38fa659ba1e5c5f11e890f0e29e861487631a3c5f343958a3618521c4c79f25a50df60a4801a86f316648dd816d0caa496c69c8dc086db1cc410d804d06f90d6655f809115a50d2698d83aa8647054430b43078e120972163c59307ee20cc4ec892b06ae195a154c37118110a26347871319ad07c60ab872b03761b243fb86931901079e23082f2834b2094063ccf10b8500d60d28ff6804712d412e80c7045d003617c81e702ca1a1401a87450e5e008c00681570ece02fc420826b051208bc25a8599115a23444e38903120a339c62288170ca6181c0c687b30766097409582ef03e23352144c00d017e079c3b38288853f1814862867283eb4e7424182f10bda4e7493b85490bfe51cc0b881f50a3d0a260ab8d2d0bda1cac0b981bb27be53c4320427d9c0a53bc7fb40bf806a1d1413e80be850708ac2c98165045e12d41e695f30996259c69a8e9d0942129c2f9427d801a008c01a874503ce09f40ab872b031a0be401a87450e5e079c011800d02ae08ac2c981650d0a1d9c0fd86cf08c257ca13ec72f04560be40b286850796068a0f3c00d02ae1a3c01a87450ece1c4c80684af0f7a1b1c9d582150ad6079a10ac2230fd9079e270854683930bbc1ed881d03e21bbc0b8862680b70c6c11784b5181d00d602d800d02ae1d9c10e818d0e321a3c01a87df13da0aac37d8201044613bc859826a806b1d9c0068157006a016c0af87190d1e08ac413802303921e7c14590b303761b1c0ee85d703ce085c1e9845308d1079e0ab87190d1e1d9c3638461043a063441382ab0742138c4168f4f13b608046ee88d706220ecc1da87b314de378c17e822f0982079a0e4c7190d1e1fb436381c92755057e38c868f0f82085416987010fda0724363405b806a08ac4138023001a055c17c876702ca14540af805b03960a2c12dc6850e5606ec12686370a7a3c1416989d91312094c13e86210c26208c03781f904b6082213ec82500364c6c2808d030a761d3c17e87ed048a0b1c1d842538c1e0544412869314524c6a126c72b037604e40a481510d26340c36381b50a92185209cc72b0c2e049431086131a06149ca7e806f0ad20b54246405b801a008c01a815f0a2a059411582f9049a1ecc1558685104e055c18d87670832399440889db13b2278481188cf11da2624431813907660ed414483b9104a0634310861303f601bc104805b048a404209cc407027109363d9800d02ae008c01a815f05f205943428515104e08ac18d8e6507ee276c4ec89e12046233c47688630832204409c83b3076a58ec0c641398b2e0e341c7824f04fa094443b872d118e264445082cd0ef610e402b81ab0271057e17c816502be08aa113ce3716ee1a4c0a882f50a8232041168323044e3d6a116c2f516ee38dc00e8e2b185214f4a798125096e0cda113c6132635072e11784b52a7106ee34a8ec882e71a4c24186c681eb1a3c38c8dec806b003417c802301ea00d40b285150376278443189df10ba27644c488ed13b637ec66e88e104d6055c3b3817306660de40e587b305ea34b412e8227104a4c6c2458fef045e128463a938504023a7a113c25d0c3a194c11785ed16ee04149e141cb84d6055c3b383f70396131476c818d076a0e340fc8245104608220e5c3f704d6055c18d8767104a0ecc1c68d2d049e09f412e896d0b022a220b9c157104e0c6c3b382ab074205cc3d98033031a138c803915d11722d3c1da8619109640740588205086a0e343a18d2d00b60b3412e8535118e126c2fe86470acd05ce41383a10d0a09ac0ab831b0ece05cc0c684e3169e212c02d852b20224c6c122882506b23b6201ac0f504d600340ab87670d1e00d438994290d8d00d634780350c5218ac0da40358f6600cc0c683b507ee1a3c3b388251dae42cc38981dd1ab61b1c86a8483045e34dc64780350555071e12e831b045e437c7f48a30826f14ac09b901081eb209c07a41bb805e3c141fe8378828b0ecc1e5882504d5007e310801e825f054400d4111825e02fe420826a804700340ab82f90636008c115811103961cbc05f84b5037609ac04887710f66051417482e707761c9c36241bb85ae071c20a87f90d261a54ab89292817f0b5c2f68e050eb63fdc0828575031a06ec05f82db06c21ecc15e80910d762ddc98d848b1299072e088800d02ae008c11582d7044e072c2f6810527861fe2113c023045600340ab87671a59072e11781110666008c115874506f21fcc006815705f20974145812d02ca054c0e3c7b305b6))) (q (q (ReplayFast.packedGroup 6 0xbd45bb869b16a655c41b0821f0dea21d228bc30316ed127e01c8187100226d45fd8c2f18da20a44db8c79027a3aa4a96867f1a1e1c343598a530ece20941d98233061a0ae443640d78072061c40089b517f608446178c6d1052204406480e509c20ecc98d852b01ae1184119833305261c6c2344233900226d45fd89b718f604f4a96849f04660c4a06bc0c9030e20044da8bfb185e0fbc63688290b764e1408e851706660a4c1af820101ad145e40089b517f604f4a96849f183208ce38682d9155d084601c8187100226d420e8c7709c208442df85c321ca141c4bb86150732053c0a8941f0c6e2f6404a8375227102565fd8095260d084620e84e1263614ac1ee83b318ee00e440880c904661184872850712ee18540a780db0c6e376c00b8bd90aa215d41088333052611a622b8e13030e20044e08863137e21744da8cd917f626f45cd89b718f631e49fd86b31fd605b435782872a9e07a41898f050fe60b7c57e865508d108460c38801136a127c38282108467061c40089bd173626d42dd9385023a08cc199829318b20fbc1af82010a2e035e22b8801137e21744da8cd917f626f45cd89b718f233449fd8cb51fd605b438d92992a9a553c06b866d18322c7416f85fa8a2f4e4c9f393e510520b2471142338b76047408d80c9030e20044da8233093e1c1467d87eb0fbe153c87f851701b608461088fdb293a3162108c2110e01127e40089b519b22fec4db8c7b1d524f747f5816d0f4e137418987f305b20b7c559840108d307142e84233982208cc249441d8292141c07285c287c72a8454c8a9d152e1c343268c4e87c32a9454c8a9d154616643268c1e86bb1d140c6822f0f66108416d858686b719345639025076a0fdc6658601093d0d3e54e864d19150a4e0cf8b7682f305e40b785c321ca006a112d0e5245a1d8a0d8d0e70c2904f626e8c84823f05e40b780e98a0e170a01cc841007102be1ad835d083a06c432d40398072004431480e9274e02bc1f083db08d214ec1768371100226d45fd8cd9023e151c1128c2f15ce2c1432989f31645047e23480e9007200443148293015e4e9c29d8801136a33645fd8b5503ba0dc4176852b07b6047c09e822587de11043198b051eca2b1a09ec9b7136a270463c8bfb10c630bc5108b1b15aa2b9c5828b290c5e1c3433f95a8823f14ec1b88b550072004431493a701ce0a4c1f183db027a170c3ca834f0a0e18543c98e351bb63b5408f822506bd14ee01c80110c5203a49d382930a560f841ed83b308d21fa429d8547100203064db89b5138223b45fd8b6b19b2218c617843514422c6c5608ad5160a119417085f9071a16642208445233a09dc06045478f1618a428d86150036376c0d08b75265d14ee01c83db0fd2004431480af01d24e9c14984690a76373458d8ac115aa2b9c5828b2905c21c342cc91a08a7700e4008862901d2039c149852b07b60ecc234813d0b861e541a786150c6e20044da8bfb14b62884560851d15a914de1fb94e50d85149ea3f86c2898b160431d8676827b18a404d813d0b7d026e26285be8073026c01c86c08a1b0fbc93687e88a0f006c804861689c331dc41244d3888219c2262c495092216ea04dcd8f013512ce7f484858d6e19ca220c6390c7a2c120b4cadd15f6194c589409bab66210404d40f18c7a1b0a04dc09b05da209437f80f08137026c07488250ece05a458d8ae716522e8423080f082d3026c4128c770fae1f84074846924061314872816885470a8c4da8b6b136e31e4220899d1c021dac11f82cc882b1fa4617416982d21fa440089b517f61b0c617841482d305a41be432596363e9c59141698c7a304c98340f189c2170a074c0f105da05a407483db0022208c1498821064a12145198a930b8502be07380ae864b21043d9874507ee4e9c1178b5501ce323c4ed897304ba055c6c385c302ca118487287090b1103a60788169064a0bb4074911e864b4fbc76c416981e205a4a638ed8852700441ed87990916155c0decce10b8505a607880e7096635ec0b490d5002208bc057825d02ae1ecc07888410f2a1d14047829312b2134a074c0e9174504f628d849481e304f439d846910821dfc3a283a11b1e039c155881d2b5a209486a80ff0f6602bc1d9822f096a45b43cb89db13b2277c4f080f111c23374476885d10c60d04773838d086e10d40de81ad04ee071c461413d827a0aac1fe809b08420c9430e8ed9251a18f44ec892b274a08bc2cc912d0c0e03fc073812b07ad0c969d3809b064a1f843eb9055045e055c12e808f098b039c2e18deb24510c9617c82ab274e08bc67489d911da276c66e88e101ce12d41fe88270136055c18d8469103a56b441280ff0f6614ac05783b323660974773838d011e437c0de824b146213b204dc78f098a56b404d857f104a01ac03683251eed13de5ba92f289a70fdc36e446989ee18a426982ed06c62d540738d7b03da170c23f957119021e4c08f822508d102be24280ae89ef134c176836300220cac19480e9209913860748c7689a70d8c01980e7274a0904269851f1db2170c87284f7055608bc3d9850d07e221043a284e10dba4f1400d44f7a74a0d8c2698241006613dc283450d81da1384286813c8a3f0f84652450d81da1384283c36910822b02270d3a506c6134c120803309ee0d8c26993a5045e) (ReplayFast.packedGroup 6 0x4a3416c8d2b13b20804050852b2636128c41282630932089405185e301d21c240b240e998ae077410440a189c60634155928d13c2218c5a782d913b6235c6b8831b0b4a065c17b867b06ca28b467a844b0ba6029a047c07d0efe013c0118039030e17b431e808f0e0a3f6c1f387b519fe2f5a047c7ff1fd626d43cf8bfb089620bc12f83ef1046207a03ec04f004600e42d2807d04ba055c00682f9084217b40478b771fee2d0c082857508b618b40ea83d916a5023e0c684e305560e8494682d913b627744f088d710c635c40cb846f0a0a160c29c407d8072061c60980230bda01f441783ef011e2ddc7fb8b430d064f02047c04f00fa20ac3cf882f02da00e401181870b4a3aa498384dd2a5a343c3d3867f0e1a0f5423c89b7137e31e463d885d19423fa4000808f2446118472986af0c3e2674459408f8bda067c2128f6880fb18f4027407b8a162132027c0231022048c011861d009e184429e80a10c6e01ec0ab800d05f2108404789db12e600e40c6861d21aa3fbc072846109c21ad41d9931b03ca14ac03e408f905620bc28a83ef011e0e82050c61d04d213dc3bf851b263901ee01c81870046187402785f50c2218dc40089b517f601ec2df85c30bb64394283837d09c231dc1ee839d12ee1fe411b81510cbe076c983407b804600e430e804f0c6e061c40089b517f617b47f780e509c24c6c23f80db00f609f4983408f8a9a2dda027c5ed0361008e01c8023009e023c555874503de314c56a8b1b19860ed44db803114c5023e02780230072023c3bf80a1031a08bc0ab87b3096a0b6c1da83f71eca44b44ec8e6309310286047877f009e008c01c818707c620044db89b5137e31ec5fd8cd910ba510c6368c2f29f2525c15988291fd202840188311062a0ecc0b388251db2409c7298275072d028616b87f32c060b6c5c494a8811f013c011803906ba061c1f18801136e26d44df8c7918f623b45fd885d28860d6c6368c2f0dda05b43d394f9292e1c3465084b280c70dd4050404f804600e430e808f009e2aac3a28a2103de314c56a8b2916362b9c5828cc3076a19fc3868c6b136e26fc60c919d18f231ec476841f10ba1184872859d1abe1abc30a81e30ed618dc86e8062811f187401180390efe209476b817907ca3b0c1478297044a170c2dd84950a46046c08e80db0d3e2dfc3ec8242809f18740118039009e09740c6822f02ae1ecc25a83b507ee3d9404789d909da23b463b838101ca04ac074404f8046187401c8187100226d45fd804f0b8643942838615034218dc3338bd90d86296c2ba8e18809f00e40c3861d013616dc0728c77009e1b0c645819f1d9632ea027c61d1822539416d8cba804700e4011861d1db2013c07d8aab0e8a2b9c5828cc3136a33643298b230f6a1a5c67a40fb9db2098c6ba861d0072025412e818d045e055c25a84990b322d7415582f517123cdc6dc8164812b187476c83dd0072061c6098c6d185e1e7c1f7881e809f008c76c82750c3a00e40278aab0e8a28840f78b2916362b9c5828cc30cfe11043868599057226dc4df82dd05be24ac42e8cbd0c0a19cc0ae86c4809f008c0ac861d0072025412e818d045e055c21084b50b32023c5ae82ab05ea2ddc34c80a7052655c4640812b0c0e256c4958cdd119e25944ec920b1076013a04ac0230c3a3b641ee8275007216940c38801182626dc4df8c6d185e31ec495885d10520fbc04a82f5075604ac30386090fe616842cc859f0abe2f8454e8ad915f602647f48001109902560c38c13185e31b441482b3100226fc42e813d1d52343c04a84790f4e394c7f486730cda058c1e84095830e304c6178c6d105220044df885d1b2e08ca011c039012a1dfc41283b326360f7c0a2814f04ba1d141178157096a16640df80c90b86439447b816519c603ec01141bf845e166425a803904ba05a419982f51712059467180238cfa41640e9802308020ffc0df8bc882d303ac155894711a5053e0a2861b030e20044da8cd9029e2b9c582865316461ed447b844b0296439406d85c2829f061c40089b517f605146178c6d07de1e7c776814b05fa053c2e190e50a86595c47b8269073e1324640857b0699053e77680da82971a7428c875c828b146c00d80d7891a053c5ba40958072035c12e8745031a08bc0ab8421096a023c04a861b0b322d7415582f516ee1a6434d82930b86439491683032ae2150c4128c810732052c4aa821e812b035c3a2822f04ba055c04784b5084200e40c6800d083a31dc2708145263614ac13d81e5041e16fc2e1846121ca141c4bb86b50c2a053c0a8941f12de2f646e1809481af00e40c38801136e26d44df8c7919b2217406b8aab14422ca458d8ae7160a19fc3868ca102d211047f492250b320ae486f80b3228a1cb486e840e82d3035c59480391556061c40089b718f22c6c573870d194219fc5828a21137e21744da8cd9137a2e6c63d85a5083a13841d9931b0a5605a406485c321ca1854000863721be437483d8a5682d32c6c50383130fe60b645608777164634cc2508bdb0c8a202a06bc039030e20044e08863137e21744da8cd917f626dc63c88110422186c6368c2f0f3e20a41f780d70b861184872849f0666145c41283b3263614ac23f8543043e05a470983e10e36553423482c90d661abc143830d03d20ae47838afc843f)) (q (ReplayFast.packedGroup 6 0xe42d2807b011a171c0478d1f09c603ea047c001011a17a401c807b031a013c3d983b507ee187404d85bf01921254290808f0c6e20bc4ed88d701d6383c044408f8c3a436423d85e90b7e026c17d8617025645dc05e86310286401c34f82610711023601c807b031a013c3d983b507ee0b6c0ab831b0002169425a822f1eca276c4ec88d711da0e04095808d06ba44b422281350cfa1a040b28a1f055605545c4408d8bee00e40c687b3076a187404d801b0c2e16fc29086670d7203240cd8b4701d501ee01c8001009e01ec046863d011e061c2d280db13b627644f088d718e223b443194430ffe03a416d83f7076a357c6fb90ed06260e340db81350542441444488bd0e423fcc88940e995961c1c2438acc81b70004027807b011a18f468f8a5a811f061c6098c8a811b0234000807b0bd218742df804f011e276c46b8c710072061c3ff80c90002187486c847b009e0a747308acb0e0e036c22a8acc81432e2c551408f8a7a18dc30e90d908f617a404d882f14b60fbc5c68e0f0bba4e2a046c00100f618742f485bf009e185c14d917680f700e40c3804f0002133c40089b7136a31ec5fd8cd900f60d3c6178c6d2886525c159882912563d943288ac7064e16648a2813f01420de203dc039030e20044db8c7b009e26d45fd88ed0c3a018464594430002336403d89bd173620bc4158a5b292e1e7c199808d292a1c1c33e877f08ee20bc0b68f6508022b1cae3861f0bee225c83e85bf0dbe06cc06d408d97120384291849c80f718742fb809a80c318dc60894e50c2e0fdcae9404f9022013c0918039009e07bc58d837f137e21744da8cd9136e24ac63d8aab0002133c2d28b05011a1664220807b1652023c17a803903de0dfc4db892b00c1023e2208b050e8a0c9c2cc8a21099e2b0416c82571a12134c0d68555008214b4302407b8e8a0c9c2cc8b1b144219fc8a2892d05b20b7c56087771646192c252884d0e4224c448386711ca216143b58324809f000401c808f02ae013c17d85e9263601ec011863d17161dfc0b284a3104a098c0ac812913b203a42bb88ab191903a633e85e9031a138c15582d901d21c140ca4129905e20ac1f7879f1c9d01ee000804f011e00e417c8421011a18f403d89db13c2235c47088631a3e18f417c800d031a0c6c27183a105562d3c16c875924fa2d746b880ed0b422f7c0b28515040a1b144eb407b99ca3c14155816526ce2dda027c08f02ae00e40c68001045e12d402780230b3201ec4ec892b02520aac17a806180c23b64411860704c604ac1d741298efe2d7433d83650bee2a2c225829880f71dfc417882b26520fbc1d0879f05ea393c79b88231c61013e04784b5045e055c01c818d00020be4210804f13b62764495808d0b32452446782df00f60ffc20086050a16142422f407b8072063402789db05f208bc0468599119e0b7c8a489e110c627644c48973001a0c6c1c184cf0b4a01ec28a874b0e92142c39687211182241c5e0893f0d6a0c24182843480f7013c4ed8039031a08bc0468599229227644958cdd096a133c368859906362d5c796404f85f212d41178039031a0c6c0b6882f10564a441f783a10f3e14543d3866d05ea2ddc34c869b009e029c2cc807b129e04767968095892e3862047c039030e304c047863d0002025417d931b185e20ac1f7879f023a207c030411d85f64c6c2f4811d05ea2ddc1d481d902522dbc350412982522f7a08ed24b260d02560478039030e00042678801136a2fec6178c6d027a047404a8060823b0acc4148801137e21744da8cd917f626dc4958c7b023a053c5028aff15f6555432887a715fa19b430f8b770d321a6c053807b0fe626740f1867308560c4203dc92b228a01ec302414f856620a466c8bfb12561664796819318b6187c489813f24b61b4436c93fd1866451436f413f8892181208ec829153a2a941c2811c827b00e40c38801136a2fec6178c6d056620a466c89b712560004267813d08f254b443685991e5a064c8a28c5b00fe268c09f873b01421eba09fd2c51d5204762cc85c506f1028633e86de811f0004046c61d00c317dc22e85bf26360394270404f8c3a013c22e931a809f187427081490755008e30e877f104a051498d40018072008c027800115561d140f78c5315aa2c6c1bf89b718f6357c018808e8003013c01180390142023412e81570f6600041b184e3011617b45a181051fea059424b85750c5a36dc384867d034e276c030835e8003000412e411b97f636da000c5a50072171c07d87b3066618f41fb818d05b616946db89db13be27842f68b430116235c6fd885d10c6125c0b28d711fd24074384867d1b7e000440540fb8c7a1ecc1fb818d076a296c155816913b627644f0875911c2111443180a9099640744dc408d8072013c0508187011a2b0c051cc131b6d02360118039009e028405181870c7a20044db89b5137e31e45fd885d1b6e322c4158fe913f22b2c3cf870d01f62b3c2f68b431fea15d409f862d011a42bc69d87f881f705b44158ca10f4e1212051c1870c7a2122050c04f0046023e30e90d51fde439424a404f80462044027812280fb19fc4da82d9115a26dc63c8ca11382218c5b5843b169e0a8c8ae404f804601f40278b770eae1a7413e404f804600e4027807d011e055c2f6818d04ba1dfc27182ab0742) (q (ReplayFast.packedGroup 6 0x260443d87112b9e3e6c43f41798f5a1eac3248829061e2d3c399887082e7446c65c809882df11e44f8416b8d6e19e20b4cc491409058e1d0882c82bb079452a415985f21a14006831b058d055663c8c05125a57f435a414f85b60ed488b8d5e828721dc17b413f95da2bbc54d95470e0e0dac73b9578827b328417b412f9002048420d4129958a2a6caa383f7030255e2091cbcf0681047e9af8ad481f72bc433f8aec81eb0da4557870d156d03ae1ed963a81b72b54148886504b22aaa053cb63009201b4ad640a390e6399204dc3ef0fca0e82047c3ef0fca54ba046c45b0d41020663c8c05125a57f45e3406186d23b3a027c5931f3501265b18406807318343d7400583fa13aa000c841000200143c78d2c800b00143a28039031a000402487850d22013c3d982db076a0fdc0308db713b223b41c682450ec61d7c5af87d902e61b1c245852480c300e4002804f0002012434887850c3a036c85181651dae06f424180610d221e1439581b510ca06ec0a394c50c2e452c99c853c80c31d143d983f7031a0ed4348878504ba08bc2508c8f1a0a276c4ec80ed11ae23b41c0872b036a04ac43281bb01ca077464089d501c2138a027c00100921a443c2872b10ca1b1c0fc848b1db22f32024c0050e8a00e40c6800d05f201243d982db07ee013c0b285151cca1a1480389d713b6233c09585010c06187400d404f800a01243d9874500720004347804f00c202041b1855d09c5020631e868f031a1e3c5ee90b30e2607745f3858f07ee0ed416d831118fe234c1658bfb23621fb2030c0db0001013e002874500921ecc1fb8039031a0ed416d82f9000208bc25a8c8f13b627644ef8cdd11da21741c0838d0256092c12881c70c3a141c2e180e529d50126002874504ba00e4000878f011e059428a80490e56013c0b9827d09c5013e00287450002023c28a800d05f20594342825d0f1e013c78389d913121d240248039031a1cac0b981bb014e09f43a28f0713c2218c4ed88e111ae0c6c1d082ab22ba2d3c16c82051ae21b12027c001000a059428a804904b60be2024c2f90d0a003411784b5070a04b44ed89d90b3237ec4c4861d199a1d24382850102e606ec097403185b60efc71d402387e20ed4400804f136e26fc2fc84a70b42167c476885d082e01244294005908200043c780310046122466a80050349008e018802300021e3c04d8039030e1694030808114422b9c56a8c5316461c2c1da872b0376312c88a8173014e26dc4de89c118f623b43438b9b10c6357c04681dd10ca2ca487c843107f6187c03f888d0e5a233403d81df1d8d020601c81871846000431e8bfb19b236dc0788a5b159a2b0c348865301022b1c19b8e0480c300c401180010f1e026c01c81870d46187441283b31dae20044db89bd1382018463d88ed1736218c5738ad518a62c8c3858d5f203a1cac65d81dd10ca047c2838b2900de04ac21883fb04ea0e4c30f81b709b1018601c809b004600c430e80010f1e20941d980611dae26d45fd80a30c6e184429e85f50d862dd42c7869102d5028e30b861502de550a030c187100226dc4de89b5138231ec4768b9b17f62dac66c8863288601844068f65159a2b0c5638be30e163b9469990f521be16743d58a51038900c601180010f1e00e40c3803109121ca440089b718f6001418c40318146008c04d8039030e00044088031024600e40008187014620044da8bfb0f1e18f441580fb01ea028c31e80390002061c04d802300623c1c0758ea881eb028c31e80390002061c04d8023006220044da8bfb018e03ae5bb869304f900c63c78441100226d45fd8cd9006203ac07a878f18da03ee094879f0b4d03ae0188801136a33645fd84411646284456f8afd252231b409485991a72437c0b6931b1046187c24580e9197500c640089b519b22fec220803101d63c1c07acae70ca62c12075caff1cf22b82018c801137e21744da8cd917f611045918a11163a2b7c57e929118da1e9c7f4803121be05b460d861f04ea0f1c76c88252636122c60c80e985ba38f2063d2ed1645028e01180010f1e00e40c3861d104a0ecc98d848b0b8603246da81dd0e563182011c039030e2aac0118a970146008c00080390f1e026c30e882501d212240638cd481d32a8c0c38a990e16201c4da8bfb191618dc60886170c2a17b486a9177033a0cdc2f24023800200e43c78aab0136061c011863d01d22a6473686912a9e47e2074caab0c7a2a8c3858807136a2fec946882b152a50acaa74023800200e43c7809b1546061c011954f154a03a46968a9881d31a14555870b100e26f44da8b9b17f61f1c370882d10562a7424b84dd0c6e53cc5bb409b8072061c000821b0f1e2f7485981dd0136023c06d823d0e261a3c0c38ad50c7a20044da8bfb10561e7c37d86f91f920852047c0010f1e2f74047409b80021e3c5ee8039030e2aac04d8a9707ee373406dc7130f1e05cc8598bdd0d1e086c30e8825173a0a5c08f816f09461f9c3da8617283e172c380409b8002023e98d882501ea3b62000c841000102360998c7c80f706b4871404f876a20044db89b5137e17e42538c7b11da08d47f98b6b10ba105c18988b90152214a018c1ad1a110006000804f00f62c6c01c8c5303de2aac56a83b506fe26dc63d831301921d146af80310c3a3a0a03dc04f0002) (ReplayFast.packedGroup 6 0x26d2031caf115da0e94577405f804e018c039813f004e018c0398001136a2fec7b2882f10562b2c1f7879f00be26d466c80952c6901cea968cad156d018e03980270226018c09fc80104e6061a031c02700e6044c01389b517f620ac3cf80628227044c09f83d51672074a09fc9b517f63aa44df885d21ba26d45fd89bd1a1a26dc63c81130cfe20bc6728a5b13ea052426e8487155e1c3426f897509ce0c348ce41138da2000409f83d510021ff459c8aaf06c6061c1b583510e0a2acc4fa87db009a19fc957912102d61fa45568a5b10be276c4ef8ddd19ba233c42e8f9b05d20b9c86e8b450226275c3b686a9081e35fc2d64113a0921e9c3d485cd0cea0624089804082d737441ed82ef290a184c318832a827f26d45fd8ea9136e26d466c8bfb0cfe20ac0b68ce5252221b43d387db20920236496807781660712039c02700022bc415b8ab10116000457682b7156201cc1ea880115ae0d8c0d3818680e7000457482b7136a2fec66c882b02da4a643d384db11321e7c558809520f9009e31e802700e619243238637000201dc0c3808d100226d45fd8179027e552c41683ef0736525a09fc001004e01dc0c386370c8e1924039808d02f220044e08863136a2fec4de8b9b136e384c09f816b142a2a940c58b1c82d720044da8bfb066626dc4c4882d07fe01fc2ea88bb125205ac3c3840482d70ffc30f83ef100226dc4c48c7b180a2844a4a8aa305ea065409b81b7183504fe0c381791002270443189b71c2619243238c331052553c09f87a9144a05aa0bcc801136a2fec0bc8b15162635cc55b417982de20044e08863136a2fec4de8b9b136e384c0bc81bf293a13740c5c707032505e60b788011382218c4db954f034a04fe58e870702f102360c38af115da2bbcaa3813f1536101438383831a8e1ffc55889b7137a067463c898917360ffc650807f14ea062a03bc02700e619243238001037a02340ec81c7136a2fec03b882c838f071c3fe419d905a06744ed8c7107aa43a456f41d9837e54bc1ff83fd293a143455b8da7048a26dc4de89891736062a0dfc1bf184e2ada0dfcbff03ad02361808e130c6e06fc176808d0ff107566068105040221842f3408d820a08c404685e682d720044db89bf138231e4602885d10c605ac0e3cd1f08ad06fe41486490c8e190c0d28351157620044db89b5138230145b5886305620a520d2c8290c92191c32187a10f52289455c8889118e0da459c89b7136a27045b58863050206b40d241bd95e22bb457795470e0e351c558819d00ef0fbc3f2402780e6192432186370002009c58a81bd030e20044da8bfb037e39944168acb07fa01dc55b41bf95da1924323864310521ea40458801136e30145508c7b032a270443189b516d6283455b936b1ae221540048870837b05241398acb292e2adc1b48b39136a06f4a61402780e619243238637004e071c0c381bf100226d45fd808b03aa54bc41641d5830e20044da8bfb105a0ffc1fe85fd030e20044db8c7b180a31e40b784dd032a121c557870d027b362c09e41bf800206fc4da8bfb105a55e41fe80771561071e0a4827319de276c6388801090e0742013c6d100e6192432386430c6e00044148027030e071c40089b513822fec5b5886303aa00e455282a706ce43b455d8077159d075641486490c8e190c3d48a250116231c444867f1002270443189bf10ba26d45b589b7180a31e40b7816b0e1a0a040d681a503a7121c55741a5a3e606940e6c2d910a9071e578867f0f52136c44c81bf011603be4da8b6b136e2a6c0778ab105b2311c4964027829209cc0138acf15760d440de8b38804f000413981c70f3e289443381cd06d2009c38f8487136207445578497137a1c34238891c839b1ea4512867f000209cc0e3879f100226dc4df89c118f2301442e886303a606f44fa816b0e0a1c3467f81cd155d074e40089c110c626fc42e89b7180a31e433f89f902d61c143868cff1586073617882ff0975071e5628ab106d206f40dfc3d5090e2b5a0dec9b7136a2fec0d8cb6b007d01ce32486470c862bfc57d902500e64f943d087071b4e351c0e689b7137a26d44c48b9b17f6502c0178bab130201fc49188bb0f0d01ce3218a0500022ba457d86490c8e01cc0c38c11100226dc4da8c0518f626245fd81950362399441694e507de0ffc1fe861f0bfa124c17a813705ee06de12b876d0fe603a423581548363061c40089b516d626dc6028c110c861924323879f0f5220a426d889920ba03dc45c8063092501ce000864315d22bec03994e5036239944ed8c7107aa2ce4400939309260d8c0d341b18f3e06c42d184ee8363192451286470f520fdc3218a05100226dc4da89bf138231e46028bfb16d62174431816b0e1a4e4c01f837b0926069e10b809280e7190c57d81a7100201cc4da8bfb105a0ff424984ab16ed069e277871f1c4901ce32386490f52175448b8a25118e222441483010da2190c502800115d220044db89b5137e270463c8c0516d6336442e886302d61c1438684ad050206b40d28e2500e5069660291f301a20a520b5c92f1b16067c17b816b0d6e161421b84711a49067e3b68d770d6106767a6802e829322d41c383db18ee05248a9419b8c260e520cbc22b045e07fc2e6847100e1065696895ce832719f40e68c7b180a31e4187882d1756))))) (q (q (q (ReplayFast.packedGroup 6 0x3b464480f981c603fa013c025096a055c21082f9000208ac01380cb8116023e0c6874507420aac27182d9125a22b447d89d91286234c6b88f9b0405009e012874505f2055c210800104560c6c0138273029227641d080ff0f66053445688cf128623bc7cd84090cb2092c1c6407399ca2a14155402784e6052407f892c804b009458d80271672369c04740278002009457b8b1b165219fc51089b7137e270463c8c0518f624ac42e8863004e164c5c7804f125a16ac03981871556065406582d90e0e023e5608777164501ce05685110b260c0403990dd0c0a023c338407395ce2c6c220863b02762c8c383807306d2347c560407381922b9c51080a500e606a41bd83ca814b06b40b389f7087a10dc49782a50bf901ce33f867900821db46b386b0804f26fc42e89b70002009457b8b1b1652288403990dd004e061c55580a516461c1c065cc79027a3284602867f061e05ca052c025004e2aac0008af700e626dc58d80a501f226fc42e90dd137a34344db8c79144204fa052c025004e2aac0008af716522c1458d867f01960292013c073004a2c6c594867f004e017e4da8cd9137a2e6c4db800115ee2c6c1b1836915821ddc2198b230e0e04bc40c8b050de2431c23083a3092e1cdc0268ec4804f00040128af7137e217403990dd1382218c4da8b6b137a2e6c4db8c7916362ca4510802716461c1c6c5805f01c62b540b5812f15821fa43e28733040a050a0b5c707137a2e6c4db867f125a0b84560812f83aa0476161853c80bf26dc0008af716362c8c38389bf10ba43744da867f14422064582892d222202cc0718ad5025e36440d5816b1a41009e0398001004a2c6c594867f004e1c343bb8ae7090e2b044db8c0515ee2064582892d00be047a013c30115ee26fc42e90dd136e301463c8b1b165219fc5108d8b004e121c57383a31a7a1db425c888f09f639c207ccb29163619fc496811d0149009e57b8b29163619fc40c8b052222009c08f80a58eee2b02013cb1b0cfe26dc49680b315ee28840528ac1046a0cec0134073804a2c6c07c8b230e0e26dc63d8c0518f2000457b8b290cfe2884039818715560c3c0ca8ca1027a05ce43b892d05be17ac2d6830d27ad01ce0128b2901f201cc58d8b230e0e18dc4de8b9b02e60da40ea8ac082e7009459480f900e6171c4db8c7900022bdc58d8b230e0e362c31b89b516d626f45cd8a2102e6165c0718ad503aa2b046d5851d032203dc32c889481c70bbc1ed837b282a374419480e30c2641320b5c9c110c626dc63c816a82e72bdc5948b1b16461c1c31b89bd1736075458d867f136e24b46028ac105c2017c56a416b8eda359c5e24073936e31e40008af716362c8c3838c050cfe288440c8b05125a19140978073030e30441878ca1145d01ce56a800100e504be33f8707025e26d466c88d9136e24b44de8b9b13120ba4173880b094a254c396824f0f4a24946bc412f936e24b44de8b9b136a0d4c8f982351c21029657b8b1b26aa16d4209841115ce255438e84ab014903e60128777137a34344db8c7b180a31e4000802515ee2c6c594867f14422b041b491f301f20474496812f1556065409fc4df0277121c573412f8b8e2b041b486371382218c4da8b6b137a34340008af71442052456a87e91b5603b40c885e70976125c573929b01ee19bc44a411d85b20b84555814915a903e6000802515ee2c6c594867f136e2b041b48819160a24b4065811f155601ce4db8c0515ee017e1bd86351ba1009e4db8c051382218c8e08c790cfe067c690402580e6017c0138001004a2bb458a88010ffa164c04689db13b2277c6ee892b10ba16a405cc6050ce2110c28484d50be50096039805f004e000401280b9138620041ea8b1d06c6061c1a881a715c102e60398001004e017c01285930cfe20041ea836b011a276c4ec89df022a3774467892b10ba16ac02780958c0a19c4056808f8a1216140688891127102362c9882b105e19447b287a7085a0264339889f12ce25946ee8063925616ac4fe911a804b018c1ea82b715ae2ac40458375042e2ba40bb880101260092039c05f004e26d45fd882b136e24ac60280010ca23d940398aed162a164c3d381730b5501ce4da8bfb00be1944013800100e62bc42c989c313c501ce4da8bfb02da20ac4db892b0ed21e9c497807306ae26fc42e89b7180a2e3cae24073936a2fec4158f0519ca1e7c66c800115de2ac40458ab1023a2ba202fc05f1c26009c000806300e6023440087fd025e0d8c1b587050592115c0478707141a2c540e38f0515f610cc4ed89df0b22201429587950c26377466e88cf10ba207486380b321ba2b2c25282e70b921c8422685ac811f000468f8433009a2bf43ca86130b1a207441294950d86217c4ed849719ba13e422c83e90a0e03b424a87931e31023602f8027136a2fec0468b151e0a2c4a046c08d0b8e26d45fd802700be0004709806300e61b0c04a8b1d17c61c1c50a89bf10ba43747b289bd173627044db8333105e4a44657808f09b6187c0c38aa511462264187813b01f221c405c81e50e5a044e2358dd4811b26d45fd802700be0004709806300e61b0c04a8b1d17c633644db833315fe57bc2c888d92522023204ac2f5136a2fec4db8333105e0fbc9758bfb10561e9c782929102da336457e84590b220232039c4d7283a) (ReplayFast.packedGroup 6 0x26dc4da8c7b17f6054c020882b1eca01e43cf8d18808330446af94e4803b009c012804114422b041b48b390112007455580cb01de382c56a40ef95822ce44db8c7b01c71e3c126872b037614f412980e3104a38ac31086130fee06d2071c3b310460d542838fe681972c8c5608b39136a2dac1b482d90c323364510878f160a236408f80b7203e2eb49fb84a501e62b9c52281b30e520fbc06587f90d2605448f083ab1bb6208c19140cb8fee3bf417e40b78c6e029200ecac1167226d45b589b7180a0da4012878f0002007405b8ac10f1e14f405e8ad51d9e1cac0fd82d30402082a05ec2ef07b620743078e2a816f2b0459c89b711da00943c780b315aa1fa4170872b199e07ec0dd81390d2604ac05e9333071d02ce01280a58f1e093200ecac1160a029408f846105de20744b486210c2600746c0806f01920f5a044cac1167226dc63d80250f1e42cc34781dd043a2aac1aa83b301122092052c8190b5101060008041014a061c40089b517f64c1c3248647004a009c04d85c70f1e02cc55c87a104b633ba059c801136a2dac5fd89b707fa47cc6b9882d039a2a8a052c041004a020c4da8bfb014a4c1a041c8011672020c55c8c4b155d02960208025014a200459c80831572312ca3e40a5800201043238025004e026c2e3878f0d4620444db8989014a2ae43d0802f19de0fbc278850d05de207409b8997048a1884309874b00de09d43bd40a5936a2dac4db86490c8e0ff41b48d7323e620b40a680a50fe62152052c7a9142226dc8f983691382218c4df885d180a19243238235125a21341709581103a18843098d310b52119c0378463014a09d460d409b81364c1c4ed8cdd18e2200459c808315661f6ca69409b89264f941b48c131ae5010601380250f1e42cc38982f303ba17bc0c38801136e26d45fd8b6b19b201041d88dc5012a184429e89552cdd025634786150113188430981b4808331ec0c3929100823394415816d10da2a543d390491a3a0712020d2910c86191c2498c1107fa47cc16c88551059009e012800115ee0104558802707fa0da43f89409100226d45fd8b6b024620b2020c00115ee00940208aef00e6061c0948801136a2feca3a8f05070a0fbc31b8ae916ee42ac34985411f86089c1914073967e3a62020c00121661a3c0ee8e99030e2a6c40089b718f6357c5bb8ac4804f000457b802515620ff41b48801136a2feca3a929119d220b4632871315d21e7c3d484db123633fc44c82f101dd009601280010456009c3a282f902ae108405f80730b2618f417c831b02ca14547838fd31a5e01144ed89d913be045405b8ddd131221747cd85a90576584c288867108d601040e1824908bd01ce000822b02ae022419985930e8a18f418d86d100e60634045822f03fe431c05d809513b627646ee914912562e3c5ab40958c7a4a44415816d0f4e065a039c0010456164c3a2863d02ae0c0403989db13b2277c08a8ddd119e24ac42e8f9b171e02542d540898b261d1431e831b07420aac417824713b627644ef8ddd13f624ac42e85ab1142446c28889fc804f00943a280270a2a05940ab842105f2000405f822b01121fcc2cb81cb013602cc0c680f90c6e3c144ed89df12e6217486e8a491a3e0c1a059c025000202fc17c842102ae009c0b287450a2a022404d822b0fe6072c161853d01f1026e000822b0b2e16443f9874506360e84155816313b627644ef89e112e623844c4885d10c6584c04d818d09c622e48ae8619040a21ec44a88c901ee06ac140409b8b2e0c6c18080e30f66092c1288a4110f62f1435a89310e1211cc48a85ea811300943a280270a2a05940ab842105f2000405f822b0166026c0c680cb01f218dc2fa8fd305ae022207cc1051fea179c2f884971f3e0972065c74505563e840b1409b800200943a2822b017e0be42108157004e059428a80b30196026c4ed89d91bba233c4c487490a020dc416186350785026e3a2809b1059032e3a2816313b603e446740b3863608bc25a81cb100a0e1482c80b313b627646ee8cdd13123e6c86396130e9212940e186f2804f009421082f9000202fc11580270b2208bc0658103811606341158591045e1fcc3a2815706360e842718103105e276c4ef89e112e6377446b885d10c606546b8848704ba07cc7f486b505ee078c43b410385560e841158591045e165c3f981570e8a191c324848703e6040c0f186b512de2fec5b5885502c5040e2cb85910b2a0c6c43d845f112a053407b89db11c2272a065c025000208ac0138591045e055c21082f9017e1d140a48273116a1ecc065807313b625cc24381f314a61ad438281dd06f6023c34c84c119fe29dc4aa853d0206179a065c3a1000208ac2c8822f116a1fcc3a28157063618dc06589d902c605343cf887b04a21c7c67f82f105fe12ec1bd80d903e6023ca0a81dd07661ad435e838c819718dc000822b0b2208bc45a815718f2121c0f98a530d6a1c140ee837b011e130467f89830bcd023e17880d90659009e013802502ae108417c8001017e08ac04780cb004a1084013874500e605244ed8529119d023e368874502ae0004115822f02760634047813d129e2764863882b092e1e7c70c413d845e47dc18d8c79125a45140aa82df08d611c44c9800f0d622614387413b845e1d14000822b00e6276c66e88cf2092)) (q (ReplayFast.packedGroup 6 0x164c3c790b30e261a3c17981c908c21ecc2d4811b128500762c987450c7a0be418d83a1055620bc5bc89db13b2277c2308ddd1256262411a885d05e616ac88d83570c0a14440b28515015625c4284850b0d0a1d2c42682490cd9001e00282f90e8a0004115831b004a1a8c003801d0f660fdc044818d05b60ed400f8165005e072c4ed89d913be03e468f88d7204623b442e863704ba0e3486e8fe904a20c5a00fc74500ee08bc5f7885e803b001c00282f90e8a000405f822b004a1a8c0a981650a2a03cc342822f096a0e142c889db13b204b482c8ddd13121d2423a8de2800f0014012878f0d460e84155800713b6276446b88e111da00743d980ff003e063427183b51bee36641888313025603b40ee80c903e1007e012872b0f1e07ec66787f71342216a00ec025000a0aac3a2800713b6235c1d08001045600740c682d90d46038c02d401d804a1cac00e4007800a0aac3a2802502c633a46728515045e18dc04a4005803e0014012878f0002001c0598af7165201042c989b7180a16ac2d480c908c20bcc59190f929ae314a059c007003e0014012878f0002023405980418ffa20040c38705008102ce2c989b7136a30145fd85a903ce03c2046cac50c7a0fdc6db93dd13b61c1463880fd1001010659f84fe800f007c0128007100203ac0c34007800e0104591800500022bdc2c98b291442007c17a8383004a1e3c4db89bf1382301487c885d10c616ac2d48511019211840758aab1bc202940c38441084610dc0d4808c814b24ac2c9860500c6142c07488a0811b1104082872b0ac60dd432d86ce80830014000800715ee164c012878f21661c4c34782f3039202da003c383000a00943c786a3000e164c020808d163a026c4ed8ddd18e216a440084610936061a04dc63d185e1bac328889f00c625944db8673085a2002031c593180a018a046c63d0b2602344ed89d913be3774638892b10ba16a405c87fc811b18f4415816d0f4e1944046866d10024cac44f89b713fa1332003c005003e0094000863d0082551c5778f0110561c2c4ed8ad718e2001c0c388008083001431e801f004a1e3c00090b30e261a3c0e48187100226d45fd8d431055007e00280250f1e000400f809b15ee2ca45608ad50b262ce417089b721f230140208b2281371fa4351803f082a276c4ec89df18e224ac42e880106a2164c31e807901724f7203cc5931bf230ba01fcab1158a18f406f401f800a009400f89b517f600fc594928d157500fe012801f136e3014002878f000201e457b8ac10b2600fc59185a921f2118416c849b155501e60028025003e26d45fd89b7180a000401d803f0c7a4c1a01fc593014a009201dd28d1561007e3c7880106c6061c6e88c090a92126a00ec78f103a1884309806f03fa26848cb4005804a0014594801d003e523c01d86ed105e032c086403b959e06040448aa4803f0074012801f00ee03ca00fc01d000a00045788b29004a1e3c57f81530c862c7401d8187175a128400f8ae08077207430982a8803b0014594952f15760d4459c89b7136a2fec5b58c8f003a2b3c6778027a52200fa00ec005165254bc55d8b39136a2fec6478aff136e31ec012801d000a2ca4a978abb167226d45fd8c8f15fe00943c780b3017a14f200ec0e315490016012801d0cf61a14002809b004e01dc74c8b23159a2a8ca4a8181186203e2013c09b000a00743428027004a03145918acd292a01e40c0803b154503163f7867b0f1e0bcc74c80b788c2061c437409b800a007433d8b76800b007434287f10fde009404d80050fd202dc5608b2306d22ce43898095136e26d43088b6b12aa031205bc005013600743428025016e061c40089b7136a23b45fd8cef14b61d1c31b80951546292c1da8acc812b1e3c38982f30762371404a40b78cf61bf2002c01d0d0a1fbc01380250f1e00140c38801136e301407780b7164503be012878f004e00743f78005030e20044e08863136a2dac5fd89b718f630140b7868d0d0a1fc405b930715722a8ca4e92910c8e46ac5a78d7110e1026e00e8685004e00943c7809b15822c8c582836905e611845b9409b803a009c012878f0002026c179846101de20042f7818681df1fbc73740b78fde02963c78041a4f60bca002c2ef07b6207459a86210c260014698401d804a007402080a500ee03cc56a80ef030e2aac07c88010e5614f44db82d3042631ec6af83751df50296020801d004e009458280a5023e02263c7963b29ae126c4118088814b0104013801d02462c8c582802501d6061c40089b519b202dc9fb8ae7003f1ca43c781bb014a20d4129866717b2162c2b887ed00360b5400f4005800a01ba091cb05004a1a3c0a98e99023f314c0c3930480830074012804100ee032c0c38801136a2fec07986c3021b18dc07cc0250f1e1cac07c87f701c21b1c2408d03036a188430a40f9804a1e3c09c872b00ee03cc85587f90d261504a7984c7028e189416287ed05aa3b0c0378613104903ce85582f516ee1a4c2a0815101e60c8c29e8411271903ce411822c80ef246c14480e10c22043461f4041803a0ccc0138025000201040778187100226d45fd8079100226d466c8bfb016e05b4782882b25222bf422c87a700ee4c12077c01d019730b401240898922125203cc5370a4d010600090b30d1e3a640ee81871002) (q (ReplayFast.packedGroup 6 0x233c50b87c4803f001400f802b0e760004408804714422bdc58d8ad508ca27cc3fe8b23136e26f463c8c0518f6343402b818718a62aac12b9015076a0c4c0668a4914aa3e6c40c84df1a3e2b9a02bc04700022bdc0028b1b08ca1ff44df885d137a2e6c00f802b15aa27cc591830100be01dc1f783f507e6015c86e806d012a022c3388559193501b63bf95ad00fe146c04f877f2b5a146c036802b01464cbc15e92f280af00ac56a83f307ea0c0458d84650ffa26fc42e89bd173626dc63c8b230cfa1cec408863700fe1884309806f04ea029464d8561130217f4045893b125e015c0d687791a7a27da052c5650e69017e0238b1b000a007c4f98b230cfa11943fe805b00bd01de1768af7163611943fe89c110c626f45cd89b7180a31e4591802b15aa0114399807710460dc4097832b14ce2c1203bcb1b14421dfc39d88112b5a14ac28d8a5525ea1184ad783a280b71dfc02e4047800a007c0158001008e0fdca4b83ff080227e4562805b030e2a5c40089f3136e2b346028c7b00c3065433e8707100226d45fd89bd173626dc63c8caf061e01dc30f887101d207943ee405b80560fdc562877f1b0e2b34383867d1b4e26dc4de89b51736336402d8363086604bc309851b280e539488c86f10b1a1f2a02dc3f70056361c5668da7137e21744da8bfb137a2e6c20083ff07de018486e805a814756b428d806d00d60bb423b80a7265e1a7c2978dda812b369c4df885d21ba56c4045405b8cfa1c1c176830100561dfc6578feb0f3e11dc04595ad00b601ac036851b014e4cbc979869f1bb60af4297408b8c42184cadc809480c30bb41f7882929ca10141008a3f0ff2022c1b04047800a007c015873b008e01840518187024226dc4da89c118f623b45fd8863014a3cbc4d3804518ca058445f814f15421ccc04a40a58242270443189b517f626dc5658a9713f21ccc5a78707061e31949488bab10e1028e03086d1000a007c015877f086601b4309851b011218dc9ee845709fa4cbc04fcb750342006a04ac5fd111220044db8c0503d61c1c42c82f7213e4a52045c69d021501860238005003e00ac0308187100226dc4da8c7b11da2fec4f98aa3159a0ed40518f6480c3001400f802b0efe00046c38acd00c20d8c219806d0a36022431b93dd105e1c1422b89db1a3e13f40268cdd08b23b542b980ed1f864aea044c61300ff1dfc02d4061900226d45fd8f6500bb18dc02d86130865016e0cd95ac808f001400f802b00022bb456289f315de1c1c39d8da7136e26f44da93dd18f623b45cd8bfb0c8e190c3248bab00fe2ba4462814f025e2a6a015c77f01ae00ac017c613028900ae46a82f526360eac1d7841304c6005c03785210c420df2013c19b0c2e0096310806e803f001439d80011022007c5108af716362b042328369167226dc4da89c1180a2dac4318025164619f401387e915aa1ccc3e28205008a382c0178f9b005501160d683b9086d00ae0158a550a2500be33e8877148226442898dd508e61de2013c67d167226fc42e89b718f6301463c836908ca288439d8811003a2aac16c819525fa47cc187919d004e292443d8a550a6a0fe433885610aca027a013c36905b22ce44da8b6b068208141a1861900ba26dc63c8c7b25fa30140ca867d137e21748f9919d149221ec52a8da9112a2d42012c0470009007e002873b0002011402d80610fd2007c0c38ec1100226d45b58bfb136e23b463d816f19de4a4463280250f5a19b401388bf005e053c4968a95142e0d0203bc67d0e0e20044da8bfb136e0e9c187919d10f619b2038c6470c92136c44c90d71a610186002805b000201140c38801136a2fec4db8c7b180a05bc948806100e252741ff83fd09ba0e9c30f866d156e0654383867d061e21ec438892d03ca044c07440718efe20b4417879f0c6e11dc22583230c42184c037840b2636098c21c4061900226d45fd929116d62bb45588aef16762a6c38383fd19d20e9c16c88b9233a02d4416405b808a061c40089c110c626d45b58bfb000a1cec36880490fd23b040c38cef252228d479982a7155a43b454a4049800a1dfc3da86970eba146c23b80d713fe112c20582fd26360eac6338621064501160038005003a1fa439d802514be26dc4da8bfb14b600040038005003a007c3f4873b004a009c677877f0c6e2eac3cf847705e2191c32485fd118e066c00895ad0c4201bc0228ab713ea075c4e0886303ee2ccc13a81f7050233cc23986b6808b19243218369167206c44da402f8cfa1b6c3698ab700c22db43fe4027955a2b2c4fc836916721c1c33e89b7136a10349ee8c0516d6191c324861f0006467450b91b280071fcc8bc8002804b2c4c55c8acd03ae0da4170870311d5007e55884e507fa0da44db89b517f62dac562957919fa009a00ec77f01ae0f6c40e8b610c42184cacf4007800a1dfc3da8697231a11dc3af851b05e20044ad686210092098414680d9065d001600282f9000202fc1158745063600943c780070c7a164c00e801f031a00bc0b285151e0e05647e989d913be0294020c85d0a2100be00280010456001c2c987450c7a009405f878f003a0ccc17c82f308c216a44a189010c0a1424038808b045d007e11585930e8a18f417c82ed003e059428a86851e0e05647e9804513b21ecc095898907b6073c3a5401f8456) (ReplayFast.packedGroup 6 0x1cec00e87b31b6e25b44ed89d9022a377449585ab0b523e6c88d860508d602ac2a9850f01a22244494401d800e000400d822b0b261d1400782ed07b600dc4a185ab01922e8a00dc00f000e0014000801b15ee164c66089f316362c8c1608da715ce013439b8d1f00262c1200cc63d0b2626dc4da89bf1ca630144958bfb13c6217400c85a90c0a05b432784431aa5006e00e800f000e001439d80010036164c31e801f07ee36dc4b693dd00f2276429984d51256181422185530a1e2d9c2c2401f8c7a164c00f89db13b2277c6ee892b10ba00642d585a90c0a446c28886710886249c4fe401f8c7a164c3288c2f02da20ac04d842d0072157c14f40118c7a164c4da8e5317f6004200dc01b198227cc5768da715dd00760078007000a1cec0008801136a2fec328801d003726d45fd89b712560c046178db707de2b1462a812b197a1142007c0070002003c351801b09c6007c18d874504560aac0c6863d251a164c16c875916ba27641758d2b038224ac302911b089e02c40c48851113203da00fc01b09c6001400780070002007c57b8593100226dc60285a908c205f200fc01b000a001c39d800109c620044da8bfb0076194400ec5930c7a278c6db809a80370014660800e8023026c4f1400f800e00143bf80011022006c00780110e8a08ac0ab82ab0c7a36dc2c98247003a2762008d0710706004457b8b1b1582164c59c846506d20b841608d31136a2704738919d15ce2dac6c8886308e619f41a38045164617ac5c583b7018100460088383007e164c1b48ab7138618f46db8ab913b21ed434b892b14c1006e00d87450456055c155818d251a18f42c989d916ba0076495867b06ca298200dc4e30e76006c5108af716362b04555837f0b264cac23282d9136e033c06682bf1ce2264c1e3847314aa0bdc5168dc68037138c008c73b0c7a20044da8bfb007654b42c989c31ca6278a007c00700020c04007874504560e8415587b30c7a164c94683db05de276c4ec8ddd1256181c0958c551c56109c0bf85ab002203241b1832a8023276c4708ddd13b2164c08a85ab00c60d1c083400f800e003c3f48ad5155a32b4617400f800e00041ed82ef0022003c17780050efe20741ed8007000200741b18b33065605ec0f6862701b214fc34e814b11ee08843ef801b1aa2276c22b8c16803b003c00280070002252c609801b807654b44e180c6801f0bbc1ed80070002003c008caf71582164c1b48be51a61003e31e8007800a001c0078cc900561a443bf80e108ee148ca6287d910c9003e00280070d221dfc000802f001e00440c684e30e8a0aac3d983b50e5606ecb1988650d8e310c0ee81f908fa06d44ea814711a6009c5fd82b480230004002877f000e00bc00780110e56219400d81bb03f258cc34886c708fa310c0da8147004e18dc00e8ac101b62e7c041401d830e49aa00dc7f502be08e2008c1871d821fa4002800115aa2ab44fc8ac5167226d45fd8b6b23660d0c647820100222b3430c8ce50c8e192450b807080231ed494e400f8d221dfc1488729146e146ca2795ad0d4e0092003c0050e760004408801f06361d141158157000e00ac3d983f7001e063416d801113e60594417867d13b6277c1e6897310ba347c12e81f31fd21c2486e86b302ba1aba008c01f0e8a0014003802b0f660fdc000822b001e063416d81570c6e12d43238649020a3fd42f385f104ba07cc4f98165066e19f43848125025658348038df70b2a165c3d688ef08be25cc6ac400f803e0014003802b0f660ccc0ab87450efe00041768d8702ca19f401e836300ba0044035852b0c26146c007819b00361fe429e8e35285a3f0a007c3f7105e277c42e89db02ca08ac18d822f079a164442f8ce320b20ba417384a5001e24e42c28675003900f600f8157000a001c6c381650cfa1d1401587b307ee0ccc3bf800100b620bc4f088630022184c41283b3101a022408e801d905e276c66e816504560c6c11783cd0b22217c2e882e905ce05d2008c005000e1dfc00895ad0c424fbc0374007803e055c000822b0e8a00143bf873b07420aac003818d09c60b6400e802f0f660ed441782af13b627644f0824511ae23b4431849906aa40546b88ee723e657b2017c0050efe00bc002877f01ae4c6c4d4803d008e319c13484392831011e98d83ad04c60094412401d803e0aac003818d05b2138c1d08157000208ac3a2831b000a18dc25a86470c92017c00e81650cfa00f43d983b5008e23bc47e89db071a10d473282ad04ee1afa01ec77f01ae4c6c013812504c6148c6f3401d800a1dfc3da869700922e2c3af875d22961c7c53b843f0fda0b541364007803e0aac1d08745000a1dfc003801d0f6600f41b180570c26146c41283b300be20bc20c89d880bf18dc0cd40578efe0044ad6862100de0b5428f81f727ea0ca410480d90fee489c2918a37047500f600f8745000a00743d98157000e059433e80ff05560e84000822b06361cec02b882f048e276c4ec89df13c216542cb88e111da217443187c51faa186486e82050e5a2284460803d211e0e2c12a4057803e1d14002801d0f66055c00381650cfa03fc18082ab07420004115831b0efe18dc3238649033656b4310806f04ea011c47e89db008a269c33e85fd11120bdc23995f30b2e285c19088df180a034442c404791c2)))) (q (q (ReplayFast.packedGroup 6 0x19f400a802f0b321fcc4db8c79164e32844e08863137a2e6c4c4892b18f626d40168ad301222afc13f876b081e26740f182051e121cfc440402d8e0e0ed46af843103c6001c4ce82bb0ed6103a004c02500122a8c60a80011a8a2c82004c001004a007c38387ff136e31e461c8cd100125144597400980021c1c3ff89b517f626f45cd89b7187231e433e8009155200e4948803a8013000438387ff136a2fec4de8b9b144e19f46578cd9136e31ec63c803d252219b40168009160600fc1c2859b0b3a00dc426402d8e0e1ffc4da8bfb137a2e6c513867d195e4a442fe88c71382218c02a83c929f5002638387ff136a2fec4de8b9b144e19f465792910cda222c4db8c7b18f2169400492fd13ce0b7c06940098e0e1ffc4da8bfb137a2e6c513867d195e4a44336888b136e31ec2d2802d0012034c503402d8b8e1c1c3ff89b517f626f45cd8a270cfa32bc336861f16d626fc4db802d0fe601041fe882d016a21aa020c001157e42d4405402d80020f4463c892d05b20b7c0748abf0c1600b47028531092e229201fc67d125a451416f8001165e287458185df0caa254a01ec7070ffe26d45fd89bd1736289c4db95990cfa31e461c80391382218c01e920d0802566c11f8280807b1c1c01dc99b1c4100e63ba8815050a1ac201bc0010cfa1c1c50e82dd03c6281c12b8311178a1acc0b3833c80572674465402580520054015802900ca305461c8024805f0004017402b805600a4018cd4b002a3092015c00100520194397801f0f7a00542ec802b0e1a2b943318b030b322004017c9b7136a24b466582d906b100ae000802b002a2c9c3de8a1d0e5e1ffc4db89b5138231e463d88630d5e1ac465081e3005e2b4c0488abf05b23fcc4968599133a06e458183c90cc6103c2378ae4805f00043de8a1d0e5e332c2cc899d1606232c3318ae508de0ed420780311d7900ae00080150f7a1cbc2d2802b0e1a1aac572823d15a6024455f82d90cc62c0c2cc91c9198500ae0008015164e1db43b58a1d0e5e209c36887ff136e26fc4e08c7918f62174431802b15a6024455f82d91fe624b40dc83c90972103c1e8888f121626740f18a070d6601ec025807d098a0fe2015c0010ffe270443189b718f626d400a8b270eda287439782db19960ed47f9859903722c0c0cc8abe80530004145401f8002007c135818d04560374006842100521cbc08886e28053000400f826b031a08ac67389c717f6037417c800d02ae1d1401481650a2a2d341c2816304ba347c11740298002007c135818d0456339c4e68ddd01ba108417c800d072200ac1a585a9020600a2015c22b090e00a6000874504d612d403a822e803f000400f84f51535007e0c38001003e009e58c8d4f1541007e00f8027100226dc61c8ce7000220044de8d0d136e31ec6028c79143a2b943e6870d032a0c3c26f84e71f3602043f8868104ae00a2013c00100ca2aa44f88aab153220046e5870d08e20b044db89bd136a26fc72980970eea1dcc6b687f3180a2e6c5fd8b6b10ba16c4813816714e60f44551866d235627cc54a401f830e000400f8af51c962a6a00fc001004e007c6a78b18803f00040138801136e30e400f872f002a164c61285d9125a0b640158091157d007e40089b71872009c00f8ce7000220044da8bfb136e31ec6028a1d165e2c845d5929100c1007e0138e4b00021b442678a1d090e007a015c00105b62b4c99580970616392200fc001165e20044da8cd917f64fa4a318b0302da007c5c286550b99009e0008065155227c45508aab1b96200472980970eea26dc4de89b5137e30e45cd8bfb10ba205c81383cf085229cc0508a9c8017002c3fe402580022c6404b8b58800f167c2d0884d107e1b140038608803f16445fd8f310e7100765658ac51a7a2b0a00dc5931e7500064208000803318fc0c2867280230b642888c0517a6164c7f98235125a21343968339112a228407b8d99226e003e03180078c7612da002c5a90c720c9c9128e9d219e1344133400180020014003800f0036004411587450032055c00f863d1b6e00743d9401f8d22164c3bf89db1bba16a42308024803b1a443bf882b105e1e7c1f7831d003900662c98745031a0c6c39d8019003e1ecc6db82db13e627641f6892c803f18f41c182f5004e27644ef8041003d009e1c185930c7a19440b6882f003e23ec4b290270ce619c4061842f110a01640278943006e10b404e401f980a417400f40198b2618f45c78943129230145fd8b9112ca19440b690270ce63fa44f186b70cfa1c240f28bc68023006c0c3800f000e00143bf8001100226dc602801115ee164c2d4846100321a44012c72b0d8d00660c38801136e301457b8aab0b2616a499580cd137e21742888a2118f62c6c1d18a4d1abe006400fcc050b2616a4235914516b6018a00ccd1f08810046000801b030e20044da8bfb001e001c002877f0e760044348863d185e20ac1f7879f063a007400c808c803b0bd40a083488023061c40089b517f618f4415816d185e26fc42e89b7125631ec39d86511b6e004454d8aed204e19cc04c8039035a10ac44f888b0e0e19f400e87f321c60c4a00ec6070dee467200dc005003e1a440038001003608ac2c987450c7a00743d982911b6e28dc4ec85011b9d007e00d8157000e000400d822b0b261d1431e8301000a) (ReplayFast.packedGroup 6 0x271c4e88ddd19ba240442e80250da2121c277801b003e181c00288ad01f640942d4906d088d0016014872f0036002c277860711b63e3c19a8189000a2ac2012c00b00c6007604b856c8027004c014872f002a009403084570ffa26dc602801d006900960048029002a004c1768b551af601140ee83b3008e013c901848f08a613cc22b8e13059e43ac6e3802680270024014857d0e5e00ac0128027002600dc383804880570024026800b06c61cdc95785730052008c2be8015059e13f4120872f13ca396c4e68ddd00d20cfc064806b00120bb4015806f066202bc080810f2ae101ae00480190052008c3978241003600544f289cd1bba15f41678e5b00d216a42308e131d1a0cfc05689d110ba31c46fd8cdd009a1cdc2b984fd05da056c0d780d1002e222c2a8858b09f2125c258806b0a220c9cab8866d15f62bf43d28ca280d32bbc3838aec80cf00242a28543240500d601a802680c70da401e405598e20742029c00905da2cfc017404584ca0022005c05300ce00b403480290e5e16640058063095e08046aa804511c6240c02a40698052014c033802d00c6002c40089b519b21a3c39787bd126a355a033c00b0052018c032c0090f7a1c4c67f82f11235018e0298025001600a4030803d05c2009c39780150096018c018870d05721ffc004872f002a012c012803d05c226dc4968593007200b43de871f05a233fc2f6808680c7005402593030f7a1cbc2c985990072198c016406180320dda00ec09718f230e440a8ed107762b2c33f801c80bf1cbc014405d8012085c1b7809280a700240058029002a372c3b3821d012d01461208008806b015c0184023841a0022005c009001600dc0148015007e1a14397837b004607ec395803301aa268442d86cb00720b5c23085932be5008e0048019001600dc0148015007e1a1401280410e5e009c38387ff136e26d44e08c0516d6218c009803100c6015c9d3939d097e118416b82ed27ae00f402f80668027002439b8241009a00e42c9801300ba347c016400b8016008c40089b7187200d4622807a806b12f400440118cd20022005c0090022008c3ff89b71872018401a8033001500d60398008805f4ecc0044011801212f4011400b80520054397802f100626fc42e89b516d626f45cd89b7187230140088bd3001500465008af115622b5c17083c5002100be4fc800b1589008e0148015012e0784011870721962b32011d0cb1595007e0b48a0080330c040044011a67a0fec00c40098012138c00886d100e2007c330879f0f6a1ef44aa8085001a1d145d28413226a1eca00fc1870011004600484e30052005402d80650e5e00440c3807108360e4408882f90f661a1484a894f003e0974329822f006a068c115401f8d46347c1b68282802300a403280150e5e0024271801f1c26061c0388c250222273401a9157045d002601480650e5e002400880230f7a4eac24b802f045e13a401d402f8012008c34780291152171c25782010f7a4eac389801100760e4400a800d05f20194088831b0e5e2d644f489cd1c7e23840ee8051055600bc8ae83450456063c05490d70dc6408c654889480a31a3c1b98ff700a5008e008803b072200a400a800d05f20194088872f02ca1a14011822f0b3209e2011c029002a004417c81650d0a00ec1c8800d00ca04443978009034627a411580c900ee17b486a85c10916120c03a827d00d22d2c0b8808900f9004601480650e5e002401187bd2756125c0088801136a33646a783270059004600480230d1e00a445487bd27561c4c03280150e5e1a8c045803f100226dc4da89bf18f62dac66c885d00a200f401780392656033400840518d1e016c1b980251fee357c0ee8052805f002401485ed07a60142011c02900ca005401188011a9e1cbc016803f006e1664342802e80ef1ca4040402380fe00a403280150e5e0024045803d007e00dc34280230072164c017880080470b6400a803f00821cac39785a50b7217b403b848b090601e4011806901ca2d2c01290d505fa05c4041408b8052353c032408985fa020e71b8cea8103122403b407f820a00a400a805b00ca1cbc68f8801136e30e463d950900c200fc01280310d0a0ed416d870b0626491406480390bda3e1413e407d8076206c4e38be9139e26343d982ab0636059434282bb08da0f042d0859f0806213412883930c061d3203dcacd0e162b0a00cc8130032387203cc72b194e06d40dd8a7080ef17b44a68a0b251d0026004803b00521cbc0c681570636007c2d28015001a10840888c251d1a274c2d0859f10c60e444f48e3f03ca078c4ce87211196222403d8ebc800300040fa4075800217fa038c0010add01b600080dc80d7000408c40638002060a030c0012ab1017e000831e80bb000410c405b8002024202cc0010451015e000872280ab0004694404f80024b6a025c0010bb101260008622808f0004a0240458002284a020c001143900fe0008b26807b000455f403b800209aa01cc00115e900de0008b2080630004572402d80022c0a015c00107d5009e0008b18804b000456940098002009c0008025001200ac0188b208057000400480150cfa1c1c032872f004a1ffc4db89bd138231e463d8b9b10c633441388b27005e32843f9802d079206b42188311087a078c01582cc805b000439787070ffe)) (q (ReplayFast.packedGroup 5 0xcfc23080c900121e44012400f8052004400540018052002c000872e80170014001801300521cbc0b2801505f21a140068157102627344e789d11bba263442e82bb003a08ac2c98b4d00320aac005822f022e3a744fd8932801700140018029002a00340b28157003a08ac5a6825d0e6e1cbc17c80190556171c0118637000e17c4005804d024e00840078da1048600ac3ef8b972191008e00280130d0a1b8c17282e30b26204c4e7898d0576274442e89c7120227346fd897d06ae142c4268911147a12a43d282070dd10066001800500520054006816502ae00741158b4d04ba0be4342805b0f66008c11784b500310076002800300520054006872f02ca204c4e68cdd003a08bc329805104b9007600180290e5e005417c800d003a001c00d8044800f000c00280130556059440989cf131a0aec4e3890117d21a143d980ff08da0eec1f89397071a04c41258251049e001a00ec0050026000c0148015001a1cbc0b282f91026273c4c682bb138e24040ab868500b61ecc00e822f096a09bc2cc8cbd135a142c6c88133026a1e9422f401d803a0112009c0030635001601d8003800a006c00980028013126c004400180020022017c087001100b601980088057010c00440279506002200cc01919ed0096a068008803b0bb4004401b85de002200bc1fb0011003e0f6800880170dec004400380120014014801500b61cbc177800b0082009c01f8063007a012c001802d100218e42cc89b7137a26d4496823512562e6c66c82e5244a0c9c44380ed092e003c01b87bd05a21c7c00b8a2b00b203645c340178012039c3de82ef15061b0438f92650e024b840338214801f1c1c70840038012002c01480150096001402d803d00c600fc013872f05de000c01b848700620f544db8c050986015a001c041000a0e0c38387ff136e26f44df8c051736217499e80170072164c8f98e71233a08d4288846b00062134450800e802f00242818004801700240028029002a016c397882705de025c00e802511ca002c40c88131cb6006c6e589c70e0a0d8c277890105a2013430392af025633ac6fa9265002e043c9bf854b0446023a005c029002a025c002805b0012001417782410d820ecc0054025803a00a400a8097000a016c243801b8036372a00ec029002a001402d801c802700241bd81fb01aa00ba005d0eb01ea3922002c009000a00cc005836303f60354014872f00a61cac6678063177a2cdc3b38c3b08c20ecc5fa8012803f33144e64013a82e002a002c029002a004c002800b00c6025c00580630037204c02a89cc800b0024267800b0026018c014872f002a025c1208813139a) (q (ReplayFast.packedGroup 3 0x340ab800f04ba121c0004009800a000c003805f0012002c1a5822b003e204a007c003000a08ac4098c9d171d002e02e80008013000c036800c800f00b400180290e5e00540068421000e006c00280031026274442e89cd19ba25cc0ab8051004e011412e81dd045e12d435a8ff91e55001e001800500521cbc00a8421001a00043de871f00c20b4402880ff021217b467f802e8003000c0028029002a003417c872f02ca002c3518001045e12d42cc8dc9129e2594329825d0b7208ac409897d1d3a23644e6850b1bba17cc6f1400180060014014872f002a0be40068001001e001c40989cd1bba08ac005801721c2) (ReplayFast.packedGroup 2 0x280030012001c115800100da003440989cd19ba00a43de93ab092e002c11784b5218d002e000802900ca002600280030026002415580070456017c0ab80010da201b400684211026003c94089cd138e1d1466e8901001608bc25a810904de02ec1de90c68017000c02f800700da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h58 h59 h61 h76 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R u32 Z1544 32),Z2289⟩,⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z506 76),Z3620,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3791,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u84 (R u76 Z1421 76) 84),(R u48 Z2016 48),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3937,Z950,Z950⟩,(R Z1582 u96 96),Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2537⟩,⟨⟨(R u76 Z575 76),Z3661,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1303,Z4156,Z1303,Z1303⟩,Z1892,Z2681⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,(R u57 Z2083 57),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u120 Z3292 120) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z3959,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u1 Z1644 1),(R u48 Z2387 48)⟩,⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4076,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2579⟩,⟨⟨Z609,Z3706,Z609,Z609⟩,(R Z1344 u59 59),(R u70 Z1941 70),Z2706⟩,⟨⟨(R u1 Z808 1),Z3864,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R (R Z2167 u105 105) u122 122),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3983,Z1037,Z1037⟩,Z1693,Z2425⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1374 u123 123),(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨Z852,Z3886,Z852,Z852⟩,Z1525,(R (R Z2219 u105 105) u123 123),(R u128 (R u120 Z2896 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3095 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z919 u20 20),Z3921,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1549,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,Z1866,Z2650⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,(R u120 Z2040 120),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z982 84),Z3941,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u32 Z1588 32),Z2372⟩,⟨⟨(R u1 Z370 1),Z3477,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4061,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2553⟩,⟨⟨(R u76 Z579 76),Z3670,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1317 u122 122),Z4161,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1902 u69 69),(R u120 Z2685 120)⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,(R Z1476 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2821⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,⟨Z1008,Z3965,Z1008,Z1008⟩,(R u1 Z1653 1),(R u48 Z2392 48)⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,Z1796,(R Z2589 u122 122)⟩,⟨⟨Z616,Z3712,Z616,Z616⟩,(R Z1348 u59 59),(R u70 Z1949 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1493 32),Z2181,Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1699,(R Z2431 u112 112)⟩,⟨⟨Z466,Z3587,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1832,(R Z2620 u59 59)⟩,⟨⟨(R Z656 u46 46),Z3761,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1382 32),(R u71 Z1988 71),Z2758⟩,⟨⟨(R Z868 u20 20),Z3898,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1530 u96 96),Z2251,(R u128 (R u120 Z2903 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z928 84),Z3927,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1571,Z2311⟩,⟨⟨(R u71 Z313 71),Z3420,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,(R u121 Z2519 121)⟩,⟨⟨(R u76 Z556 76),Z3644,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1876 u5 5),(R (R Z2673 u20 20) u56 56)⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),(R u57 Z2067 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z989 84),Z3949,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u32 Z1599 32),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4066,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R Z2563 u58 58)⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,(R Z1321 u122 122),(R u6 Z1915 6),(R u84 Z2689 84)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3841,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1480 u125 125),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1661,Z2398⟩,⟨⟨(R Z442 u12 12),Z3559,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u120 Z1193 120),Z4087,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1800,Z2594⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,Z1359,Z1958,Z2729⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R (R Z2193 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z490,Z3594,Z490,Z490⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1839,Z2632⟩,⟨⟨(R u70 Z668 70),Z3776,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u76 Z1404 76),(R u71 Z1999 71),Z2762⟩,⟨⟨Z876,Z3907,Z876,Z876⟩,(R u32 Z1535 32),(R u76 Z2258 76),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3933,Z935,Z935⟩,Z1576,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R u121 Z2528 121)⟩,⟨⟨(R u76 Z563 76),Z3653,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u57 Z2076 57),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z3955,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2383 48)⟩,⟨⟨Z391,Z3501,Z391,Z391⟩,⟨(R u71 Z1144 71),Z4071,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2570⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1330,(R Z1926 u46 46),(R u84 Z2693 84)⟩,⟨⟨(R u1 Z800 1),Z3860,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1484 32),Z2161,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3975,Z1031,Z1031⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨(R u76 Z450 76),Z3568,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1220 57),Z4103,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1821 u44 44),Z2606⟩,⟨⟨(R Z631 u69 69),Z3735,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1370 u123 123),(R u7 Z1968 7),Z2739⟩,⟨⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2201,(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3380,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R Z499 u12 12),Z3614,(R Z499 u12 12),(R Z499 u12 12)⟩,⟨(R u121 Z1258 121),Z4123,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1848,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u76 Z1411 76),(R u71 Z2004 71),(R Z2777 u56 56)⟩,⟨⟨(R u84 Z884 84),Z3911,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1539 32),(R u76 Z2265 76),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z3918,Z909,Z909⟩,Z1545,Z2294⟩,⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4004,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z507 76),Z3627,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1270,Z4130,Z1270,Z1270⟩,Z1858,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3794,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u48 Z2022 48),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3200 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z978 84),Z3938,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1583 u96 96),Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,Z2541⟩,⟨⟨(R u76 Z576 76),Z3663,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1307,Z4157,Z1307,Z1307⟩,Z1895,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2086,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u120 Z3295 120) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),Z3960,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u1 Z1647 1),(R u48 Z2388 48)⟩,⟨⟨(R u65 Z408 65),Z3522,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2583⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,(R Z1345 u59 59),(R u70 Z1944 70),Z2710⟩,⟨⟨(R u1 Z809 1),Z3866,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1490,(R (R Z2168 u105 105) u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z3984,Z1039,Z1039⟩,Z1695,Z2427⟩,⟨⟨(R u76 Z459 76),Z3578,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1231 57),Z4110,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u7 Z1977 7),(R Z2751 u125 125)⟩,⟨⟨Z854,Z3895,Z854,Z854⟩,Z1526,(R (R Z2220 u105 105) u123 123),(R u128 (R u120 Z2899 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3097 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z921 u20 20),Z3922,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1550,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z516,Z3635,Z516,Z516⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,Z1869,Z2655⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1449,(R u120 Z2043 120),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z986 84),Z3942,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u32 Z1590 32),Z2374⟩,⟨⟨(R u1 Z373 1),Z3481,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4062,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2554⟩,⟨⟨Z580,Z3675,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4165,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1905,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3835,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1477 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2823⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3318,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1013,Z3966,Z1013,Z1013⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨Z428,Z3547,Z428,Z428⟩,⟨Z1163,Z4083,Z1163,Z1163⟩,Z1797,(R Z2591 u122 122)⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,Z1349,(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1494 32),Z2185,Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1701,(R Z2432 u112 112)⟩,⟨⟨Z472,Z3589,Z472,Z472⟩,⟨Z1237,Z4114,Z1237,Z1237⟩,Z1834,Z2623⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1388 32),(R u71 Z1991 71),Z2759⟩,⟨⟨(R u84 Z872 84),Z3900,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1531 u96 96),Z2252,(R u128 (R u120 Z2905 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z929 84),Z3928,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1572,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨(R u76 Z557 76),Z3645,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R u57 Z2070 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z992 84),Z3950,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u32 Z1601 32),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3491,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),Z4067,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,(R Z2565 u58 58)⟩,⟨⟨Z596,Z3691,Z596,Z596⟩,Z1322,(R u6 Z1918 6),(R u120 Z2690 120)⟩,⟨⟨Z792,Z3854,Z792,Z792⟩,Z1481,Z2154,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3322,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨(R Z443 u12 12),Z3563,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4088,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1805,Z2595⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u7 Z1962 7),Z2732⟩,⟨⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,(R (R Z2194 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨(R u121 Z1252 121),Z4120,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1841,Z2633⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R u71 Z2000 71),Z2770⟩,⟨⟨Z878,Z3908,Z878,Z878⟩,(R u32 Z1536 32),(R u76 Z2259 76),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3934,Z937,Z937⟩,Z1578,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3430,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨(R u76 Z568 76),Z3654,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1296,Z4152,Z1296,Z1296⟩,Z1886,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z721 71),Z3818,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,(R u57 Z2078 57),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z3956,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨(R u65 Z396 65),Z3505,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4072,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2573⟩,⟨⟨(R Z604 u5 5),Z3699,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1334,(R u70 Z1935 70),Z2700⟩,⟨⟨(R u1 Z802 1),Z3861,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1485 32),(R (R Z2164 u105 105) u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,(R u65 Z1682 65),Z2421⟩,⟨⟨(R u76 Z451 76),Z3569,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1223 57),Z4104,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1823 u44 44),Z2607⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,(R Z1371 u123 123),(R u7 Z1971 7),Z2745⟩,⟨⟨Z840,Z3883,Z840,Z840⟩,Z1514,Z2203,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2488⟩,⟨⟨(R u76 Z501 76),Z3615,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1260 121),Z4125,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1849,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 (R u76 Z1415 76) 84),Z2005,(R Z2779 u56 56)⟩,⟨⟨(R u84 Z886 84),Z3912,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u32 Z1540 32),(R u76 Z2269 76),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z3919,Z913,Z913⟩,Z1546,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z510 76),Z3629,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1271,Z4131,Z1271,Z1271⟩,Z1860,Z2647⟩,⟨⟨(R u7 Z694 7),Z3800,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1433,(R Z2034 u56 56),Z2784⟩⟩,⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨(R u84 Z980 84),Z3939,(R u84 Z980 84),(R u84 Z980 84)⟩,(R Z1584 u96 96),Z2363⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3452,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2547⟩,⟨⟨(R u76 Z577 76),Z3665,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1312,Z4159,Z1312,Z1312⟩,(R Z1900 u69 69),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2117,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u120 Z3301 120) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z3961,Z1004,Z1004⟩,(R u1 Z1649 1),(R u48 Z2389 48)⟩,⟨⟨(R u65 Z411 65),Z3524,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2586⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,(R Z1346 u59 59),(R u70 Z1946 70),Z2712⟩,⟨⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R Z2169 u122 122),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3341,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3985,Z1041,Z1041⟩,Z1696,(R Z2429 u112 112)⟩,⟨⟨(R u76 Z460 76),Z3579,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1376 32),(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨Z863,Z3896,Z863,Z863⟩,(R Z1528 u96 96),(R Z2221 u123 123),(R u128 (R u120 Z2900 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3098,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z925 84),Z3925,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1552,Z2304⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,(R u57 Z2506 57)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,(R Z1874 u5 5),Z2661⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),(R u120 Z2049 120),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z987 84),Z3947,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u32 Z1593 32),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3486,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4063,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1771,Z2560⟩,⟨⟨Z583,Z3686,Z583,Z583⟩,⟨(R Z1319 u122 122),Z4166,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1909 6),Z2687⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3837,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1478 u125 125),(R (R Z2141 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3319,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1017,Z3967,Z1017,Z1017⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R (R Z1186 u20 20) u56 56),Z4084,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1798,(R Z2592 u122 122)⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,Z1354,(R u70 Z1951 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1496 32),Z2188,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3355,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,(R Z2433 u112 112)⟩,⟨⟨Z474,Z3591,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4116,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1836,Z2624⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1399 u12 12) u20 20),(R u71 Z1993 71),Z2760⟩,⟨⟨(R u84 Z873 84),Z3901,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1533 u96 96),(R u76 Z2253 76),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z931 84),Z3929,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1573,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,(R u121 Z2523 121)⟩,⟨⟨(R u76 Z560 76),Z3647,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,Z2675⟩,⟨⟨(R u71 Z714 71),Z3813,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R u57 Z2072 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z993 84),Z3951,(R u84 Z993 84),(R u84 Z993 84)⟩,(R (R u32 Z1609 32) u64 64),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3498,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4068,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,(R Z2566 u58 58)⟩,⟨⟨Z599,Z3692,Z599,Z599⟩,Z1325,(R u6 Z1921 6),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1482 32),Z2156,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3323,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z3973,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z446,Z3564,Z446,Z446⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4089,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,Z1811,Z2597⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1362,(R u7 Z1965 7),Z2733⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1506,(R (R Z2195 u44 44) u59 59),Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1715,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R Z495 u12 12),Z3602,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u121 Z1255 121),Z4121,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1846,Z2636⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 (R u76 Z1409 76) 84),(R u71 Z2002 71),Z2771⟩,⟨⟨Z880,Z3909,Z880,Z880⟩,(R u32 Z1537 32),Z2263,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3935,Z939,Z939⟩,Z1579,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨(R u76 Z569 76),Z3656,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1300,Z4153,Z1300,Z1300⟩,Z1889,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R u57 Z2080 57),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),Z3957,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4074,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2574⟩,⟨⟨(R Z606 u5 5),Z3701,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1336,(R u70 Z1938 70),Z2703⟩,⟨⟨(R u1 Z804 1),Z3862,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R Z2165 u105 105),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3977,Z1034,Z1034⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1824 u44 44),Z2610⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1372 u123 123),(R u7 Z1973 7),(R Z2747 u125 125)⟩,⟨⟨Z845,Z3884,Z845,Z845⟩,Z1516,Z2214,(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z503 76),Z3616,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u121 Z1261 121),Z4126,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1850,Z2643⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1416 84),Z2011,(R u120 Z2780 120)⟩,⟨⟨Z889,Z3915,Z889,Z889⟩,(R u32 Z1541 32),(R Z2270 u112 112),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z3920,Z916,Z916⟩,Z1547,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,⟨Z1272,Z4133,Z1272,Z1272⟩,Z1864,Z2649⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,Z2038,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z981 84),Z3940,(R u84 Z981 84),(R u84 Z981 84)⟩,(R Z1585 u96 96),Z2365⟩,⟨⟨Z368,Z3454,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4060,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2548⟩,⟨⟨(R u76 Z578 76),Z3666,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1316,Z4160,Z1316,Z1316⟩,(R Z1901 u69 69),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2126,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z3962,Z1006,Z1006⟩,(R u1 Z1650 1),(R u48 Z2390 48)⟩,⟨⟨(R Z417 u105 105),Z3545,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,(R Z2588 u122 122)⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,(R Z1347 u59 59),(R u70 Z1947 70),Z2713⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,(R u32 Z1492 32),Z2170,Z2843⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3986,Z1043,Z1043⟩,Z1698,(R Z2430 u112 112)⟩,⟨⟨(R u76 Z463 76),Z3582,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1234 57),Z4112,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1830,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,Z1979,Z2753⟩,⟨⟨(R Z866 u20 20),Z3897,(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1529 u96 96),(R (R Z2222 u105 105) u123 123),(R u128 (R u120 Z2902 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z926 84),Z3926,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1553,Z2306⟩,⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R u121 Z2516 121)⟩,⟨⟨Z526,Z3642,Z526,Z526⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R Z1875 u5 5),(R (R Z2672 u20 20) u56 56)⟩,⟨⟨(R u7 Z703 7),Z3809,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),(R Z2059 u112 112),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z988 84),Z3948,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u32 Z1595 32),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3488,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z4065,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R Z2562 u58 58)⟩,⟨⟨Z586,Z3689,Z586,Z586⟩,⟨(R Z1320 u122 122),Z4167,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1912 6),(R u84 Z2688 84)⟩,⟨⟨(R u76 Z766 76),Z3840,(R u76 Z766 76),(R u76 Z766 76)⟩,(R Z1479 u125 125),(R (R Z2142 u46 46) u58 58),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,(R u1 Z1659 1),Z2396⟩,⟨⟨Z440,Z3557,Z440,Z440⟩,⟨(R u84 Z1190 84),Z4085,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,Z1356,Z1952,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1497 32),(R (R Z2191 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,(R u48 Z2444 48)⟩,⟨⟨Z487,Z3593,Z487,Z487⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1838,Z2626⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1403 84),(R u71 Z1997 71),Z2761⟩,⟨⟨(R u84 Z875 84),Z3902,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1534,Z2257,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z933 84),Z3930,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1575,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u76 Z562 76),Z3651,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R Z1294 u58 58),Z4150,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,Z2676⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R u57 Z2074 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z88,(R u128 Z3246 128),Z88,Z88⟩,⟨(R u84 Z997 84),Z3952,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R u32 Z1610 32) u64 64),Z2382⟩,⟨⟨(R u1 Z385 1),Z3500,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4070,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,(R Z2567 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3694,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1328,(R u6 Z1924 6),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1483 32),Z2158,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1028 u5 5),Z3974,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1676 65),Z2419⟩,⟨⟨(R u76 Z448 76),Z3566,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1216,Z4102,Z1216,Z1216⟩,(R Z1820 u44 44),Z2600⟩,⟨⟨(R Z630 u69 69),Z3733,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1365,(R u7 Z1967 7),Z2736⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,(R Z2196 u59 59),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3378,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z496 u12 12),Z3613,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u121 Z1257 121),Z4122,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1847,Z2639⟩,⟨⟨(R u70 Z674 70),Z3782,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1410 84),(R u71 Z2003 71),(R Z2776 u56 56)⟩,⟨⟨(R u84 Z882 84),Z3910,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1538 32),(R u76 Z2264 76),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3936,Z942,Z942⟩,(R Z1581 u96 96),Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨(R u76 Z574 76),Z3658,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1301,Z4155,Z1301,Z1301⟩,Z1890,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z726 71),Z3821,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z3958,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1640,(R u48 Z2386 48)⟩,⟨⟨(R u65 Z402 65),Z3519,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z4075,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2577⟩,⟨⟨Z607,Z3703,Z607,Z607⟩,Z1339,(R u70 Z1940 70),Z2704⟩,⟨⟨(R u1 Z806 1),Z3863,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R (R Z2166 u105 105) u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3978,Z1035,Z1035⟩,(R Z1687 u105 105),Z2424⟩,⟨⟨Z454,Z3574,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1825 u44 44),Z2613⟩,⟨⟨(R u6 Z638 6),Z3741,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u7 Z1974 7),(R Z2748 u125 125)⟩,⟨⟨Z850,Z3885,Z850,Z850⟩,Z1517,(R (R Z2217 u105 105) u123 123),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z504 76),Z3619,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1263,Z4127,Z1263,Z1263⟩,Z1851,(R Z2644 u123 123)⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,(R u76 Z1417 76),(R u48 Z2013 48),(R u120 Z2781 120)⟩,⟨⟨Z896,Z3916,Z896,Z896⟩,(R u32 Z1543 32),Z2276,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
