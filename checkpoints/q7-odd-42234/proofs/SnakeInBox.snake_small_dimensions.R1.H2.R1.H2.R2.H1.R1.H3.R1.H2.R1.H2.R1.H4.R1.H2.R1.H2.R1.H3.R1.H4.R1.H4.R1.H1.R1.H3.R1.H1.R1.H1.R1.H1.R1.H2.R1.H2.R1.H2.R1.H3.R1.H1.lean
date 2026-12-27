import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 16912449632) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 122610245001371)) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 111063963566275) (lf 6778806339)) (node (node (lf 1677910035) (lf 15704342535) (lf 1677910035) (lf 1677910035)) (lf 132503030849705) (lf 8560262142083443769480) (lf 495454789460115498)) (node (node (lf 10537361557) (lf 11275272232) (lf 10537361557) (lf 10537361557)) (lf 12953526441) (lf 1712209) (lf 8892402629997261095088))) (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 16912466044) (lf 125906229436579) (lf 125906229436579)) (lf 11732417495893935505438) (lf 53332555767885)) (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (lf 3020251173) (lf 125907571876035) (lf 486445941139210276)) (node (node (lf 252219172996694024) (lf 12482723857) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834789) (lf 129206509461699) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (lf 279256166205636650) (lf 745555) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3309885) (lf 1237127) (lf 1237127)) (lf 11745435815) (lf 292768064666533920) (lf 995415378645057692)) (node (node (lf 5570256915) (lf 15704563818) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 5302198343) (lf 60480119423014)) (node (node (lf 50031738724379) (lf 1966097) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 14027432139) (lf 139104127590605)) (node (node (lf 1318945) (lf 16107700288) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 119311307415701) (lf 3162371))) (node (node (node (lf 368669) (lf 3293521) (lf 368669) (lf 368669)) (lf 128104984289447) (lf 9445602264933595545760) (lf 69825364451359)) (node (node (lf 83417800140907063963435012) (lf 12080021511) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 468414498119122952) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 6375989323) (lf 131957436268750)) (node (node (lf 864779649745617040) (lf 128657088397396) (lf 864779649745617040) (lf 864779649745617040)) (lf 95509714830349899919622172) (lf 14564360392) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 15301804132) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 120960977551514)) (node (node (lf 1302673) (lf 57349) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 46734412128323) (lf 811043)) (node (node (lf 87421443301523) (lf 983047) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 58829979639883) (lf 130857723322538)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 12396576851988690042896) (lf 811091))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (lf 125906229502117) (lf 106115691405471) (lf 68725987057693)) (node (node (lf 1319057) (lf 12885991488) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 88520954929289) (lf 13422362641) (lf 88520954929289) (lf 88520954929289)) (lf 33538930286613) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 279255615845777434) (lf 6107586579) (lf 1153060608667254972))) (node (node (node (lf 40134926082057) (lf 3309887) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 106115691421857) (lf 53332690034767)) (node (node (lf 10403111059) (lf 1089656) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 5302181955) (lf 7047258185)) (node (node (lf 10404368998033204142098) (lf 16912449553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 120960776315028) (lf 3227907))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (lf 128105521225897) (lf 1597507) (lf 14967062686)) (node (node (lf 117108257235091) (lf 12885426183) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 128106595147973) (lf 128108407095464)) (node (node (lf 2214830107) (lf 138548666662936) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 7449862223) (lf 141303419363561)) (node (node (lf 2885984291) (lf 14228111444) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 52233044189259) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3293473) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15704457322) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 53332555817037)) (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 129204361715875) (lf 55530505183301) (lf 59930162520133)) (node (node (lf 711652314142883974) (lf 1032199) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959857203) (lf 12175328519692063703115) (lf 1941613)) (node (node (lf 14832607389) (lf 12080382004) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 132505178579145) (lf 2072701))) (node (node (node (lf 1351813) (lf 3277107) (lf 1351813) (lf 1351813)) (lf 8412526040113556504708) (lf 12819325087) (lf 105181121517887267174711324)) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 119309428007061) (lf 14630469649) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 6241755211) (lf 130307900350637)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 46734814781461) (lf 8523726942))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (lf 2066251531580122365960) (lf 141300197744817) (lf 8523620447)) (node (node (lf 46730922074131) (lf 1089662) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 109964519030918) (lf 7047028777)) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (lf 1515687) (lf 15906480325) (lf 7449960495)) (node (node (lf 87046200935750735069642768) (lf 128656283091016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977645) (lf 6376022087) (lf 3350935))) (node (node (node (lf 1417349) (lf 3178861) (lf 1417349) (lf 1417349)) (lf 8560118009301034123400) (lf 6644342851) (lf 53332555735073)) (node (node (lf 99516339658901) (lf 14227767303) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 128107132035269) (lf 61030211084331)) (node (node (lf 2214830101) (lf 105564391079976) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 16040730831) (lf 141303419347153)) (node (node (lf 3422871587) (lf 16107913306) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 423388948615282762) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 16913399932) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 68725718605909)) (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 18143619768329) (lf 11274616849) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 2214846487) (lf 12080578612) (lf 2214846487) (lf 2214846487)) (lf 33539064487979) (lf 696403) (lf 8389361724))) (node (node (node (lf 188423) (lf 3277113) (lf 188423) (lf 188423)) (lf 3154436131) (lf 35738356228129) (lf 139103053766861)) (node (node (lf 1812127763) (lf 1089632) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 8412670172896167501956) (lf 7449665575)) (node (node (lf 7969822186296669536392) (lf 15301640209) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 7315529805) (lf 132507057823949)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 46734747664404) (lf 141304224686273))) (node (node (node (lf 237585) (lf 3244363) (lf 237585) (lf 237585)) (lf 3837174995301750308872) (lf 141300197728433) (lf 6376087631)) (node (node (lf 29139004497941) (lf 10200743943) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 109961363914776) (lf 120407194820755) (lf 120407194820755)) (lf 1564823) (lf 5436465227) (lf 8523735087)) (node (node (lf 106113677910169) (lf 13422805064) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 6308904982) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3342701) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831877675) (lf 6644392003) (lf 53332622835744)) (node (node (lf 6641530511650192507012) (lf 786439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215908654132681342992) (lf 8560262142083443769540) (lf 495455339820105802)) (node (node (lf 6241361941) (lf 11275075624) (lf 6241361941) (lf 6241361941)) (lf 11511308769138242289688) (lf 14966972615) (lf 141303419314353)) (node (node (lf 11208532131) (lf 15301640288) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 423388398255423514) (lf 3326229))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 1032288) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 122060556427466)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 10994736881380318609451) (lf 1613893) (lf 6778806307)) (node (node (lf 2080579607) (lf 15704580202) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 8560262142083443753096) (lf 130307900137643)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 12953526425) (lf 53331750412365) (lf 9445818464107209818288))) (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 11732696719070832476190) (lf 68725987057749)) (node (node (lf 401425) (lf 12482723845) (lf 401425) (lf 401425)) (lf 4094009387) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 252219172996677640) (lf 12483436602) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661834773) (lf 129207314800843) (lf 13429788191944845393964)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 279256166205636634) (lf 680003) (lf 140754468831452))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (lf 11745419427) (lf 292768064398032928) (lf 1135028616360984732)) (node (node (lf 3025491222364862709779) (lf 1966085) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218149) (lf 5302198343) (lf 60479716769830)) (node (node (lf 50031738740763) (lf 1966225) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524820) (lf 13758980293) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 12885884992) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026781) (lf 121510330671253) (lf 3187075))) (node (node (node (lf 630813) (lf 3342673) (lf 630813) (lf 630813)) (lf 97318121808009) (lf 9445602264933595480224) (lf 8523604047)) (node (node (lf 83418980732527781374738436) (lf 12080701492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 468418346611163144) (lf 132506789159081)) (node (node (lf 981886983952629915) (lf 128653061865496) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 7449731147) (lf 131957436268718)) (node (node (lf 864779649611399312) (lf 16107864148) (lf 864779649611399312) (lf 864779649611399312)) (lf 95509714816837451367415836) (lf 14564360344) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 122060489179290)) (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 55530505150531) (lf 7181459523)) (node (node (lf 10268893331) (lf 1106040) (lf 10268893331) (lf 10268893331)) (lf 7084346957107568115856) (lf 58829979607107) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 109963242962996) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 12396644407632502292496) (lf 811059))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (lf 6641602578041397330052) (lf 12953575599) (lf 68725718556749)) (node (node (lf 1450129) (lf 13422362629) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 119307817394327) (lf 13422960712) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 1679437) (lf 132507057873069)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 1744981) (lf 139104060407996))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663433) (lf 141300197744829) (lf 69825498701915)) (node (node (lf 84672462880915) (lf 16912449541) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 581699) (lf 7047258153)) (node (node (lf 87421711769747) (lf 16912621692) (lf 87421711769747) (lf 87421711769747)) (lf 12819308711) (lf 14832771277) (lf 1957999)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 118761551593620) (lf 3252619))) (node (node (node (lf 1417361) (lf 3342685) (lf 1417361) (lf 1417361)) (lf 6789194545579406164104) (lf 4765294659) (lf 14966964382)) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 128107668906183) (lf 131957033337000)) (node (node (lf 1946378261) (lf 10201579544) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 14027448523) (lf 132507192074449)) (node (node (lf 3422855203) (lf 14630518874) (lf 3422855203) (lf 3422855203)) (lf 139101174472891) (lf 52233044189211) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 138554169589866) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244527) (lf 68725987057755)) (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 129205167055019) (lf 55531042054213) (lf 59930162520101)) (node (node (lf 1253401) (lf 1106046) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399027) (lf 941365585509941392) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3309875) (lf 1613957) (lf 1613957)) (lf 1368103) (lf 864796144299262110) (lf 121510733455565)) (node (node (lf 1812111379) (lf 14630469637) (lf 1812111379) (lf 1812111379)) (lf 3984766962290204688420) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 14630920282) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 7315497035) (lf 139104127639757)) (node (node (lf 10671579287) (lf 12483280954) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 51132995510293) (lf 8523726910))) (node (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3837174995301750325284) (lf 141300197744801) (lf 6510338079)) (node (node (lf 29139004465171) (lf 1187847) (lf 29139004465171) (lf 29139004465171)) (lf 7449468971) (lf 113263121064070) (lf 66527500738633)) (node (node (lf 120407060603027) (lf 98966247473176) (lf 120407060603027) (lf 120407060603027)) (lf 1515671) (lf 15906611405) (lf 69826438324303)) (node (node (lf 87046201075363972919820304) (lf 16107765832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977629) (lf 6376022039) (lf 3178761))) (node (node (node (lf 1417373) (lf 3195245) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 5033746499) (lf 53332622934096)) (node (node (lf 117108525703317) (lf 14228185172) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 128107668906181) (lf 59930565173323)) (node (node (lf 4093911069) (lf 109962437656616) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 13893198023) (lf 141303419347121)) (node (node (lf 6644097059) (lf 14630715482) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 423388948615282714) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 1966206) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 51133398294557)) (node (node (lf 927837191354318982) (lf 11274616837) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 97926681115943859833552900) (lf 486445941139456068)) (node (node (lf 18143619751945) (lf 11275477032) (lf 18143619751945) (lf 18143619751945)) (lf 11289668610479358230546) (lf 129206375243971) (lf 68726792478765)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 6107603027) (lf 68726725247036))) (node (node (node (lf 319495) (lf 3309881) (lf 319495) (lf 319495)) (lf 10846892702916925472774) (lf 35738356162593) (lf 139103053766813)) (node (node (lf 3422740499) (lf 15301640197) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 1630279) (lf 60480119652422)) (node (node (lf 7969822190145161576584) (lf 15302008932) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 6241755205) (lf 132507057823917)) (node (node (lf 14966579351) (lf 12885688384) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 50583239688212) (lf 17249042672))) (node (node (node (lf 368657) (lf 3342667) (lf 368657) (lf 368657)) (lf 97318121824421) (lf 141300197728417) (lf 8523604059)) (node (node (lf 46731190542357) (lf 10201653272) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 44535120453641) (lf 13282196222757233557544)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (lf 1368215) (lf 5436465223) (lf 13503584176538449985582)) (node (node (lf 106113677893785) (lf 119860995244116) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 5503500310) (lf 3195149))) (node (node (node (lf 647185) (lf 3211631) (lf 647185) (lf 647185)) (lf 58827831894059) (lf 3615931174303144902723) (lf 53332488618016)) (node (node (lf 7822122132367603810436) (lf 1106016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 7969930299079227113608) (lf 495455339820105770)) (node (node (lf 6241624093) (lf 125355600674856) (lf 6241624093) (lf 6241624093)) (lf 12953526453) (lf 16040714439) (lf 141303419117745)) (node (node (lf 11476967587) (lf 15704342624) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 122610379350219) (lf 3162391))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 128658162139236) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 122060556427418)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 46734143692867) (lf 876643)) (node (node (lf 2080563219) (lf 1966087) (lf 2080563219) (lf 2080563219)) (lf 132503030833321) (lf 1663051) (lf 131407411765419)) (node (node (lf 14832345243) (lf 11275321384) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 53331750412361) (lf 9445818464106941382832))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (lf 125905692598437) (lf 12953575611) (lf 53332555767837)) (node (node (lf 663569) (lf 12483338298) (lf 663569) (lf 663569)) (lf 7315234859) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 88520954929301) (lf 12885426193) (lf 88520954929301) (lf 88520954929301)) (lf 29140480991253) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 279256166205571098) (lf 679955) (lf 140754468831420))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (lf 783718705347707014) (lf 292766964886405152) (lf 1826911)) (node (node (lf 10134659219) (lf 1966213) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 598087) (lf 1908841)) (node (node (lf 50031738707987) (lf 983057) (lf 50031738707987) (lf 50031738707987)) (lf 101167217803412) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 53330676293663) (lf 138551351017536) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 120960776315076) (lf 3195139))) (node (node (node (lf 630829) (lf 3178845) (lf 630829) (lf 630829)) (lf 128104984289445) (lf 9445602264933327044768) (lf 8523603999)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 468418346611146760) (lf 131957033566408)) (node (node (lf 981886983818403986) (lf 16107372568) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 6375989319) (lf 131957436039342)) (node (node (lf 1335331) (lf 14228062292) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 14564262040) (lf 3162383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15301853284) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 1810525)) (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 55531042021443) (lf 7181459491)) (node (node (lf 10671562903) (lf 16912449543) (lf 10671562903) (lf 10671562903)) (lf 8855234388183685070992) (lf 12175256455500821782594) (lf 129758144315562)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 114912858317001) (lf 679987))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 8412490009117514285188) (lf 12953575583) (lf 68725718556701)) (node (node (lf 1712273) (lf 13422862408) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 119307817394325) (lf 14227767313) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 5436448843) (lf 139104127639781)) (node (node (lf 10805829783) (lf 16107651130) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 51132995625029) (lf 1153060608667254972))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 106115691389105) (lf 53332690034719)) (node (node (lf 1220629) (lf 16912523388) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 647239) (lf 8121032777)) (node (node (lf 102815008792731) (lf 1032209) (lf 102815008792731) (lf 102815008792731)) (lf 12819308695) (lf 15906513101) (lf 8523735147)) (node (node (lf 53330676293657) (lf 13422559304) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 120960574849172) (lf 3260675))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (lf 8560118009301034123428) (lf 5033730115) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 13422362631) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 119310502125705) (lf 1925227)) (node (node (lf 4093878299) (lf 98967321215016) (lf 4093878299) (lf 4093878299)) (lf 35737953443865) (lf 14027448519) (lf 132507192074417)) (node (node (lf 6644080675) (lf 125358956118106) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 51133398278219) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 15704506474) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 53332555816989)) (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 10200743953) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 1080978823360118928) (lf 8389492828))) (node (node (node (lf 1105927) (lf 3178809) (lf 1105927) (lf 1105927)) (lf 2751782947) (lf 1581121) (lf 139103053766869)) (node (node (lf 3422724115) (lf 14630821978) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 8412670170696942895236) (lf 7449944135)) (node (node (lf 7969714099905612644488) (lf 786449) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 5436448837) (lf 139104127639725)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 50583239802948) (lf 8523595838))) (node (node (node (lf 7379382255801213173892) (lf 3162443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3837174991453258285064) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 1105937) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 113263053914246) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 12819161239) (lf 8707854109071898132676) (lf 69826438324271)) (node (node (lf 88521357631641) (lf 13422755912) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 6375923735) (lf 3211529))) (node (node (node (lf 1679517) (lf 3244397) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 5570617411) (lf 53332622934048)) (node (node (lf 117110136316053) (lf 14630469639) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 128106595131529) (lf 59930565173291)) (node (node (lf 6241394717) (lf 116559507521576) (lf 6241394717) (lf 6241394717)) (lf 11511056563710483300376) (lf 14966972619) (lf 132507057660081)) (node (node (lf 6644129827) (lf 138553095848026) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 423388948615217178) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 16912449656) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 68725718605901)) (node (node (lf 1187857) (lf 11275378728) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 112713432342723) (lf 486445941139456036)) (node (node (lf 252219172996694036) (lf 12080021521) (lf 252219172996694036) (lf 252219172996694036)) (lf 1482805) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 6375612447) (lf 12080627764) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 5704933443) (lf 141304224653533))) (node (node (node (lf 581639) (lf 3178813) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 35738221944865) (lf 139103053717709)) (node (node (lf 5570224147) (lf 15301910628) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 4899528771) (lf 60480119652390)) (node (node (lf 7969822190145161560200) (lf 15704342545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 7315497029) (lf 139104396091597)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 121510599237829) (lf 17249042624))) (node (node (node (lf 630801) (lf 3178833) (lf 630801) (lf 630801)) (lf 92919941079177) (lf 7121298999747529801888) (lf 6376087583)) (node (node (lf 46732801155093) (lf 11274616839) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 104465954029718) (lf 6376005711) (lf 132507192090831)) (node (node (lf 725166411895472272) (lf 14227865684) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810909) (lf 6308806678) (lf 3244301))) (node (node (node (lf 253959) (lf 3285391) (lf 253959) (lf 253959)) (lf 58827831861283) (lf 13356277955) (lf 827491)) (node (node (lf 7822230220957683957892) (lf 15301640199) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 8560226109437932765320) (lf 495455339819909162)) (node (node (lf 3394471143134332141588) (lf 128654135607336) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12416622761) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 11476983971) (lf 1966176) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 122610379350171) (lf 3211543))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 16107995236) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401697964) (lf 999920078253801626)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361732267) (lf 55530236715075) (lf 811075)) (node (node (lf 10256524826167014998022) (lf 1966215) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607917) (lf 58829979623499) (lf 130857723322570)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 53331750395977) (lf 9445818463007429755056))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (lf 125906229469349) (lf 106115691405487) (lf 68725987057741)) (node (node (lf 1187977) (lf 12885426181) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 119307280507029) (lf 12886089792) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 6375596055) (lf 12483035194) (lf 6375596055) (lf 6375596055)) (lf 270248416591036442) (lf 6107586627) (lf 140754468700348))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 106115691421873) (lf 6510338139)) (node (node (lf 10403094675) (lf 983045) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 5302181955) (lf 8121032805)) (node (node (lf 10404224882845128286226) (lf 1187960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366241058964) (lf 15906480331) (lf 9298240007368015970476)) (node (node (lf 35736342732825) (lf 12885934144) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 990910679573102740) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3195229) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521160357) (lf 9445602263833815416992) (lf 14967062734)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 119310502125765) (lf 131957033566376)) (node (node (lf 1286173) (lf 10201530392) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 7449731143) (lf 131407344681134)) (node (node (lf 2617548835) (lf 138552693194836) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 1794139) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 16108044394) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 53332555817045)) (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 46734412161093) (lf 1876069)) (node (node (lf 10671546515) (lf 16912539772) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497320592) (lf 12175328513094859710530) (lf 130857655943338)) (node (node (lf 14832345237) (lf 119858847760436) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 132505178595529) (lf 6577340466))) (node (node (node (lf 1220741) (lf 3195187) (lf 1220741) (lf 1220741)) (lf 8412526037914533249156) (lf 12819325103) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 14227767301) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 119307280490633) (lf 14228267092) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986900) (lf 5167996997) (lf 130307900350669)) (node (node (lf 12819112095) (lf 12483231802) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 51132995624981) (lf 69826438225983))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128485) (lf 141300197744825) (lf 6510338127)) (node (node (lf 29138736029715) (lf 1032197) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 113812943986883) (lf 8121032745)) (node (node (lf 120407194837147) (lf 1187966) (lf 120407194837147) (lf 120407194837147)) (lf 1564857) (lf 14832738501) (lf 7449960527)) (node (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860061) (lf 990910679573102740) (lf 3293443))) (node (node (node (lf 1286277) (lf 3260777) (lf 1286277) (lf 1286277)) (lf 8560118005452542083208) (lf 5570601027) (lf 53332690051105)) (node (node (lf 117110136283283) (lf 13422878792) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 119311039013061) (lf 61030211084363)) (node (node (lf 6241361947) (lf 102265856147496) (lf 6241361947) (lf 6241361947)) (lf 66524816023593) (lf 14966989007) (lf 141303419347177)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 51133398278171) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1966200) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 51133398294605)) (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 97926090784102505085681668) (lf 59930430971973)) (node (node (lf 31337759301653) (lf 10201735192) (lf 31337759301653) (lf 31337759301653)) (lf 3959840803) (lf 129206509478091) (lf 59930565189677)) (node (node (lf 2214846491) (lf 16107601972) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 1080978823225868432) (lf 8389492796))) (node (node (node (lf 73735) (lf 3211577) (lf 73735) (lf 73735)) (lf 3154452519) (lf 35738356260897) (lf 121510733455517)) (node (node (lf 5570207763) (lf 786437) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 8412670172895966150788) (lf 7449894983)) (node (node (lf 7969822190145161576596) (lf 1187936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 6241787981) (lf 139104396091621)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 50583239802900) (lf 69826371108926))) (node (node (node (lf 7379454313395251101828) (lf 3195211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3837174995301750325256) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 1187975) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 1646665) (lf 57731139051561)) (node (node (lf 102815008776339) (lf 105563317338136) (lf 102815008776339) (lf 102815008776339)) (lf 1564839) (lf 1695823) (lf 8523735119)) (node (node (lf 106113677910173) (lf 138551887888456) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 6308905030) (lf 3227913))) (node (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (lf 25841543503907) (lf 6644359235) (lf 436900847076114464)) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (lf 11215841098488869093392) (lf 128107668906121) (lf 61030076801099)) (node (node (lf 4093878293) (lf 119858042454056) (lf 4093878293) (lf 4093878293)) (lf 11511308765289616048152) (lf 16040714443) (lf 141303419314385)) (node (node (lf 3615787041520735256611) (lf 14630764634) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557138605) (lf 414381199000682522) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1032312) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 68725718605853)) (node (node (lf 139273) (lf 12080021509) (lf 139273) (lf 139273)) (lf 1417261) (lf 117111478853827) (lf 468429893160960036)) (node (node (lf 252215324504653832) (lf 12080783412) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638579221) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 5704933395) (lf 141304224653501))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (lf 11342766243) (lf 292768064666533936) (lf 139103053717661)) (node (node (lf 3422773267) (lf 15704342533) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 4899528771) (lf 57181181886502)) (node (node (lf 1269787) (lf 15704662122) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 7315628109) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 128655746220096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 121510599237781) (lf 17248944320))) (node (node (node (lf 237573) (lf 3211601) (lf 237573) (lf 237573)) (lf 128104447402149) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 11275395112) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 468418346611163204) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 10201333784) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 7449747535) (lf 132507192090799)) (node (node (lf 864779649745649808) (lf 125358553464916) (lf 864779649745649808) (lf 864779649745649808)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 3260685))) (node (node (node (lf 385031) (lf 3309935) (lf 385031) (lf 385031)) (lf 10994520702001000833058) (lf 13624713411) (lf 7181475939)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 8560262138234951729288) (lf 486447590205374506)) (node (node (lf 10805813403) (lf 16107503656) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (node (lf 93469629776035) (lf 983136) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 121510733373595) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252c306894f0f2a1e6438883bd17012ede02484e095032a045dac6dd12852e162d08b169703196c2d08b850be61ed409f8411073e2e02540c0ad014e2a025d9c6dd15c12ec632587b0975f105c3d94bad86220cba5d5c67f0d391fa63f48086975313142ed4ba781fe04ca5d2c0870fd621f4400810697471b7c48d4ba18b4217625afc01d02ba2d7a5cfc4fb12552e7607f85dc97370ef43cc4b9987961e625cbc3bd08b92e5620887b497271c443ca4b918d0a1aea5b5c4bb16d52e3e21b8674971b083c5374b8b841e1a7a5c4c7110d352e1e06e8330970b17c43c787b10a0a1bdc3a58707127d2e0e04680890cd52e061da892296ff0e0c0994b7d8b322c5a5bdc0cd16c52de60e6867496ef083c19a4b758b3217625b9c73712850d3609a834d02792dc63a5878096df0ef41964b6d8b3216d25b5c74b0d752da63a587b096cf1b4c5384b65877a1eaa5b1c5990b6d2d860e1867896bf14a43054b5d8e9a1aea5adc6510f612d6626286be96af0fac4914b558e9a1af25a9c37b08cd2d4630685cc969f124434d4b4d897a13825a5c5a30f852d263228602968f03345a2c37f06892d0e18c878e968318343d54b3f92861c443dc87ac967b1c4c3cb4b3b8c4a2ce62ce859f14812cde33f8715092a1a6a59ac0cd06892cce0e380d90239206e006881b0f8b221c3e24b318396292e5258086903b0ab415384448f97021c3f487cb103a08ea597c7010df614cc2864b2d81b20cba595c6c7128d2ca61b28311077e0cb2593c92b164b1b8c4a147d98fb2019a591c7b912852c8605580a906be2c7e212845c963b166458dc0dd0b6d2c663698b10948f0c543e1c7c3148d2c5e26285d6962b0f543cc4b1381ba0cba588c4930d3521564428854881311fc2a184b6880f1024039840695431ee45878a950e7a2a82587c7a70f4a18fc56d4a9587fe2a52586ca5d0a4d2c2e2a784b0960f153c25b4ad395a61d043a18b0696132b4c39f873d160f294403c8ae387fe1e9a569c7a30f4a0ff45284acb8092048a528c63b14a12a6e1fd83429533062c2a98aca951b0c2422f4a298e221aaa447c6470ce9222645f871311751b0e160807880bf231c02f837306d60dc444d889f114e0d7c51483bd15a62a6a0e9ca911175017e546889f02062c1c467805f111e00a4013802506622a14091878b1112074c40587c30fca210c54c842105aa0b6436185d50f61222644788890ca22afc3d88af30eb22b660438421108f1fac43e8846951b040c58388a7119e231c07f8027004a2acc09188af15b22a4445d88c3151a1ee45844a8d8382229c1bd805f111e2a340e9880b0f861f9454c841115c61194184889a951b0dec55f841106ba08cc5464b09919e231c45b87bb0ca22afc3d884110e9a2b8c45f8aff11352c1e01380250246073445b4b05844e1b7c3564b038e7e10043d24b01898a1aea57fc2270dbe1c943564a9b95222a6a566c55d15992a8e015802715452bf61f283408fdf0e1c184845c8fa3021c3e887ee95f70f2c1d14af98b42191c2f94af782ba182a57ac78d0b712bce3ab87b095e319143da4aef87e21eaa576c15d07752bae39c807895cf0fec3d34a2986be28a45734ae987f60d02573c89100462acc4578a911176089c1a083f707f201e41fd84af11962b9635887110f2d28a63668ab3115628a44574ae3805200941bd835d04661b3c12a4ae1895a1aaa56fc73d0f0d2b7621283b495b71cf45654ad98d9a28a44554ad78cfa1aea56ac67d0d7d2b4e3638a9a95a30ba404d4acf8caa19e4566c55f0f612b2e39f807894531b1436386cf117628a444d4ac98e9a1b0a563c4a90b89200e4428802958b1ed42b487b295870ef43d34ac1810e05243f38805910e201255fc6510f692af62538a9d8a261202546c37b08ca2a74546889a9577175c2b387b095730fc41da4ab7867a1ac255ac3d506692ace015802715592ac634286bc955f12bc03c4aad8b3216e2555c3c50f312aa61f583b4954f128c2e24aa58e8601e2551c6230b752a8631e87a294f300ac0138a78953f192c3da4a9d8d9e00a401282549533223c44487b50f6615a454c4a9b952622ea54cc759010d2a5e1fa87aa952b0ff403c4a918cfa2a42549c22706812a4601580290d3d2a3e3098798951b0c244614a8b89861aea544c67d0d3d2a1e441881c950b0c44541c029004e0cc2540c4ad0a0529fe39687a494fb13342eb85690d7529ee342878e8cb3168432c84cd0bad29e62cd85b894ef1334342874f0d7529d618883cb065929ce2a7807894e3124c34f4a6f8cfa1a72536c3f700f129ae2cd878e94bb151452e4a698d5e1ab42a8873b00f129862bd8a6094cf0a543874a6584020d1a531c67f0e261be2530c2ed0135297e33f870094bb151c3d14a339466003252dc0cd0b6d296610086b094af0ed40de860494ab05743024a53892616d251fc00d042228fa528c63900f1293e1fa8a3a949b1c2438782c50a8e01e2525c7e70f8f019c3e387da94931f0c06b8a478f820032522c5250e19290e06f8a41801a28fe03387c1110a1f6251ec7e5110a217251dc7350e6601e251cc3e5076928de1ea8796946b133c28f84809467021c3e288870fcd28c63f38086945f11fc3834a2d870a04ea515c0f50b9528a62568a27844e1aba512ca170d8e281a511c02f018e06040af808900f1) (q (ReplayFast.packedGroup 6 0x21e4368086801b21b4006485790da2182408c86d10211f7e43e87de8f9f21f43e747cd90fa1f32421c87d10dd1f2644187c8902b220c40a47ff91061ffa3fac8830fe91f5e44187d68fd7221c3f54833910e21ca418c88710cd20be44388569047221c41147f3910e1fca410c8851085206644288208ff7221440c47ed910a1fea18dc83106351fae417831a8fc720cc18d40878fda021a3efc7eb010d019e3f180668fbb1f7403347cf8fbe019a006c7cf00191f363e6800c8f931f240064b118d922c4254cc0a915312c263dc8b0897a719f45e94b3386c62cca564c685159129860228a60971b1b2c5c642f981460be217bc0a305ed073e05081ce83a302840e840e3804e038a109c029042508560148214820f00e4083423b807608ea24cc02b0931125e0158496893700ac24d404d804a0132025c0250095162e052858a8b1302942c4404f804a013a070c02701c12c2e0198b0a960f00cc58344d5808a1352268c04509a1134e02284d2896b00cc25a4057807e015a2cbc0ad0b2d164e05685928b2b02b42ca40f9805e03e207dc02f01f503f601780fc861b02ac186430b81560c2a0f0c0a903c1014e01f805283c702a40f14055807e01520eec0a903b904460208110896300cc258430f81560c3a0efc0a903bd09160218244896f00cc25b44b3806612ca25cc033097108c60188230845b00c4116422f806208ba115c03104552fce0548bf2981b00bc6064b818a862e02204c0330811311e0e68363088104a62128128988b014409d4c438a46180a620c5230e1930fe39387a48ae31dfc2b88786987b148c2bf4c3b80a204f2613c7030c111f9e0bf84608fb730a43a980870fce221c3ed8c270e361c640334c398942120261bc4ab0d6530d639787070a861aaa619c1b707692a663d28a990f4d30c6394872b00f130be14683b2985b05e43cc47e58fca021a5fec4c517f92e462628b9098570abc1964c298c520f743cc4c278f2e1e541ee83db0c4e019a612c6570f69308e06c83dd065d30860bc832e8fc3019c43687e0983f196c2d085d6983b1e2434d4c1b8c26276a60cc77f0a9a1e1260bc48309bd305633e89de908f211c04347c58f8a0032609c067092e1f74428c88310a130461de83b2909f221c4274c0f87d61e92606c0c7030203f2605c051026530260fe83b2980f184c3ca4c05856e0eca5fdc74d0f6128f62c48a3d010d2fe614a83b297eb12843554bed89763012094c92f11620e044f289e902521b144f186c70d9a2fd418489df13922fdc5f681c1125e22c44ee86790b022fcc1da83e908b62fe25f9c1ab02fe07725f6c30900a2076c1398aeb044a2fca094c38102520d7411989e917da272426286bf0f122fdc2eb4bed97f6277c1c089e9125e22c43708c070e961d344f189e106122fdc3928beb13ba1e04146858117da070433c4c0797ee1ec25fdc38102520d74119867d17f62d644e44bfb8cfa0e04094835d046627a449788b10d7a278c3a5874d06121b8c4f089dd17d619441468bed038219e42c087850f02116c39483b502fe01e2094c35b070224bc5fd8c0713c60c2436f846508be09c40d6818902520772603cbfb06b603fc1c089e911e622c44f1830908ca117c0d683e507ce301c4e48bf717c5301e371827104da0144118801b02212fee1ad80ff070227a449789e30612277432887b117c61d2c4e486e304e22fec02881ad08b607740bf83b497fb2ff435d4c058b0213ea601c3bd0f2d3006290848097ff16844ed4bfd8f12176a5fdc92f1162119422e87b9077a0fa41f389e70f2e01e438885910f012fe6575878695270e041f28a9297ef19444ee4bf5925e22c436289e30d8e1b3c36689df12ea2724184845d07d20f9c5758bf380f22fc625586aa97df08cc07f835c97db24bc458846508ba1ee41de83e913ce01e439487990e0e184c28e89da97d70eec1d9818314992fa61f2845c95d71cec575474580ea01cc3a24be78c6a1e9c5f2c6050c060b140c18a5d00f12f8e26285dc978318a45e0879897c319943da4a61886229825efc2e705312f7631f863d00f12f6e3258b7897b3193c33c855b0bad2f5e03a807708092f560de843297a71b1c35f4bd1868a0d040c680fa979f26ac1e289be962319f45884bcd84361ab2568c04315a12f2e01780330b952f1e15f84048fcb22143f24b8188fe14a25bfc02f031a2b6a3e0c02f0066173213bcb810c6a24bc2cc8937128e24ec469809d0c1a1b1c33e8bc70bc6044c13b85b70d7629f435f85db0bae0b5c0588653174909de25d8b810c6a183449b8bc70bc2178c49d892f0b3202b40538b7f124e16d4241849509fa16dc4a7893b0996133408986510bb219cc33a80b1038a072c4a184d70cfa234c04e88910dc6162448d885d10be221444387c10fca1f6c3f9800d010e019c070823504120c4c13b81f696ff2e0431a860d126e2f1c2f1892f0b3202a4053894f0ca2176407f85b7019a2dfa5e4c31106592f1e497894f0b3219442da8483173e175a5e2c7130f292f0e11986be973f02b405384bb098a2e7a5e0c1730ce92efe3a58708977b0e3422e4bbb839a19ea5c0cb8112852ee605680a711ae02342808503093e13525c0cbb9126e24cc5c0894f0c8e2eea5c0cbb9126618343d0879d1702253a5ddc7b1015a02ac3a5874d0f061c9c49f4bb99266) (ReplayFast.packedGroup 6 0x261447f8caa96df19fc5b7891b113a25f464d8caf12e12dbe3c485ab041e23fc5b788a71977175c2ec8ca90f692dbe3da841111fe083c33f8789062216ac65e8cbb193602a4055894708c60da45b74cbb8f6a008c65d4cbd8f6a22fc65dc5d71952176265cc311117224dc4bc89eb11fe16844dd8c9b13f632de33f878e996b038c3e687f6856708341e082f504f20aca659c91f114219fc4ca8c9b19632624657c417157d05160a28a40995b1fd43ee4ca9834a327401e841d0f62159c3ef87e50fee203c65685f30cea05046544cad8622185430887d9078e0ccc5e480b106ce038a655c8d1129e285464d89c699530e5c0e783671791329e39389c0994b02e42fc4c9d814a028433c4c9b993a18fc31e8a3b152a1e9223cc4790822326a64bc9330032005400b886c89b30c442cc860f0f1e175c33984770b6e16d406b84d90a6a325a64dcc850f6a326a651c3110f1d323e64781469943066405c8169028d0ace38b82b2993b1e8c3d383ff1475325e24c884d0d121f0a64ac41d082e325a649c7ff0fd132460e787cf101d3236188878f06622f24340868301be035c1e387c30fb2321e3108b87892a16d2296c67d0f1d11e66428c9b08f227944ff8981141227cc4cc89af11fe270c188820f128a242464a835f07062e1c4b344799936321423c89a7134623944908987134a183c2cd8bb116c617cc2f885d90f6a19cc06f80d7192511e664d8c85190e10d423c835f07061ed43d8841f083a14b41888a85191a25e44bd8975123223744bb85a1192132363d88c9d13be24b447889db12b6083c2d085d706621e3c2b380cf0d02323264ecc9d01ba0cc410789f913da327e3078b62993b236448a895f192e257264dcc85143e283450188cf122225344c289b313d227dc4ce820f0b42183c1b483110b6a1e3c24a848d0b6e0cb42f98683016605ac1e38a4088f311e44f289ff130224244a28a0913e626bc4cc88ff192a270a64cc80b039d325647f860f041e1ed420f841d192a0d9c64bc59b0c1e19cc33a8acd0fbe203c0e781690be5325633a81c108c20ef45e4447988f2269c4d188e512422694307859b176216dc2f985f10bb21ed4339867502e202cc649c19f028e156416c8c8f900a28c223cc479191e25e44bd897512da25dc18885a111ba226c48c87b5083e1074648c60f0f1e16dc2f985f10d021a0c33980b30ab228ca647c369131a26444c7860f0b362ec42f987b5028610742964479990e1ed43d8841f083a14b41888a8508f225e44bd8975123223744bb85a10bae183c2f885d90f1e159c2da85b708da02c4646c683146514b64c6899111c224744c7860f0b36175c2db86750be617642b381710166045451887f301c111e63da841d083e1ec41888c8d13be23f449c89f913da16842eb860f0f1e17c42b3867308f21bdc2968a31105e143a646ca8506221ed420e841f0daa083c19683bd07920f1c230845f03820bc41298259046600ec04f835d01fe32345d089da991b322c4f5859b0bb1322e33a8acf0c42292a643cc87191332241b7836512d932264b883691311321e3da8417136e25c44c489bb137a26e42cc8311041e0cb430783970be523fe1df88fe990b3214328865b13d53216501864713ed320e4ff861313e532062b785790a0131fe14a8bea89df13bc279878098fb03dc1fc834298f70dcc024825898f3280c30989f698ef283436a898498eb2bac03c8c73895e1ac2638c2e705d607fa637c29518621c22636cc310e0d31ae04c85750e1e23ec14b4c698af215d42404b558d0a2d52631cc6318cf28543898a0c98cb06dc0af4c63942a317c5064c618cfa1c4c34d4c5f8cfe1a6a62eca0f0e26281a62dc57d0eca316604a866a8cd300c401783448ccf19a404b866698af024c047866a98ab1da43b7870698a706ec0884057814e015a628c4a70a4a173438388fb0c121cbc51148ef91de31443ca4b838b96063c2e2490f970618cc4874c518f2e0f2c4c88613131d313e15a8708989b21b430988d68e9311fc25187489217006c4854c4b8082010c1ae4c4980ea057a3a4c70711f61d22554c6b111e707ec4794913841e29d2487c5fb0c6e23ec03c490b81de241e1a28343058208b2481c1990fc923be477879491ff0c441b0820f065923ee38382bb0e1d23de0e6836d088923ce15b822a91df269c30989a491d7083453748e78d8e2a42010c8c50041238e45888e691bf22a447148db919a237a46bc8b911b5235646488d6912b234446a488b9182222a443c8ad110d2216450888491072264441487d917a21f2439c89d10e521be452886e90db22d44364867884a2aa2430c89510cd212e4498860807f00b401f4035911a00d204dc0231095015e016805680a700b40294055805a0152026c09f0099012e04f804a809f027c027404d806e0132025c0370095013e01b804e8033006404d4017802e026a00ac01501350086483802091cf23cc01048e391d6008246fc90f0041236e47d802091af242c01048d592260082445c9030041221e4778020910b238c010488391b6008243ec8ff004121ce46f802090df239c010486d91ee0082433c8d70041218646a802081230244010408f811e0082022c0450041010e0218020807f00fc0104035806a0082425c88b0041024e04980208083010401040679096019a3fcc84b0ff1))) (q (ReplayFast.packedGroup 6 0xbe412842d3859a0b4c16b82510752094c0a486d9100e1f5c0264d4d86222a0c36a8d4b191a00dc01d82549a97027c05182589a2b251c4648d148daf124c36b85b50f1229c26a4c2cd05ae094a6a3c2d3149535162f38029041e080c1058d211a7e35046a1cd371a7a1ebc20f841d15e634ba6a0c88d11a62b4c47e4d3d8f6a195432b87b31a42080c01483111a7a082c0148cf50eb228c269fc893013a2b4c49c4d358bce34d269ecd2d1a7a16742da847188e21e3a69ec7cd0f9220243f481491a770b4c1d447a98f5218141de813f074534e63f28a310fb233d424a85ba9a6f34843d887b30cae195420e8d2f8fca1fa451887d919ea122469687c8958734bc3288ac2991b0c4410786d519e2323269acd2106221e943d183bd0c1a0e8c1d08ac11a5b167c06b85b68913167424485b49a5316d424186b095870c443da841f083a105c493892511d2229c6908c95191634cc0e780dd1a5a0cbc6948ac29a67202c40687e519ea34c656686729a5f0c442f3891911ba25c420b83bf0f661ed432b86551a420cbc1d183a101ae2b02696c7a5077a2c4a695c4930b7534a631d88a915b62702693c28b0e1134961df8d23838a1102690c3110792347e06f832e997f227448d8d0e97cf11e45f38cbf1441346e00c8015008532fe3288cbe9a331bec2998700997f260c50e8cbf14161b3c4f3898306d21ed420e841f0f6233cc2f38caf1292243418888cd1a320cb419782031a361d3468e8af314613476402882305020e9c05981489a371ed420e841f0f622524486817902d605c43a683a70cee0a045668823146134663da841d083e0f2468c48cd8e96252c4668201066203343a68a1311e61c3c384851d0e621aa403c86370b9934663d88af31196252448685e714621f943e3880b0e9a284c68186b11a231c9450c4d039a06279a683c7310d61340e24184ad1a1a275c0e7858719b701242724cbf943a0da467988cb1292243436a8d17197e0f2466d4be787222f9c468894f130a27a450f863506d21e9c3d18be5077a0b1468b8a0d15a61cb4681840497cf2f9c6834d098cfe1c5437d4cdd841e19f45c6875919b932ce33f87551965341e4ba86511a0d329e1888417077e34225f3c6350f8234445f3836906c2251c68a89c297cf344431a87a70f460b141de87c107222dcc3228be70c0a180c036808d1446345c2e6893b0e5a2e025b9cd110c6a1e9c1de87a30f820e443da8417194e345c68c8b7315a5346631a87c112762c245034d17841e2f2268acb09142d329e31a87a70f460b143e08927080a2f940c1818d0c1217342ba8ca71701344e10786a09a2318d43e0891b17ca19143da841712e2343e584897e9a1b232c4a486750cf214dc685c06710d618c2560c2d31581342619783a3087e311c22080b302d20bcc07187f50fd12f963d38be50f45341e458892f1a0e277c5698ce1136d341e458892f11fe26dc58489e29a0b28ec3d24d038306063430485cd1a0315d45c04cff90ba162267ec6610cbe335434687c51462107467dc7550f6533e61b4859b126a22dc47c8311041e1e3c67983310d021a0c06f80d70f861f6430b8b8699ef1cdc4fe4cf58c4a18843e34cf386d232561888c9499e30cc42d8c7890b621a7a677c20304162ce2676c60f0b362c6a675c59d0b3e1f0a674c6211991339e2cd860f14a5339666a878f19c716a43e44ce1882e1ed266fc20f0cfa2e345798cdd8d3e28c429e87c699b7083c33e8b8d0d3e14f464e8cd98e46019c43c4cbf841e19fc1b4869d197e2f2266bc6d9139d33563458cd38b4e1e3a668c1cf0cf5333e11b8235146533363f2884c99971844664c5870ce5330624186af0d560b0c1154c95878e2c36105832c8def27c432589fc89b31cb426c8bdd0f4513663a187a505820ae435887090e1a129c2bb8b0c88f3321423c86f709b2279c4fa8a01133624344a48a210b32325226cc68f190a330450188cf122227a44fb84d91339325630785b70be61ed406e8143192933066428cc91322263c4998bb1132a1d2c6604cc98622332445ac5a1116933264ed8cc78b3222d2662c6b70f61330639687070f461e9452e8cc09987168453d4cc18322190265dc7cd100132e626289d28def11e464286f713ea266c5108ca98b420c4445ac8b50f1d1bde37b899d132232c44cb88a1123e2a82499c74d17611bde64283110dee287c4fb85a10f1e175c4998b2904021a1450a872d098a1ac4652c4ad13b12dbe3568737143524ce4a788d1138e2a8450d46f7990a1bdc45ac7b10f121adc2eb46f786221e3c2d088b512661ed43d884171372326c3a689ee88f332141c8847916de282c4c98a0d13da168418889f9127223f445e897b117624ec2d5878f0bae17643da87b10ace11dc0d2841d082e1fa44de8ca91936080c50287c90dee32925b7c39108f216ac6428b6f13ea28044cd88cb130628842d0820f11fe32ea659c69d14621c543e34b6f990a2dbc4ce8991113e238448e898f0b4232cc5d8878f062e0c642eb85d90f6a159c0d2841d073e1fa42fc84730f912dbe642831116de32e44fb88b311ea24c445a8977126627cc10788ff06d21b544dc8c9b13de1a741968cbf8f6a1ec43a987150e2e0f2465ec41f083a292a65cc311195716843c74b6f9972321433f8cab16de22d44bb893313de326c47f89b89957) (q (ReplayFast.packedGroup 6 0x32566a081f3192a362e4bc8cd59aa225da64acd4103e63654477c8ef13d60f2c1888b99074617ac3da48ef87962f241018311065e325468b89eb126a22dc47c839111de2e6429f861f0fc2209443b8d8b1ac233543904d959a8207cc6c98d511aff22cc4988d7e9933327423c86750fca05c464c4d939aa235a26b8c18b027935a649888f5116635a26abccf713b635463098b989a8335c44c28d511a8235c44c28a030bce07cc6c981968173067c05c8148832f2e641e58311065e033464a89e91a2e2834614894d119e183431385cd0fba12b43fa83a313b2355c059819f032e038c02481209b2735046b88985140607cc23a8a1e9b2306940cd81209b1f06a43278a309b1b19f4365869e88eb0f2c5cc8c290f2e183431383cb13d2345c5068311129a24444678bc9192a0cbc10187dd0fc203343fa88250b9a120c25689d90db2362c0718d610092138423b84750f1d362e05980b7074e1e3c1688d6e9ae335042f381f31ae225e46c3836913fd362631787cf10d1361e1e58935116e0c445cc8797184214fc317886b192a019a6b8cd71157d361600b88729a8f0c445e483a10f660abc6a34d83802e2352656ccad01c5360649688af0bce27941b48d7f86220f2c5cc8c2907461ed431386571aad35c66a081f31ae235fc4c04cc98c4e33226bfc5e71aee0d7c1b58417083a107c4ba8d7d8ca20f2c5cc87970c4e1ec43888c2912a219444b888dd113a226c48d89190e961f6c4be880d0f8e0a7c38f897f12f61c1c384851d11e601e435681db01e61b7402b8973174f2e9c5f14d7b8ace35e62ee85d7017a041a6bbc8dd1136246420b841d083e0c441e58d77173230a43cb8bc9065e189c15780cf0ca21f3c3ec87e10f62202440c88770fb6052439083a704120a026bbc8dd113624641e58b9918521e5c5e48627055e32426bac0b10b4a1762648c7c7192228c26b9c00701c535c60f98d411aca0da44f2836706be31426aac5850cf131464b38651128a24244a388c7082e107420f84110bce0c441e58391178220345cc87970f62355430686270e221d2c3ed87c714220a9438f83a7141204fc0a48c510c0a182405787090aea23540fe829106ba043400b4c918caa11e45668627192219e26b7c6f505010096013802500be047a6b5c4ad0d6535965cc860d1ad635926b6c5c913c935ae18883cb128a24b468b8939013e029419780cd0b9a120c25689290db213926b2c311150635945cc862707961e5c614841d083e179c1888d6b0072001401b8c951aae04843f083a70cde20943d886f1050135ae2f38d699732189c614841d083e0c441e58bc9192a355c10187c70fc20e9c51888250caa0a043ed87b09acb0c443288d67150635926b3c03d007217726b2cb990c4e30a46ae4d63895a17126b0cbc9192a357e1018a409abb194420b841d083e20346adcc950f8d35662d280b90bb1355e1888c95065e1f3c0598d5390120522406c80d1aa628c26aac80910061f7c40586551aa72b340e786789a8307cc6a08cf7140535461b48a1e9a9f066c33a4d4183e6350467b8d4d86220f2c3cb83a10f661c4437882750e961c244fd4d458622348419780d7029135066a081f29577198c55d4d438cc62bca6a0cd4119ee25e26a0c41d083e179c67b88f9116e24d44ff8d3186d20c441e58b990f2e33cc5e48d21065e14fc10180d70b5e1f643ee87c90f1e200c40c868b02920a041d34cf78c462e6223cc6551a6107ce23c81f319ee267269ac7a70f4a1d0c5284cf7932233dc55f40d58fca28c467a8d3f0b6e16d424a848d0fb203543e24cf79336105c67b89889a671f945188cf51a6634fc2db4d3381b603443ec84890f8933de48f88a11612265a5b9c6830d021f12263c65116e907ce23c81f31406280445c893712f2131c4ee863517ca27fc322836916e52f9e3a689fa898f25e450184c71376105c1b083bf1a2e27e449a88f90f661ed467b8569077e34d40ce8440898f24dc45c8b0913f907ce23c8be7098e260c51081f31a6625a269fc59d0b3e1f1269bc7e514621fa43e487d919ea1222699c0dd06ce232c4a4890d0622179c6908c950662080c6a14d1583fa0a5a0f9c98303e60da450e41f39306179c50e8949121a07cc4e2841704a334f459441f38226232c4a4890d086a343c5e488cb1292325421a890d0226343c169841d083e34846458655146233d43f287d90fa634bc1c1841106220ef42cc878f08be07cc17882510b6a123c0264d0f992a34841018d3d1a6e107c20e87af1915131e5f384c708f12b0e06f80d70fb21f743e187d7046a013412a44c7958626142638a1e99770efc6234c8d929e23445848a1a898f253c4a68911119e234418885e706d232346908c95141a2b4c4e383bf16520cbc10180d7197e131c69281490745131e1b48311129e23444a68911119e32345068ad3138e0efc19780dd01ae2ca41018c951a42104c20a8d2f0c9e16642ec85d7020e131c65d4cbf900e20243e487cf0c421222561cac3197e246c44e89811a1e322265fcac306d20d8468a89c295870c442f38ac3086a32fc6a28d151506348464a833101ba353469f8d4105a6107c20e8651191734cc0e78c8a85a70c4419880dd01ae32546908a830f661ed432b865505a634bc3f28a310fa6202c41387d9100a33d40e781490cf60ea42c381ef009a) (ReplayFast.packedGroup 6 0x2b1432b8c2907962e643cb86271a8d0e5601b8cf7072a24c46a88d8113b524c66ab8cf71ac90e5601b83950c9623346b48d7e919b16ac6b28abe872b16ac3da8d651b25094635888f30e1901fe30a88cc806f07cc01b8395140227fc4988c8512f2198c3328645140218d4302813f126a22dc47c831119e609443d983a3077a0efc1e487ab00fe27f2128c2511401326625685e4926324c40f948cd828217ca407c5f30a6217e21cac1f30ca21ed420b8daf0ca200dc2d58395121a25244658983101e35741b48949121a1ed420b841d083e1ec46798c991a1a073c40587ed1af61f92407c39503e61eec3288037101e32a44fa480f93060da459685ab19e6179c4658949121a1ed420b841d083e1ec418886cf15e61d3466f8da30fbe284c50587c7101e1c9468188cd0d610e5632887b5082e07cc1ca8db6901b06dc304439583e600dc328880d072a329a6aec3690f6a105c20e841f19323574308867508f234f60e787df101d329e3da84171b520da420e841f150a326464e8d5d194e1f7c40781cf19fb19e429b8674994f1ec42b38acf039e202c3f68d78872b1ed420b8da9072a199a45ac6d90092367a1cac63506d21ed420b87b106220e542b38753159e177408a832f06620ef410787ab116a1ee439389be916b283c6dd8a06872b105c31a8c9d06d22cb45428cf30226368c3e383951966179436c85870b8a120c66d43959b4618d41b48b2d150a33cc0898417083e0c4467e84ad0b9a033467c832f066218241de8395040614143d58dbb116a1c4403f85d9141e1e2437f48b582021f142d1878f08ee175a406c6510f6a105c01b831103e6203445a8ca69a771414383480d86d20c441c886350c0618144068c8b0f6a105c6d487b5082e044c67c85cd0a8611fc64e8369165a2a14679841f0f620c442f284ad19fa155c2b38acf0a52177408a832f06620ef410787ab0e4e281a67ec6cf19fa33745034cfd86d21ee403f89bd0f560ef468b4cf98302031c07c480d993a0da43da8417083a107c3d883110722369c6b38cf3150a322c2ef8cb30db232646ae880d19f2161c40586730fca14ec2b384de99331ed420b841d083e0c441e48ac119320cba67cc7c7039e161c33c4cb3936a1ee44e94c8b8c6a1f042e285c90c0a180c0668181018e057c23f8543065e025c04483bd0a5228ec3d54ac1862234f203fc7b90e6e1c9c4de89bf041e1b54659403783e600dc50089ff00fe24c612887b480ff27744bc8935116e23e418881f300fe27ac32f866119f227e46d88cf31262185c2f587c71b4628c469d87b29263166c4bc8369126a22dc47c83111a5a1e3c2da8cfd090627ec39686b1040223cc5e4870d0e1214143a585f7072e1eca03fc97906d2277449a88f90bce36c412887b3158a23d41df807e91eb0c4419783a30742035c0d18ac084a3105c03fc9bb0f7227f201bc1f3191601fc3da84171b721ed420b8dab1b6633b401b89f280ff192c47a893112ee27d44ed89f300fe094420b8ca793721ee44f84c8b83e6329c32887b5082e36e43da8417191636d46d94dbb8e5a1eaa6dac7b5082e36bc01bc7b5083a107c64e8af3006d322e3da8417191636ca69ec3c91841322e3da84170c4a36bc3da8417083a107c1b48cf3150a327464542d38a7e1f1a03fc6550cae00dc20e807e84a30da4542825105a5329e0f98db5194e1ed420b8d3d1b7336dc4c14d3d8f6a105c6d987b5082e107420f8d3d1b5d36b610183309a7b343c23c8036994f0c446538983130225d41b580dd065e0efc6db4d338e5a1ac2653c6550cae0d9c69989e7125a23c46534b2d86220f245964d338bce343c699807f143a32ec6d6407f81ba0d9c32a8657062200dc03f8d3d066134ce20b841d0caa195c6d7803781ba0d9c1888cf3150a0cc41018d33007200dc08f4db583e636d44c186510f6a105c6dbc9710f7225fa6dac1f30ca236ae3da84171b5636ce6d989e69b5732743da84171b5e1ed420b841d083e0da46798db1150a322e6d58c8a994f329c6d9c9b70f72278a687c0a5014219ea169c3691a1e0b4a6d8c3691a4136be50e8dad942e1ee44e14dab921a36a647487b91209369e4b489570f7225926d2c3cd0f2e0a941d04da3883e10745184da18b0a13042714d9f959a159c2714c958e3e23aa63cc4171b3107ce63c899903e6267448e88e1113e26444b68c950ca21ed43d88bc1083e10743a58d9d0c4e367c51887c7079a1e5c388871f0e360aac15786cf132626544cb8c7b0e12262c47986dd0d59367e579899c9b3b1ed420e841f0f321e543398479079a14e45254cd18bbe358a64ac953192a263448e88e1123e227c450899119a2189c31486510f6a1ec420f841d082e1d2c4c48383101a1f1c14f83cd0f2e1c4438f871b132626544cb870911e61ac463a84ad03b603cc02b8ba71315334648e88e1113e26443cc879515560f341e786510f6a107c20e8cd09b3715042c94c9592da32544cc4d99878a362e0e684409a83247c00a8019002e221264ac9910c461e643ca8479079a0f3c64a8abe99a311e43f28c91101614e46684c958c462474470889f083e107451887c7091214e429e86730b6a1ebc3c4859f0d9e333c35e4c7983e6350464a8c79173132566a081f3192a362a6cbcd5113e5325664a836903e635046ca4c1b8c46306a6cacc831731)))) (q (q (ReplayFast.packedGroup 6 0x1ee45464e198ac6385e236850c9a9f194c6a743df8f9e20fc1ef4e15809e047a709c3eb07653846017803107f60d1a707c3e50765349620a8d24984b107c61245378a6a14dc5b64e0d9c1611040ba817116c5382e0bd817716c538261048d3e9c0f0f2c3cb4e05848210ac1ae4e03842238061e8832c9beb11e43d887b51126223401187af05b22f046fa86749bff0a4c3844dfd80260044007860d0c461f044714dfb9bf21e525d5c6d5175537e63c786910b6937de2c481c90cf537d60cd8a4a9757083c5d54deb805a00c46f54df38daa083c34e4df1837a06dc1db4def81fe37b60e081329bd70c241394de98e4a1ac2409cceb1026084a6f3c6810d061f0a6f2c13d027206b40ef4de38e4e1c1a6f0c6bf0206333a6efc0df1bbb12542468a409bb715d43044dd98e3e0f5c3cd4dd784222eaa6eac7310e5e01e26e9c0f50685374626584cd1465373e200840300f129ce3d287a30802100c53946c38f4a1e8c35681910d8537361f983f517ba01e42a887a29b97055430444d588fa13526e4c3b505720eea167c2cf03de09fa6e3c2270d5937163c5832c8a5f14bc24b4dc3926e005c00a88d6947f082451f4dc187b636fe38f87969b7b1a0c189878e9b7300f43e38db49b6f0e2457e4db58aca06a451844bd8b4612f42ed4db3819e0c541974aaf8b92172c0c88aae94db31f45364db1802e0064020465f8cbe2bca68bc3691a2d36be01780330b9d36ae3068b989b53120c2e24da7814a027c27289289b3f1cdc3d14d978cbe1ec26cac59b0be5364e06280f89b0f2da43c14d81860e1e0a6bfc2f904a50a860f482a1050107b60f682149afb0b142024d7b89d211f42594aa58e822a926bbcd4b041e24e26b7c48f09bd35a601e80390bb5359e12c825505920be26b2c06710c5292652487d89ac333844e04d5d86d20d844e14d5b898a355e35d87890bad35463148d4d879e1e6224dc8510fb911d65e08cc90fb107ce23a879101a626744c881f30f7a1eec328849a9a8f121c3e2449b8f6a2644328849a974f0abc3cb449b883a107c21a8999123a238448f889f114226444b68d4709ae015c5e08d9d0f623324311874b131a126c4a98c9107060a7c1e687970e221c6c38f899513261c244798c7501e6076c5d3449b913e247436c88e1178236743118cc90f62012445a8da3197a213c1e684c50f2e175c270871f0b46126a6a3c7b11316264448e88e1113e2f046ce86270c4626343ab8cbd079a1e5c388871f1766264a6a2c71b0f2d34a63068b649a3b0db465ac1cd088511d60698475133532c634482350d792dbe23f85838a8612ca23ac0d303e6265c4ce89910f7232c20cbccf90b99034e01b898501a6287c5cc8a0306d233dc3098475032d093e0e680e281a700dc510898503e6034c50688ff049d034e01b8a211406261450f80d313d233cc1b481f30b06351c3dc89c7077e2ca45b78cb4997f16644f44cb593d2080439b85991a512dbe4a68911119e19bc67a84410826363a2c1c0371406261450f89e9129a244446781f314361ee439b89c716de183433a8673038a0c441b483bf065e035c6d88cf31652080c65f82010b052dbe4f488cf06220da43dc89c7077e0cbc06b8db1129a33cc4888b29040632fc100873707221eac5eb8cb5142a2dbc33a8673038a160e6948b2904060efc6d88cf306d20c442cd8cef1a8a160c1d184131a5d32d635886ad0ed21b7451784b09917166c2da4b6f8c4216bc3ee878f0d161f22127c9c70f72286a069c037130a287c1b48a2103e6351c3dc89c7077e345c506824f196a25ac32287b9138e0efc1888369065e03345948203040233cc39b85ab129e253448888cf140623441c88c850bce18d464586030c0a17343d585df0a0a150c09f81830906276403c82b916de28541d18d1d0826034c6c787c5097a168c345847a96df253c4688a4d0ed22dba68ec13f0ca60e441d184131b1e1fcc68e80e30dda02bc5c0809702bd32d64e383bf0622261450f8369065e03341c881130c8a321431a8c8b08ef32642e6424f806e280c4c28a1f144207cc6a387b9138e16ac48888cf049e35344fb83bf06d20c442d0878f16520cbc03f85d7040635d423b8cb49a9b0efc1b4831112d616ac48888cf14062ca41978203019a35d469885df13b2203407187f10f86329625e8cde901b072c0bc8674849f0da41df8d17141a253448888cf06222de40e68cf316520cbc5968679088223dc06680cf0a6e104c20a824f194a358440685a717b228c26a3c0371435342e6ba8cb484af0b2c12b4ca58c1a16ac4a688cf1a1614ec29b85cd19b63292698c6350b91030e0d280c283eb07d46b74d0d8a861822681c4ad0b95337e2d185d699ab0f2c5cc8c290f2e189c38f87d8995304e409d818703bd23362cc85d6901b0d9c5968d5a872b20343014037806e0e5446689e519ee27fa466c395006e23346ca4ca7895a314636e89318e4a1aaa466c395006e2604466836706be27fc3288c510f6923364ff88cd19ee2792466c9ff130223346cb48ef8f8a368a1cac037072a23e445b893512f20da447785e7126227746a6841f083a34c2498c5ab06d2179c6c34395806e0e541b4893119ee25d2498c39506d207cc01b87910f7a10d466a83690ca20dac1af87b5083a107c6be4395806e0e5466a88dd113624642f38d770f6a) (q (ReplayFast.packedGroup 6 0x7cc33485d30d7a1ecc11b8ad88cd3130c45e80130022003c1588dc1066a236c06e8b4c8ba7224c4468759146220cc3a684c3117a083c6c6853d00463374391812b87ba036419a406f898622f40098011001e01bc33488d1110a19f40958411084a229418887b50f1e16642e987c111c504ae009800f0022130c45e88d50d8e19a444288d100de227446287b90256236c45c8e3510e619446e08e291be92276009800f00222354334888500de232446088db1226227409580209227130c45e820f171a1c4473087a49183004c0078011098622f446a86c70cd22214468806f118a04ac4398b8d12261c4407f88c106b904ae26188bd005a00c46f58309115a09ac262812a92272344009800f002223546a18669110a01bc21a88c9122638b445c49138022003c0098669110a130c45e88c91226234403784351126223411b8e3b0d721ecc72e87b09c772344449888d0046176c2ee85a30cca169466748c1802208cc5248b55118137ae3718dea949329241224e2d898622f436a88930046083c7148dc11852094c3f0882d05f20b3416587b29b571b8c0104b4d9c42238a524c2eb1c752266230845d0ef21eea3e0c0130022003c3bd886d1c421f046d588da8ef7168452447718e9a1eca244c4870d021a7a19fc88d00460c5418987c280df004c008800f00de0082095c23317a501c62c084fc80df01c4037833f0cd21014095433f8ef604ae45c812b1162004c008800f0b322344018802f067e221424488a9006600b472086511132236c2eb8b170c1a12ec44387a70f561dc427e477b8912004c008800f025622c4038806f006600b4018866911a2103c2cc8b4d0e961d3444587270e120eac1498e2d1172194426385d7162e03fc25d888706ba13f4122877b04e538b6008800f002619a4442812b11621e8c306889911712d365ad88b89493196c2ec48a1959a162a244c02f0062228446486c5098622f409588b11152223401188c51492227437188ad092619f434d8a71055e082471680d701ba037c5a685390a7e122427287c30fa6012a5a6c893111a008c3e387d90faa1f0c0258b4c9c5b224c44680230b7216ec3c68ceb0a7e347c3ec4a498d8a130c45e8893111a008c1078a49171a363424a848d1bde0c5418987c30f922b0c19a83d107a61f72561c4c3117a123424a820f1126223401180dd1c5a2b0c15582589bdf130c45e820f112622340118331161a03745614a49898622f41078893111a008c2498a710dae344c3c4878b0d061a0429f85b91a3e2c345244899805e00b43288b1d098e19d46f788989ce3106c5254e118cb61ed2095c013001e004446a812b110619a444288a9006600bc45c8e1111b6388443686471cdf2d445bc4e119c6a2c526d7c5a10c8e1762095c06f005e00b46f284c3117a19f43638011001e004c334888511522324449888d005e00b401185df117222b42628bd30d7608cc16b812b026603fc25e8be30bb6191c329864f0b4a21b43f48e210f92236c1ea8e5a825701bc09581df035e0d72464c0130022003c1af88d50cd222144648365115123260098011001e232447188d506be19a4442836b11320da444e84c3117a00b401886c70cfa36bc2ef8e11115a0c245e1c4c5178609aa6d7c00f0026004446488e311aa0d7c334888506d6226445c802f005a04f46d781c10c1a19d4734c65111a138460098011001e235426188bd0cfa1b1c01680310bbe22b437284c5178609ba464ce11119139963118b6c9c230d7c01780311c2239944544e11917238441af8011001e004c018802f067e22141b4889d1cd239bc3c6831f0b6e188c46d8a8d004139a62088abf11a138460098011001e38444428e6911b60fac45283111cdf130c45e8e6d8cfa39ae2cc878e9cd30ef47334e11877a004c008800f1c22236c733c6230f3139961b288a1868a2282731c5990bb5397e3018e238afa1c1a6f4c19b033a1ed2261c8c9002600440078021098622a40098011001e00cc01780310d621c4439b88db0f2e28dc1de83471141339618a878e8987004c008800f1c4621cc3678e5f110a398c65888c5006600c435886af1bd21c4439b86dd1182236c45686850f2a1e5c1e586bb0d7a1be41ed83dd097e130c2988ce49cc723146f488c10e9a2342730c3bd07d62f244524e5f805e00c41bd83449cbb06a456c4e23802600440078e2311be00841c086df1bd5395e1be83449c47004c0078011005e00c472b83bd068e22141ea88db00421cdc7114e578026003c0088e570e22388c0104e5985aa3962672c893111a008c3ee87d91032215416787010a1a1f2418a8ce49cb707c40f3832c9cb30b2421f4e578026003c0088021002600440078e230e6e1e5c46d4e558ab6162a729c67b0aba1622728c4c50b1137a601980311bd1393e1f883469c9b18643cc4e4b8b3618642db4b0d87a22c32724c3d1065a0a9e153843e9c8f0bdc2224e45877a0ed2721c3d303961102720c623162938fe14983ba9c7b205410a4e3b85c61c2271cc3d5087d38de14c83b89abf082c6af4d1f87a6347a71acdfd117138ce1de8e318c1a1e62717c7530fc938b642687d3009a037424b4e2b8f721e92714c71d1a26389e29d87949c4b02cc0a34e23806600c436f86b29c4300cc01786350b99387e2f984111c3b04fc1da4e1b87c220fe3e7883e951b) (ReplayFast.packedGroup 6 0x2b4053808d0d8a1b3426a892a923f194449b406d926e194449d8937011a022433586c700da245c5cf867d1b521a7c48f89370cfa0824107891b1d3e13144958b2517713a7e469809d1122175c2ee86bf1aae16942d182d70eae2afc3e48e9b834a1fa2036c93b0112023449b866b173e17246d481130d8e19f4469809d01160224448808d0d361a7c38882af1d36325c036894b16b62f0438e8d43157e1d6403387c710c628c40d28de91d3b2f8c511c5890cf101b6035806d0f56181451183f119f13a6e33e88d3013a22442d08e110ef62ec43c785d705b2040c08081eb1ba12e7e0458089011a24bc2cc85d7173e120c20485b50c1e180c64b4e998ca2234c04e889117821e545ad8d43157e1c7c38e87591a9e292a74bc65116f1247e48f8e9581ea1722749c69f0f160cc226ac50109aa140a593cbd3098a2c9a5f4c0ab01522fa2748c72f094a3a3e383857b09013a362128e8b030228e2745c37b06853a26184877e9d0f0ffc51d4e8587e20eca2c1ca2f0b053a0e0c78b0b003a03ea740c2950e1939e61a28341031a39e273fc3411cfb0fb41f780789cf70d141a086ad0d5e06342a88e79858a01e273bc29307660bb43844e75876a0eec0c882b900f137866ab85d70bba1d5c3c485a30b4a3782739c553032201e2671c5a719c539be18b878e9cd3192c5d885b5092a124c6ca87b508f219cc0d082d9147939861f987a4991f17e42f881a102de323a72ec809028d38ee3d387a307ea2b6a71aca3b08061e9a716c5cd0d520d1a5a7c71d169d208621088210fb1161666486730cea16140b98a4a9c431ee418487869c2b1e646fec66f088137d63d98ac51bd20b345184def805600a43504915912e24543f04deb80ce21e43904ddb8d2637126eacddb0c09373e48b8017003200544414dcd8396189433a4db1831a03e266fc4f3161529ce2358cde801f003c5394dab801e3732536c00f14d934d60078dce9a37003c6d84aa5801e2a92682c00f1ba9326e0078d0498ff003c64d46c3801e1b0a557c00f155d2f960078be498eb003c69a4c6f801e346a636c00f18e9136600784d898af003c6374c4b801e31fa048c00f012130c60078c5697db003c636490f801e243a047c00f011d0106007804097d7003c6254093801e024a021c00f0085011600780449533003c54c4bdd801e2f72575c00f15d52f460078bea9797003c6184b4d801e2f42587c00f161d2b6e0078ada9543003c5504ad3801e2b4a54ac00f15292c260078b0894a3003c5284a69801e29a203cc00f00f129360078a4c9477003c51d4a4f801e293a599c191030a0eda561c65b0f6128fe2ef80f89227177c09a48d18a86149a464c3711b1523060c1815e917b0a7416348a99152008245cc2b7052d22c61fd818b0f4d22a61fd87b911521cfc3d248a98f720fec3d3800f11520e1c43087b907f61e9456d8737031e08b41a348ad83160772454c8610f720fec3d2800f15b60d0c0c787a691271944339488d892a123451f4847899619a6288847a838f19f419f81c7098619a20e3ca6f11d6071a334cccf1462094c15587c6898708dc6a486bc8937040c2ec819d02390cfe10681c7840a2902037c6dd004100be1048313066100b61c0835c8047196c670401385ea23da008c1b30221003e26188bd1192126c4548011001e004c037802f06fa221446a8385110600b445880dd00621b1c123867d11262234011859914fa16e424a8493091a0cfc104866907a6383459981c71b66111408187c5059628c2334c893111a008c3ec87c70f861f540808e14867f130c45e803114de0cd4334833080630f441088334805b004c008800f117200c4436802d115a0bce26280338b42191c2eb402d801e004c008803110da01bc01783851106126c45488b9039a00cc01685a10c8e175c33c84bb0b0236ac27e40319172004c008800f00de00bc1be8885093622a471088db1bfa2c52017c0130022003c439849b1152130c45e8033005a22e401785ab0b320cfc44185e3039a230444380310bae2fb433c40319cd222e2017c00f0026004447188b910e6126c454806f1192130c45e8893004623444368e2111b600bc089837f110a083c5c683d50e3a1c7c19a832d18520c54656402f802600440078873115201bc4648893111a00bc0188883071e07346fe867b068e2de4555855d077a194432988f708820bcc423842291a3004c008800f117222a4019802f0b42191c58b88871796177c7378882914b040c32e8b74867f130c45e80130022003c43986cb093622a433e806f11920dfc46a88851be6083c4528d8d14e20cfa462c2f5041a094a460c6cb098a124c5db433f8a7a1234561833f1bdd229626188bd041e2e346c6833506620ac4334c3d30cd122761ec87c18c3e1e62334c4c3117a224c011853d091a0cfc3ec45d38cc21ed224dc8d1098622f40098011001e01bc1bd88850706220c449888d00461f043da87b105b2126c43685a10ef636f42eb81030202374224dc4c3117a004c008800f00de235421a837b110a0e0c441838110e6083c33e88c91be6350c3e08d8d0a7a224c01185d30cd2040c6f48be30bba2dd408e84cb092e036424d47c180260044007806f06f623241c08383110610d4331865b0cca21b42e9c4c3117a004c008800f11aa19f444288731be6083c3638893111a))) (q (ReplayFast.packedGroup 6 0x253a430c0a700d624ec48b80a98b9a32642e440a7918a029c1c68b2b124d029e035893b1236231449f821b10c203a405480a71d4524fe4628385127d2cae046808b01122c8451b8d408cdb131426f866d162d24fe462806b127602ac053893f04e52c9e07a8b2387160d12590c06b127623141138797077a2c7e1be8340923701ac49d84a7118a245c2e285cd1236089c07a86af0dc2179248dc06b1276129c48b85cd019a171400e88c501160224034808d1a8203e42ef813112561b34262891b127f1b7c4a1491b918a01ac49d80ab014e1abc138820104661afc3c587971c0e28dc19883bd12462c8449349178c1a1e52469c3870681231648d88c50d9e251a462c93700d624ec4a78651173e2d6c495874d095a250c628893e80d701ac4a7489183f608b241fc83f07c5208624982010b7603341a4481b81ea173226ec2950e1109de1c585df01ea30ea06cc1cd07aa034e220844505960bda04ecc1d0b69021634181e70d3901b640d823a80d72cac046808b01122fa46a0808501a6248c48d806d124e1a3c5c6871100d6252c13b83eb118901ae06c808d011602245f48d41010a246c5c6820f1b1a14f433e806b122e24dc469809d112230a46e08dbd0f1e1f6403383150f86218c23584890d761d5c66e85890386195c33c40d9811a022c0448be91a82021448d8b8d041e251c6c6853d00d6245c1b5867d0986034c03689270f1a11bc1968331077a0ac406c80cf1d422cfc389894a810b0234045808917d2350449b806d124e234c04e8891010a309426e8821129633545ab87e490430e0405580a9123e1ed42088b2308c9137649b82318caa2bca042c08d011602245f48d41126e01b404e889112462c7c4a58c291b8208c40418085158a11e4313882089b721242104231928e0234045808917d2350449b806b122e0dac58f894b1b8230a4123806d124e234c04e8891164e1c7403387e10f8e218c40f8231077a376c5ab8a310386195c33c87b50b12364426e84db0d3e1afc104823a96af1d643d982d51de52c9e3cb83bd04612c7e036892707d608c605580a907022c7a035c06b125e0234045808917d2350449b806d0ca216645ba8abf0f622aec73681a505b20c4476e406b811a022c0448be91a82251c49b868f0156029c0358ec70bbe24ac3288b2706be0da448d8b9716ae0794341823117852e5e2d28b1696af251c046808b01122fa46a08b2706d20d7c49b8ec70ca2177c4958ca5022601b449388d311221f0c3e287d3009636845cb894b157e234c05580a9013a10446d18b5708b92e5e046808b01122fa46a08937013a22446e08474964f24dc046808b01122fa46a08ec70ca2177c4958ca5172e16ac0898e51164d2e5e49b865111a60274448878d062a0c4c55f87b1157617643e482d91d352c9e49b8651011a022c0448be91a8201b4493868f015602a46858b271236034c1078923065a10945cb4d0b811a022c0448d4111a601ac448820104620cb419881e502ee342a593c9470156029c139826b04662c9a728c06d0706249a5f4c06d124e39444a5893711a602744488efd0c4e18a41bd8be91246350c55f8cbd1b7f0f346df4f0389061a6a77ec06d124e39444a58799077a0dec0368927015602a477e845c9e03057c3024efd926e3bd62088abe9ca301b4493868f04ee2b9c4a14b3f8d1e09dc59f48c596461eb23c2c01d01f101b649b8947086a3bd43a5874d127e250c3c287590eae234c04e865100da3bf446286791ca2044c2f284d70b12217477f87e49ca324dc32889471dea1d5c3ac8943086a1d2c3a6893f0f0a01b477e88c50cf2394477fc41b157d3946469809d0fd21f443ff88631ca235e2462c6c7126e234c04e8891039607340e287e90fca1ffc3ec8d790d72131449586e312360dbc4624efd926e234c04e8cfd039a071448b87e90ffe35e4262892b0bbe24bc2cc8c869df70aac15884449df314fc29c867a9def0aa417b4d558caa355277acb5b126d3bce33e86bc9de31c4c33f8b3d1ddf1a741de8eed84020d02775c1f904593ba639387aa8f0b02b405587850f021c9c3de4ee78e4e1e8a772c17508813b8e32287b09dc32b2c17b4edf8b42196c58b4749894e1d2276ec8d3013a2b6276dc2971db31d943844ed78e22300a76ac7b51da706942ec4be9884a2fa2768c74b08221eca767c3d91d9b18b43cc4ecb87ae1e5c15584449d9318ac247c48f0b693b1e03689469d8b03340994ec39bf61262760cdf508813afe06e83349d7b040c33285d89d7708841a34eb988321d643d94a818e4a2a0275bc3c50f2d3ad607d83469d6714943014eb18d0a1bea57ac36b1626037457a4eaf838619d2573c7b915cd3ab6155843e9d570df41354ea982ba0ee2753c7130d393a963fa80e09d47042c0994ea1912202743ee88d31d4208d43e44c2d87ba30b419a4ea191a6027444887dd0fb21f2440c8313050607da74fc5cd018e181274cc6230f2936b62f886ef0f6105c60b88d659aca16226d4c85f0b112ee61de8334974705743044b25862636b218dc7cd06352a0624186aa80db02b40538b25123e01b45cf892b150224bc2cc85d709762ed42804b9f91a602b4055809d1122131458b85dd1aae1e242d285a30e961d343ab87b50d7e250c49f81a50e4a333c5d1878080db24ec036860d04ee24dc74c894a964b) (q (ReplayFast.packedGroup 6 0x3ede30383ad0f553ed600f84b10a861524268857e9f6728dc3ca89b71f63188c4dd4faf87ea01e27d6c075003200540c28fad1f5e39d44374faf8c1a005400c80ad19323eb45558b9906ba237c1bd88849f5b06440c7860d002a00641a783431a822e6458a886f084a237a7d5c0790a3a2fb2748ce7d1d21103603a807708193ea61198fa78d8e3bca7aac99d140608fc0f989b31cce0ef41ea8f5518113e961138fa3870e0d220e1c1c30cea069c0904fa1846e3e7e3a886bc9aff08d46bf4f6b802e3daa7cec493166e290e5388d2d0b76290c2da4f9b94a20ff431d8867084a056c22f8463070607727cccdd5170218227cbc5cd019a0cba7cac63518ea1e8c3968aa5030606347c9cdd50c122e042e64f918f061df416d82b50dbe0c2a7c7c49d09fa15042404f5180f23d247a84f8d8dbe371a211c223069105164248422828305040a24f8b836e0eec61982b905313e2600a80209f0f200c0a34f8587060d727c1c05504d53e0641680d29eff09041ae4f7d8b9a049c2e24f7b85fe09aa7bcc10d06b93dde29287069eeb0f542204f73870a015c09a4f71839a280a7b7ca950f593db616f87829ed7005400c88949ed320543ee4f67877a2a3a7b2c5251e193d8e00a8f61802e008272ac4e11caa13927afc3730092047a7aec373009209527adc2bd06193d6611083449eaf015c2f081389eab10944e34f5385ba0c32717c7551c5d35be29b8d6e9ea303c41a14f4f87e22bbc1a180f115b52e3e32886230f322e3c55f4f4d8c3217da7a5c7790ede0b1a7a4c3f907ee01e271cc6050c0605546fac51d00f10b4e1ea8e39088228dc58a82ab1bea05d41694f4787e630ba73cc37d1cf13d164b18371137d3cee5878f3b1e871e943d1863d1a693d0610d86ae9e7f08641a04f3d8f4e1e8c79dc73d1a690a4614880169e7308fc3754f37885e005a79ac3e907ce01e2799c7ab1e630fd4797c3f300f13cb63d387a307ea2a92795c507149531ce5528c729e530fcc5ee4ead85623ab2153c2ad054d3c9e3ae875f00293a1e36386cf12f501a60348e869ce701a47394e7580d239d273cc0691cf139fe0348e7e9c7701a471d4e7b80d239ea007c069001d36ae0348daa94db01a45364d3580d234d2552c069154934160348d04993701a464d4c7f80d231fa361c0690d852abe0348aae97cb01a45f24c7580d231d2636c06918d9136603484d898af01a462b4c4b80d2312a5f6c06917d9005e0348016802b01a400a401980d200625eec06917b92bae0348aea94c301a45304bd180d22f425e5c06917952dfe0348b7e961f01a45874adb80d22b6a550c06915412b4e0348ad2952b01a454a4b0980d22c22528c06914a129a60348a6880a701a4029405580d2015203cc06900f129360348a4c947701a451d4a4f80d2293a792c2b107bd3c8e363821114de0ac41964f218cfa1b1c34d4f1f80d218dc31980789e3b0dfc78cc0f51e313a9e33f8ea69b0701a400c8d829e371f143e3831306c1371e03482271b8e1abc2a88e789cfb01a473e4f1980d2374c1a28a6d1e2f0b040c8840a9e2b19442cc862316b630a433a8b1b08f21ed46f482d916193c4e0348a3b0e113c46034807914a214643014d8580d200646c24c33837a30ca787c6330c113c36386870705ce0a5a785c069002e005400c886e9e1301a431c863b1a6a326a71ac0691c6a1e8a783c18f0685358e03484ad1ac61aac3578b830aa60b0c03c4f05803e148414c4efd803a0442734c60f0b3639a2667c1b3199d3b7610082c69d8f19f458c4ea3837a3a6a750c6190f293a6e0da86049d2305541dc4e6d851a1c22728c74d13292fa63718be89c4b17dc2f881a31c4938ae07680ca9c0b08cc7794dd78372032a6cdc56b1b353746084808e9b6b07cc4c34d91817e051a69ec2c10765346e3ec881904fd345626286c915ad342e323867299df26a4107896e99ab01cc3214ccf8192057a64cc069002a346a60dcc1b13ba18644f54a438b3a08245214c958ca62d3263dc4090c16180c0c2854f0c8531be0c6840e98d701a400b8019002a236a628c4ff0a02152425b4c1d80a209ca5f4c05104e10bae17580ad80d202b25dac31d17692c4e1b58b12806f0c7401b4bc38e2e375a3b1c069030201e23b0c76101321d8a5dac24703e50cfe014833e911b00a44464b9f807a37425cbc31d03e52d760148cee969b00ec6674b3f8a263a42586c0a11a790d861b08b0c91d71b2c4754b318afa31aa595c6d918f52c863428b5c95a31b2c64a494f807a36d24a1c3811c0914be236852e83eb0a940fa493b85c6345245cc1fb117115b627f856d0a0524de0348017002a006446f401181920042495c0e90195247e0348ad0815b005c637406b93ce131c5104069923e24ac035893b176a01a2055c22b0d6101a64a18937015a02ac03487810e962d6c4a7494b87d61e9a4a3c01b04422d3249fc833146124be0e28b30924f0fec715491f929e251c035893b0d9a247c5cf49238f3219d4158891b9bd2161248bc64b0c2619ca462c32d066a218618a80e281f32e0430140a780920db412c408d91e60eca045c01b01f101a6035893b0e221cdc034894a811300740af4069926e01a474c892e80d3251c49b808b011201a40468b211a82029c48b8c07192e218407c8cf90f2e381c1de892314aa0ed432284110f6a) (ReplayFast.packedGroup 6 0xfcc1fa8d0d00f10d2e14d834b01f2104483484a71f323fe40ae8af195e22252834c29b20d203e2836c7b5112941a67fc841120d141ae00a8575174541a632284830f6a419e7ea8a20a0ab12941a78e7e9ff32954223860281f303e47fc905520cb104480b8a1aa0ab0d2c36f9055095e03e4353841120ca191453687b5209d29b61bd8a6d0681419614d80f908560a741a59055095e1a9c3018f99170215dc2b5844702a601e46c0830708960b1a831ca111fde27525dbc9d9130a2edc4b5505ba0b641863b8905f93a225f45db8962a0b726cc50a8a2113b2267418883cb0f2e1a1426286bb0de20e8282ac0f920aa0d2c353841109060d3c82d905f0dc212ac36e90072011417e82e8609027e40bc1a286450f6a26cc5108afb1339416e82a86a70c06416c82e86dd090641743709008a0bb150c23f84b0a0b7401c1bd8543068a40bc30350599e920d1a07cd0550866026433580f8976f13145db40f9a0aa03e42195057804a225a82ac09717023fea829c311077e0e8a828c9e9136628544ce83110d0a39aa827c1f313652a1654288a2a0931dc44df4135826a0e3a816c64520910d2e1a5829b1f3205742238603075a1eac816504d8f7a1e0c372504b8c8a1044824c4831f99111e5c0847f01250d2e2238ea306961eac7cc87a3205e112c69884f316de180c81a8432a0871044241904299df33bc4c35047898a2b5a822c37b120d0d2e223841109060d2c32290438d8a3f3207cc09901f141063a68a12a07f40747f2503387160d0a80ec4f10a92164a1a5cf99036a40bc301854308fe0d2a223c447081240748195037845e0b1a7fbca0d142a19fc5c5444788123fec8129037206610cc7fb8c490c0619142be8447207b10447e244478f7240ec22387ac9893006400a8c49096d40ee3dc8782a07323043d55037812a10243019035813219aa819c409205a180a818c20104d540be063900ca05b120c815c6c5082240a63228fcca04f31743cb502589e2152425c4f378a921e0a174c07500ee102a14dc2e905363a8c79b5023937a0f544c9501b843a0b1a174c29b1d46005c172891f05d21a9c0ff42e9a0320254174801f00363e640af900d00ea0d2e7ff84b285d30a6c00f834b20361a9c174801702b606f43038b810a3a0a5425887090dba1d92174c2e920430a3c0ff501b86960a6c204901b037a3cda80fcc5d143140763d583ad0c11406e303815b1e6d405e3b88a0e86970a6c80b86a706962e0480c8017037a406474d8016a0330bb4172870886970d2c80d81bd2031406e303814f2033005c48f82e503fd405e00f84b7081201d41a54ffd8d3e281a7dacfb5143d0d2e1a58ffb837a06d4303434b80363fea14dc34b1ffa0a6c27980970036375480685c89fd300dc4d8896f13523fa44d55015a00e03dc10e8078a01b06040af429b812e0d2c04c801b201a1a9c80a85750afa1c1c14d50159886025c04c801b053737540af807305363f3a809c1f3135940460f989b0a01b025c1a5801f003612cc03a815f1ba92d665ac89d89fff13cc2e44afb86222bea7fec34b0132025c00f84831ffe1a9c7fe851509621b8436e900d0865403e09c813b030e03f2800c59913c53ff61a58fff012e026421986a709063ff4301857d0e0e400437084ab201b401c804900b952a1eaa804cfd303e6400a803cf49200b0dec1a050038b32268a800c01f09623ce40ff807705353ff604b834b1ffe007c00d86dd1ffa12c27ddcfbb13bd3ffe1a580970812006c00f84b71ffb01d47fdc15f0c113fe63d5844b0f453fde2048608869737541d8834b0d4e3f3a7fac69f1fe13fce7eb8fea9fe328144e78fef898a2c827f5c69f18c22654107897c869737541d687ab0822120c362834b0c8a15d47408fcd8f6a318a226c44f089a1e0a65ac3891ba50d2e7e6834b1baa0eb40aa801f0d8a180c28a85230aee15ac25984f30dc632d27f4c7131be532d603c84830f5610442e484250f7a1e0c17882bd18c632d47edcfb519123f6c3b88a129fb71ecc7ab8d8b0052318449e8901137e0b4c4ca4cb581ea39fc1af8cb49f6b1dc45084cb58ee226fc4fd8cb512c5318e6318a209eaf3f5c3d9869f1b153cce3a68a109b171d34502434b9f9a007c00d84111fd61b7435386df096201d403b85491e6619142be8fb515de2c243d580fd077a0eac0ff835506963d5c3da8a1f138e280c4b58c891b153ed604c8fe89eab28844f48fd114053cce7e68feb003e1b7425885431d0201d4353801b0d8a3ccc3038fb507620eb43a581ff1fc23d527baca1f1442271c4ce8c891ee93d561198fdb14423d544f44feb9f9a007c25b8409096a01dc2a486e31fd52e2e5c5899c9fc73f8c5104feb8c12180c1d6857d1fd53fb634f8a0c971726145c58a0c9fd702643d58fe9884a3f9e1858fe58f7a1e0a78acb8f1e293f8e50f8985141a319c6f9899c9fc30d041a3837f01f53f7e510865114013f7650d865113f93f6e5aa8fd98d8213144e84fd78cfa1a145024fd39fa628627eaca031cca27a27e9c9e313fa3f4631185b49f9f0d5c0ff4fcd88223f2e50d8fc993fa19447e24fc78ca227fa5d5ca0f12fe281c50b8bab132d3f163da8a1a9f871eac3d183eb0f7d3f0611f81fe9f7f188c4fe4fbd8ca227e27ddc62313f13ee61a08347071603ea7dbc67f0d3d3cce7db85151e65))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc2418b0907e610bc00e843103be006420886c50f4a1da41a783590afe04ec32280fb06861ed47fb4c3d80de03e4224847f0c1a120c7b6860b0762291461e4fd396da27a27e2c57f00313db62248483037a40ac80c8a2f0eba0062224c06f0a9e10442248fcb15131b7c37184b2889b19444fd444988922a242264e97837a40a2544c6e7095a1baa224c0f9084a01bc226863501f2170c54484ad1e3e18dc224860d09061b143de8f6d00ae104421881df069a2edc830828d0e1a148c74b89369edb026480e8f6c951303e4212806f0a9e12cc27884f5089a3c7c31a85c30c6e112407c860d09061b143de8f6d1512104421881df069a3f14146870d0a4624dc7b58e979b863a5c6e74fcf8e1a1c24291874b0f663daa7e2cfdb18c52a2678f8e7d1da2080415b821d07720574544887c889b01bc07c8b0716161b742264cdf85120082620d019051a1c2438685230ec930f62088b6d21111136583848308992cc65b688e28b7b0ec4305445183723262226c4250f7e1134227ca5107e631d2226d0011fa50d5e800844c81f301bc227901901f2007c2288b31037a006207cc06f089e03e41ab81bd121e160e2be866a81f301bc227858301f111262de8cde86af113c07c86a700de153c2c184ad0b8616f478f901908223f147fd86df0b2e3f3c620843307020c0c268835906ae09ac02a803f026e00540658449187a04fc163874b04ea40d482d9087934e2d6c4d9505b86220ea281acfc913393fee20881f3134e2afc4d94fc5869e0d122c1c6a70a9e120c58586e10dba183484190071b021efc784864288a300742928582889f03e422784a7003e3fec0de806f0d4e153c2418fc514a219ac04c8433053a2b4c54a8451058d3f1600e860d082240d47e29086a06b007420886df206a3f163068d8120b5113e037844f01f23fec0de86450d4e153c208866b013210cc53690350dbe3f12838c59913cd3fee0378ffb003a41c2844c9e10ee227a2843d07b210a2e644cb505ba0b603ec1bf8341173642165b689e6a0b70d1c5cd905194261dc45104d81831e36027fdc0f900de113c7fd86350b8612b4353860d0dd6395c8044ffb80de113c07c86a70d8a1b7c20890350a9e29b47fd503583e626ac3b889b29ff718d425680570b7a170c31b854f0822120c7da8ffb20b640a40ef834c9ff718d430684111e3a0d1c1de90349f4b3d247d2444f81f21a9c037854f0c1a10442418b0b0dc21b747fd905115a62a542278341210707cc83dc9a3200616d2828c7bf001e3f248284ffb8a9e3fec0c78642a0d307fc0484ffb8a9e120c7fd4b9793462e5c4c650099432265c5cc89ac9ff7190c8048d8183220d1a226c5b513c50d2e2be801881f303e4037844d0bf60d2c0de8d811e3e06f46208b310cd53606583801f16620062226c0f900de153c6bd8ffb09e613d427890690c6e170c31a8f1f093e11346c08fcf812e025484087651a4d36063dd8d8105da10cc6208021002a148c373860b06060e04667813917e6119c7c4c2b90e1931061458c41002d360680c8f88889b3c7c31a860d0dc611343af875d1b0210b47858017208a07ca6c0d07b035e42041a6828b1f9e08740f989a7133e255474b89b2889b30f4693908120f610ac6c0844d1e16112c1a181f2a10306e40da80cb011d41fe1e583c513113e2661e8d271f1141e64d48aab1379410e7a4834281f341e4322806f01f218d4821507b88661ef47b6c2ed1ed941e603780f90c6a183481e80f920f213c403786c5090618d478f85c30dc641ec83a854f20fb3d24745507b98c610443de9076a0f301bc7fdc54f16de3fec25950779d361e0c15e82bf060a0d1c83ac1f3135626a44d88cef1d4d41c623f8582a07b407c14d50358f3228044e288c912d140a604b81b51702182a07cc06f08124094583801d01f240a430581bd0c8a294481a8019086615f481e8307207540d60de9034a0db2db44ef50298822120c362902900de41a62048b071ff700742c1c0f90c150a6e3ca8a1881f306140da815e80df104414d80f900de160c35390191ff6129c751906920d6024c8365069a032295471c860501260a341d68709058e1db43b24ffb81f2160c80c806f053610447fd81bd20d641a42508af0a0d33fec0de80f920320a6c208905d0e0e15f400c906c9ff703e42c1806f05363acc52a90689da339f41a345838b063a8c0378ed120e241ac07c829b08223fec24f8af09ff72dbc30483b10e193b4603780f905363acc52a8e39051a1c2476888949d371d2c3d9458380de03e414d841108123fec5d186030b061c1c2be801915e1160e1768a2f012101be2c1806f094e0a6c75180f920321a9c2578e9b16621044836c01515e1067e0cf8a4a9d37406420886050c06310c09f815f0a4621bc0c187ab11b610cc5368afb1a8101be07c858320320a6c74d81bd1662006400a806f1a193a6e07c858320320a6c7598d0d0dba3a6c0108c4398860052686d05d1a1a12c2834c60300de41722c1d071053603e48348ea320e641b400a8dd50afa40bc7ff8582a0db191414d80f920d23a8c2089075093e41b283acb6f0c12057c0398f0c8b07160c38350738c0618145b7902f1ffd41c680c80f8a0df33844e1506988123fec1a58c491662180a624c40918921822686c0771e190d2e176870681f303e41a587ab075a) (q (ReplayFast.packedGroup 6 0xb4414050d58b72278a869c3d5133d2a0e541889ea1a30e045f547e783061f9a7e8c0171b8631ac7e888e2a19f2c5c4e450cd80e6054c865c091052d432664e8934a187117c231838d17e542667b482129eaf16e40bc85b498a71efc3d14c49a186314c7ab8c490dca426425490c78f46402c3df50c5818a010284ccf5721313dfe1be8f7ea187314c7ab90770c8a3124860ca1b217303e43d8507382be0a442be86069f331c1c173870c98a7314c624806f1f3241cc85c8097012a06ec0d887652182430c3dd86450e120ae415a8463217d430e04a82970e1143063228d270e1224ec01690bf943642f64e090bb99c226b285ccc4918a641cc62d866b216f148c38350b58f62286a859c2872166024276dc0171db542ce11e81fea163090417750739892314c7cc86e518f612a427990730c1a170c78f90090446395a857c21703fd244e4898139071a077a849c0950eca4272839c6030a4617248399093207f02543b24e97a03e40fa629cc4918a6411474b84f30dc9425e1118340a10f0d0c1338346a08b278c50c8fbf207940fe81e8a190d363eea7cccc490dcd3a5e74b8f99211a172278ec577170134c67ee87b098a7183481e4c4980de31247ab8c5315121b8c03a8543096a416c304909b0f562a8463280c91e3a2f5a629cc530dd213cc6248f571dce2c243d58769210e12a46988d35031a101415c8f129893314c0378483207e31242a78b070b863c7c5448307214a3d24822876906f6117a822d0a51a4e4112624d03f18a6120c62483950a3a10245b78a8909e6425c3b68705214a172407b80ef1e9201e480d808ea12f314c624839516de13cc28e8a890812120c2e490a501ee03bc84a4c4998a6312454486e300ea01dc2a1909720b5427e1e583a69893314c84f874b0ebe1d747b58c491dc641ca856c35f06b9427e62986e909e640fc84384a90e12172484d85232146427c14382b71e16401c0f950a385221c22843c4090e0d40fe6298483207e153c58385c31e3e12cc54484f12146421c85685ff0e0a4294857808f021e032a857c21d03fe0d441a250ada14e023c0ac860b215706ec06550a785161c32843c7bd210d428e3de90870ebe3c9c3ae8017112a236c46f887310de235446b90a3078a0dbc20b8e14a10f313c3c1503f98a6421c54486e300ea01dc2a1905b0c120e54632801b1e4e1c2c14b8099060240fa848c3950a3a025484e86050376032c8488fe6a13b053c0ac9095a12201e2843cc530dd213cc36290990952172484d9095213a1d2c38290870c8a42ac07790a7186142ae0f987b11365429e07b90a700f1421e25486c50c0a1d8c063808f214e07cc84350a7843a07fc11990a71de62822853c2332152429c77989a8a153271c5ad89baa14f2ebc7d48a0ca13b120c8498645213a42960f989a912de33bc6c6509598a61ba427990990b92426c29184a920e6191484a90a38ebe42867b58f0b19c224da84ac709213a0a4484f8287212a31aa84fc079052e03b4048509d81ee03bc03c8d27112a237c670886ea137180c8468608a13312dc204807500ee180c84bc60918ca006c7865095802a36147858d831a8221f483f8d16a12718148398763018e4246693808ea0eb2c5c4eb504b8f8611d27f4c9fb1ff62afa629cc531eae41dc7f486e30d8a3d5c83a904aa0df41bc4d7508d836e40ba83ac6450f6a1ec4584908ca09728344c28a03136624444a68fd70c8a120c0f98ae70f56271c69a84030a56150c254860913d23fb46328dcd015e0cfc2d184cb0bad3fa66298f5720ee01bc5b784b3096a182403a87ab154231946678bd7018e3c76374837d1cae097c1ae4c53a09601bc362909109e613c437186450906424c25490951fd2314c83a8f1d1d293fa67f489af20520dec0f94fe99fae3fa484b4c53a0ea242c6188c5306ba07e41a285c301ee31947cc50979f9a1ec4728837b211942562418c62a1272c1c25b84090c1201d403b8c65199e06dc00d866b013215f41228fe706ba0dec83a50918c8a120c36284b318c614ac845508f8f6a1ec4846c74d1ff5422e7eb8da70f6a1ec46c5869f0d3600a4157904118c224044d589fb1a862f0465e504ba096416c371905b18f612a436290751e920dec74b85c3068541de3018e97081141864d484171379412e82d8c7b09e21ef424186c518c63a5c306904aa0b72dbc25990558a9e180a825c5c31e3e41dc1a590359362105c4e2502b8e9a2eba814c9af1386105c7da4ffb9356105c4df4f6d841e266a7abc635160d3b7600a815e9d2f180c8398097170111264ef8fbb16d90d664f08e6713f50d361078fb6869741e43cc8bc5179d03e63a68a0e80df03e403783591dba29441f98c75069610943df434b889203e41a58e9706b21a9c0378edd0c76129c250801d0c1a104424186c50dbe2c2402b81df20aa178407e834d20c23f4a76ec35900de153c07c84490696129c00f864300e605540c88e37885e38da1acc44906b23b7424f86e4869711fc3869019145e0ec430581bd06953b760378359187b1834241835686b3112423f80f900de0d6478f84f500de0d6478f8449093e1ba4182848301f211fc31a84110d8a412c631860b1eae0ec41d68edc86b3112423f80f900de30f4528835909eb0a343864359987a03e40378a510c76153c25c86e309ea13cc812844908fa) (ReplayFast.packedGroup 6 0x26c42588db11ae3fe444188731116191434280491ebe11d46d08fa11206048a66fcfd1095e337a147c219002e0a3c11e830107660ce41354fd18dca12a466fce7d00f2337c1d94b0797f6225216ec1d700de0b742a78b07161639f436e83b502ba402275ac88711163fbc44a4b49868e04c41a04aad9442284c7f789d6888f188c4f042dd9692075c81284b500de111c36290d50dc60b72224cd8b0f610b765778483174612dc2958fd11d0201dc03a8aad1d6a2bbc74090fd0f7a120c2248ba305ba43fc7f042dd802e408463882dd0f0543fe1de8e8118c602647f3874b0afa181c1d781ff046643fc7d38a1ca1ff2cf45ad89faa1fb025c04a87671fcd11262248a0a9fa3238c439809110fa00d442588db0126023c46b867d0c463f4434f859d0b3e0cfc2dd81770f313a5e7eb8e96955b3f5c5d182010d3e2ab287ac88b18c2236a876cb5714952ab67eb88bb1272277c4bd8a0d10fa28145568d8b03ca1ec47358665016a3e845cf8b20955b2ab44ef5021a042005a871c74b212b1ec47b54b4983ae01bc2238aef0906435436e84b100ea01dc5a48ba31f563a043a590951129090e00b828f048607fa75ac3e51b6e3ad286ac1d715de01bc2238ba30906434c50d8fdd1cc9434e740809320f5421680090d4a0f71c1c7cc8764a0131a9c2558e7d1da20ecc1da8cdf0ec5111e2a184091cfa1a9c1d983b51da205743b1828d0512111a148c2910221316604c8c589f4b025c8174c4993c63efc50c41d798921a9c0eb8fa50c6a2c2c37086dd202618d42a7860d0906003c87187be9f4b075c2a78c490d4e120c3628fa50dba1b7c58585c30c1a3c7c14f8da72012401c0f9904f114623944d089b1134e1e645ad8abf0ca21d646a7cd4f0b09402683d9009205541ee4d88a21138a32bc500500997360d1a7d2c1d70a9e183462486a720f62c2c37585c3210a3e94804508594322e6c58f902aa0f7153c30686a7090612b43709085210641ec55590d321c7416406685bb13c5434e5b689b6a0ff27345c889faa0571e6483f8987162a267a814d07f21a6261a76ccb092051075e76c8c4903ae1e8c3d590ed0d8a40ac2578d35152a1efc36f90f8a18326ac7f789a0a05743b424186c520ba430458490fb1fd2438c801902b0b3226da871d0e321fa40ac87a89a0a1fb43d44da50fb93b2280c336c9e9197e19b45b64ed99892075c3d590ed21f61b7c76c84af218d43ee3d187ab21da1a9c24186c50dd61da462a87090a86148c82e82b91a6a31b40c186051b4e07cc4d0896f1366228c322866b032a2c5c6ad8ca5098a1e242d2875721e32d3435f50ed8dc212ac36e8d352025438e4d3902b1375075e62490e30dbe1b740eb86a709061b1487684af21e2401c87cc1f3135626844d389b3098a19443a68d56a1e343c487bd029143d43c687990f0a1eb194458b50f39fd21d3468650f1936628844c289d914063b6c4e384c5078a0dbc3cc84df09c219c41258444a1df268420b89b4a1db312487186dd03ae120c82e8b49a0ce2d24732c7b10e9a284c4fd8e6513c10d661ac8a12a1d726bc4c08bb5133143a6322908ea1cf02b464c835ca1cb3d2446950e383ae438650d90df81f234c286dc36b12c9430650d90a981f242567718602a12707cc4d34f838c8a430276dca150d0a2d6272fc9b1134e188c4d1429183760a425d6cfc7143d0a460d9860683af312414887e7095e075c36f86a7175a407464990071f061c248518edb0cd61812649cc930f7a397a7c1c75f1e4e3c2c6c28edd976a350276dd0cd18da0a1c76e4c938e961d7c49b8f0b175e3daa5d6cc4905221f9c25781d70dbe1b7435386c5032a40745d6900703e6228c4728921134225bc4d389b30ca213143d88de10eb21d5c6498d78975b1b7436287bd175a397e7c88708975b0e543a58705175a18143228f82975b056404781ff04662eb4686d0a9175e2d6c4d34bad93b2131436042919892075c36e905d1a1a1c1c386875d072a0a425cbc89904d2118a3f3c5231cbd103614382fd85fa0b1a0ebc40d189201bc5cb86eb1db22eb41c084af0f76226422f82ff060601e43f381d71baa3b6a5d6cb97081a3124353806f0dd63b6458f84af175a170484990950cd6388e2918e22a12b025c04a81b1037606dc3b280cb03264252849c6050c06148c84985e5070a436c76d80731db9436e120835d0192010463890a2a16719444d34bad8b92033484d8523216618143228a17175a26c44e28ce114412eb65d690d91f92270420b8365130d43664ce8365138d2eb65d690cb9f92270420b89ac975b26cc4ce907f175942ce849902ea0e70d941694b9798921a9c24184ad0dc212ac86c9007172e40440f989a70c46420a7c1c7b11ab6276276cd05d09623434383870d1f3201d400d9073012e1d92206ced918921a9c03790b30dd60e04865840d21b63e0c29190dd8e0e316c30150db812e025484987650c0a1c240dd82b912760d72859c3bd095a1b842558f49172e07cc8088e67134d3e0e8598381002a09044a182ff02163e0a865cf491cae150c84d50b3a0d20a4415c90caa0d31c2417590690ec93b6620382e918921a9c86d84b10dd6395c84d818d01de148c20582b921663b6286dc483095a43668338fc921b2105c4d889a7171e268a86cc9b7138a39944dd50d783420522140c3a70746))) (q (ReplayFast.packedGroup 6 0x11fc1ca82eb0c1200744608c6502fe0d4479b864509061b148478c629e6f226479b86e306f6429279bc6e91e5f0c241c0845c9ccb120c80447e7931a083c4ba44b58f56128c79742e780da11fc304815505ce1f9c3c882eb072a120c36284b50a5612742518e6507d63cdc3354f6d950e08ea79bc6450aae416c87d4e658f560b9a25ac06d08fe18240aa84b505cd1f9e25284b59e5e1eaa17ec28505f90b9e173806d08fe0bac7c142e780da11fc175860905ce055425a83510d8a120c63187bd1e6a12742518daa896b01bc24186c506a21f9c63183b306a2191425a849d0946361a5dbc9cf16fa277a25ac645090601e415b87bd096a439437447e786a21f9c3718bb69b5719146c3cbfb19bf27445be89e098e30a1466f82c6976f3f5c32284830d8a318c8168aad1a9e409c7f887b10d3e082472847e786a23f5c32284830dd23f8c25ac49f1cc90b9e036847f0c120e54175835102aa01bc25a82e7093a01e473e83b3050a0ad4300801885cf191403784830d8a1ba43f3801906020b9c1d98e7d18c615246c344b580da11fc17583510c8a120c36284b5176d302615a83b2976f01b423f8609072a0bac1a881550c8a120c36286e918c61f9c00c901d0602361a3f3c48320121804251830500f118062b7857d0f0512d63718fe51fed0b9e14282e71e6e01e21a8c483094e4022175c3950fce3e6400c406d80da075c03782eb06a23024638435180de075c03682eb0c02191463883511512150c5d18609075e36ac385435198e201bc0eb806d05d6180425a82610dd213c41a846019d02180416e435189062edc2a18f31176e18041dd828d05261c1403c83e9031a0d44848906a98e301b40eb806f17f231c279cd0e31f5531c6175806d03ae01bc6384c09976e150c58344b58d4e0bac03681d700de12d46388295181207fa638c64518e22e8c3838dab96d222526d0d07b18e318041da44b585d601b40eb806f176e150c25a4bb78c120ebc3864b078fce41ec25ac60105ba1f9c1dd828d00f2063461890ab0cd50bae03681d700de180c3028e390a86148c14682eb15120ecc146815b14aa0b0483442eb85d6098403681d71c720a34302815b0c06148c0378483076629541608351189631c400b4351910a21f4439820f1b190bae0eb806d1c720a3403783b300da075c30185230c0a056c71c828d0e120bac3538f6d053e29541f38da111be236c048884b006a098444287090e961a3c37688951f9e106458a8a370f6206a429f872110e2350c3f2406d976e2c1c0f283511fae075c130806f09061b1479c86451a0218241ca8fcd0f223fe412386e3151212d429587ab154236ac1de83af0ed21de405e80170aae01b482dcfd70f6a369c7f8869f0d360abc3d8893f85b21d3448089bf0e46106c49f406d943e271c86c806c817b08f4177406d93b22444467864516b22f8c6528b171cb202f40364ff99e720d4413086c50c8a120c7fc8ff6a01f2fec5084ff99fae1ec42248e510d3e083c3a6897c9f9b3ce43228bb7160e07941a884830d8a3fe43718c631f9a2ab48078d4f9fae369c7f887b10d361a7c63082d90e3e1e4c014890113a2353c4fd502798c62ab4807c7971b4e3fc4389871f120222fc4e889fb17c6329458b8475017a1f0a7fcc35104c23ce43628fd71fc619142418fe49e732edc0eb8b0706a23f5c130806f09061b1482d8ff90dc60a241d983f305820f9c7f18fe51e7208cc6d04fe59fae11247f58fdb980a1a7a79ccfd71fc63f6c3d786bc976f1b1403781d706a22c1c3728bb71a0218240aa8fc30906286481383bd07660a2403c84a91d2d2ede3738ff905120d6611f90ae86a3075c13084830d8a1a9c583801b06b21b7c36e80571e721eac1f983f518da417430483af03fe08cc2f0835106b6403c5db8b5520bd3ce63538b0706b21b7c36e81d704c201bc3628f391a0218241ca90ad05120ecc15f83e7048615bc2be8fe4a15b05542418c6d2013191473290669e733fe41448da1076608cc1f390091db63ce45aa89d12043131458b87890d7d40265088b55143d3ce66448edb16aa265449e8901117e284c4e889bf098a0b4c3d786c086b3075c583806f1f861a9c24183590dc23ce47fc86451a0218240aa8079095e399450d4ff98c0618142a1815500f13ce679c8da086b31a9c37584ad09563e0c362860502aa01e41448da1076608cc1de8a1b01f22ac41ac4b0783ae3fe43228d0117462c1c4454fd18082010c8564f6d83ae38e41f987aa9b430a240ff434d910a21f4439834d1115337e12f82ee980b3db44c14b23956622ba441c28900f10b7614a83ba84c3075c03782dd04c2153c2e18f1f051f39f46028ed084c3075c16e848304c213cc2e0828f16de2e8c441490387ca32d2441c6c50dd2220c7eb89030402086434f887c9207395c37448839d0221f433e869f04022c8c2f24291937a1c4c4df428f8d4e12bc768426185ba172407780f7019a3a540eb8aef00de120c36288831206150c3018c3103ae0b74362848300de2bbc74a85c901ee03bc06688831206150c3018f0f17e612a402a86e9072a152466f8219051e15f414882610fde0d04134904c84c31ba41f28339209a09841ae49039cfa01e41d98289051a43d443e488399be1b1435384ad095e1b7c6368e7f1cfa0a7c1af83b305120a3446a8887006a) (q (ReplayFast.packedGroup 6 0x2cc458b491b87b6351214ec7b10e9a0a7223ec7b50f620b643068f1f0f3219d414f891a853b1ed43d882d92192240445f8a1313a227844fd862312463a620ebc6dd0dbe01b436281d708fa288476d8233053a31ec4ce429d930a287c1b4829d0b8a17342f280cd02623df41ae84250d62271c1008ab4853b183478f8b150f32271c1de829c88fb1b7436f847c98f72f7c78f8c7184521ac25efc5c50b9a03d42f24b5f942239944ff447d8d8a11f449e88bf13a225f44fd8abf0ca213146a18be3162e3294598c1a50f12169487846a78c0a0edc1608f1e83af1b7436281d70d4e0f94212837b1d1a28e41d98afd068622640ae8229044203ec0928299117b0b8c1ae46a7955a1a9c4f48a031db627644ce8cbf0c46109411984c50bb62c6c07f8f8512d51a9e23e89fb0ca2337a23ec74d08f9165e69684bf1699080e10184f1862612de11a81f685f701dc66a41d78dba1b7c1c886c5096e0c740eb88cf122227a450a89851db627648338685046a131473584851cc602ec18d41d78d8a1b7c36e806d03ae0bea274c65111ad075e36286df0dba01b40eb44479b023f820ebcaad0c1a1e641de84b70f7a075c3588221088e0614321854b09d20ecc208842f0f661d2c7f344e997be3e4225bcaad096e12e64f48a03133a39044e344b786a211f43d7874d19bd11f65ad907e869732241a544478c16151473e83579c6e0ed21a8cfb519120d2c844894d119e244450a89851db62764510899d197e271c7ba8ecf0d0a29f411b8a371d922c5c0ce87e51d5a1f6217dca550d62180c302815505f608a411080790a323ad217dc20111e60bec1d984111f6a3224844834b129a233c4888a15130a2764510899d197e271c7ba868514fa30b42618b17146e13146b7819d0e36292a1a5d0490f6639443b8893d120222fc1698a1285f70b0420742e782ba28e214ec6b1084a08a4046426185820eda0ebc60d0d6208a447982c10766104482884111f9a1dc44ce8b15138d03f67a482c680df00640ad860a80db0984036860d09060d5c13080fd081201b42a784b7088e075c305801d0c7601bc0af809514a2183414e8a4505723f3a14ec4b90dc612dc00f84830d8a3f5c14e9083001e34d47a582010d3e41b2037c26101fa1024036854f096e111c0eb860b14a240946bd806f07e613d40ad82e70dce1d842bf801905f631c2173c26101fa1024036854f096e111c0eb860b02b629441f990251af601bc3d2876906960eca0ebc26101fa111c63d413593860f544cc40fd80da0984306848306ae0984036835105ce075c25085e10a9e1a9c00f847f14a2007431d84470c16057c04b809508fa06ac667806f0dbe015c122835d09d203f409a44e99a6a3f8223ecb09152a1bac83d830311790d4617381d708fe353a173cfc50d4e0984223806d0a9e18340378fd314a218ec1f98c750f7e0b9c23e84e909e20d343b08b310942120c5af835088fb4174258859709ea11f43b0860b0afe056c00c4fd380da153c0378fd900f2055473a4b319fa615fa1a8cb3102b60d440474b31802e2cc27ecc26100da153c66a4fc58d4e0984223806d0a9e1b7482e84b108fa182c0c2815b00f23f141f98c750eee1da41a58f4a9f9b265458a89be9f8b098436e905d1a9d3cde5588fd89a9f0984036854f088e182c0c28642945f1a1435f426180da18d4306806f04c23cdc372849f03ae353c81e434d9fa613d21a5c2851f89098603686351e6e3c7c2e1854f0c1a120c362834d04c2127c3748a2f1fae318c556834b0f2a3fc4389869f13f626fc1008b5b162a3b447284a2f88fe28bc52284f50e960adc72b902b1a1a2882130c06d0c6a3cdc2a7806f09061b140eb82611512353c7eb8c631fca3ef47f98fda9a9f3c7c1468ff8869b01b431a8f371e3e111c306806f09061b141a6847f093e182c3748fcd18c62ab43ca8ff10e2627ec3288d4f157d3f361838a4518aa0ae4861434d9e6e01b478f854f00de120c36281d704c22a2479a822f076a0ecc0ae8289069908be79a828d17f208bc7e64f3780da18d4306806f0d8a12b425381d71e6e3fe45568b9b07653fe678f870d1fa717fc6e44fcd860e3cd41634f37894e3c7c2a78289051a39d40ae888b11ae2254732c65117f5319679a83b6987b28044d38aab1375111e0368447187a01b46328a51088e3cdc2fe860d00de19142418dc91612423c7e9458583361612632c4471e6e3992223cf3700da18d47e68447093e129c3628c649f9b01bc03685fd1b923c7a6a7cc63155a353c3cc4f37888e007c03685fb0a9e120c5178a451c461d2c79b8fcd1e1a01cc15c864320f63f3e62a87a49f9b19141468a510f62419a79bc447145e1d2c32290b5088e01b42fd8f991c46006431a8a451e3e0adc15a82b9051a127c25385c3036228bc3a586450c1a01bc62a86e908c6395c81587b11441111e03685fd0a9e01bc73a81d686a30a241dd42fd888e27ea173cf3505fa01e2036c06d08fe180c036847f003a0b9c1a88609072a40e2632c48318c61914816908b155a353c3cc853f0f2d317e84789d9172f32fc58b48c1860242c21a8c06d08fe182417382eb21360e5403783511e6e230424186451432407c3628a1b0f2e1ed45e78c5f20c1230600e8c6502fe01cc460801f172e08b4809837b06912e5e3dd8b969e6f120c037806d05ce) (ReplayFast.packedGroup 6 0xd74080838312a5069e45188e5124226c44d0896f130e06741b48d43098a2c045fe87b30f621b043c58687034e08dc5a680870162212419783d508410a6e1b4837312a5095e11b8256833b1d2c554870882430dcc02481030bba0674090419f89c2138c29a858a82230a6c12186dd0dbe1b14351894d119e244450f89b3144228544c289d91db608dc5c8874f022212f43cc87970a7e1c6c37883a1074a1e340b7819f175112f626283bd079a0f141e789c706f60d041a182010452033425e874712d6374c4f48cbf1cc6069c58b474782063d7a25ec9c71222233c4a68a31010e1f1c416852b05f23d44595896a822308dc11989b31222233c4a6841102221e643cb853f0e3612f407f81a506ba28c41af837f0f8e25ac0bc8175159512f626285db097a2f8c2d281a9169904462088233119e25341de83c50726271c53d837b197e168c2d2835d0686374c5a680c5032a0442351c6dd0d8a2ab414d82430dba1b1483186dd0dbe1b14351897d1fde25ca351c6c50dba1b7c860868f0bce1a8c49e8901117e27442628d43124619443328bcf0f321e5c29f87470eb21ebc3e8886310d621e4450872109be01846d2862f0f160c6424290f08e8f27445d7874706f626fa5e7c9d1117e240449e83bd079a0f141e78bcf06f60d0410082290e8e1d640438a31105a1f1c17c852b16563d444b147478f663cdc5fe841117dd1a8e3a68b2116aa1dc43d88565083e2e442e884cb115624a453d831916990d46351806c85371b1412186df0dba43e2121c1d70e22090c1a88d0502aa0a6c2cb83bd0f2e28622cbcc2707710a6e306829a8a8f0f9c15d83b286a3090c0eb8a1b06a21d1c2a3855321510d4615d82c520ca0eca121c1d70d4a1a8c39286df0dba1cec39c8aeb02aa090c14ecf3515b9090e36285970c8a090c76880f7053a31ea121c64502aa37fc1da8c331c6e104412183511e3e37526ffc711077a39cc0c685cd1b0e1e5c5104c7b966227622cbc1550b2e36043024c418c46280a2cbc1550d4e1b142cb841106a11a9e78f86048b2f05541da8e730c090d364eb89c90c462732130d06b14a9087e26289d683af01b40eb821f0d622ccc130844f1d6a0d345288dbb07ea01e428e8ba321a50d361608c41069a36ea227c6df0ed223cc3844261889e1e8a10fc1d700da1ac4130821f044a1a9a10fc1d700da1ac413086eb0b2e087c353ca511f85165e3588b3311e608ac1608c751d521efc01088f304560b0475486a7011a10a4213801884c3075c36f806d0d622ccc4798261142a1a1463d821f03f229443d187ab0eee1da43bc83f500f2155428a8dff0b2d31ee36281d70dbe01b43588b33133a1b744ec8a03130a23cc11582c10f5631d4754860d0c6a1ddc3b4889513d234b47118c6918f5388e0468dff886210bc7b54c7b88d2233c4a685570a3e15fc25d86bf197e2d343298b1684c31b7c03681d70d622ccc4798261043e07e452887a30f561ddc3b4877907ea01e42aa85150b2e0eb430281bd0cd521ce3da87710899165e1dd82ef02b6005a130c6df03ae01b43588b33161223cc36e86c504560b043d5860d0c6a3aa443985971be217f46348019085e0982599caef04522942439c06d03ae1ac458486dd0dbe1b1411582c10f5631d430686350eee1da459985979116221c425809b10e6237c46b888511c62c845aa8771083611e42cb4b3384560b044798b33011a31ec6d0c5ff077131ee217806e811b08ac160808c9667147c2bf84bb076610443da8b2108992c1e73e83b483af37fc0eb8b331c4641ec2fd8525160e40640de906b1ec12c1e711907b0a4a17ec28e8b071b412cce03681d71bfe1ac475a8c7b21a63a3c28e8523052a087c3848e3900f21d9480c8b3298f7057451f8a550c16310480c851d0a4601e463d80149d1f01b47474eb58a4a1204383857b20f53a3e75a85231d1e024a75ad07b0a4a00826ffcdff03ae286a6ffc1d721bd360e78f85cc9adf191485c4d458c0a180c0aa851900f134f611286b095e318342828602947f057452a8dc9076a182c78f8191146b1514321490f9e3e173451f85c48d4f28d404941d780da1b1436f86dd03ae2ad466a86a71ed627640ad8af10c8a06f416e84c51aae2c5c3a58cbf0e12243c14686b117be08aa578cab519aa3dac69e8ab519aa35147b5426191e6098411546a78d4e075c66a86df00da35bc35882290442091457881bd037630cc19b835c95e3191466a8ab50032005457884111e7205541f783b49af70e247a84d6f95521c246a7c74b1dc534f635882291a7931ee0dc8c7a9a8b1ac40ad88f31a8a08ac21882dc9a8b0b041dc4cdf802a360a353c1d700da1a9c35882290442337c69ec15b1c72182c28e84311ce9337e66a8ab518d6006471c8fad1b86194479c4c7b831e032a353c1d719aa2ad436f806d0d6223cc384870d0e961ecc208851d11e631ec0ad86050d4e2ccc3214c7b91e6005c63d4cd58ebe37fa63dcd3d04552ad6291875d0e0d075e55a86dd13b21b7c4c28a1f142a233c4a681d70c8a1b145988edb098a2f8c11980ff1aae329458b874f0b4a2d340cc8103034a25ac5cb89c71eea0dbc220837f077a374a5cbc4251f0916163068f1f0f3219d414f8584966319145cb4ab583ae1b7436f86c50c8a248e3d887b515e61d3449e88bf13a225f465284c517c6)))) (q (q (ReplayFast.packedGroup 6 0x2f94302876f00da17142e685df19f10d2e5aa877105aa1d343d88b210aca00ec6448fd70bce0d2c548886b123a25b44c4898d129e32c420b8b37104620bc69f878f0fd71fac004850d0df21c0438b82ce90d70b540d4856500762f0c435891912ea1f940438b370fb2207c06f802f047521ae5e182d50aca35dc5da8df3041e22821a5cfd710d501ee06486c5069610d403d890d1292282c50989832082266c3d88fa7046e29d4590407b869610d40648fd70dd2135c3628a2b0b5601ec49e88bf140a26544be8df30e3e1c747f5844d13f630a40338a7310a6125a569c7b10d761ecc4a7846b109e125a554c863144501ee2d58fd709ae179c3a68aa91fd63a9c5488bc5167a298c29d82ad02f614bc426885310aa019c03d8e1695531d3449c88fd12f6264c3d88b211f4229d63b8856503522ed456c4a2b9fae28ac49e8901117e28144ca897d13c20da46f9820f0e3e1c747f5848d1cd60c4c18a8c2d148113c63118c291a5a1f843ee88250f920a0c2784a598eae3372515c74d1fae21ac3898feb1d4e2f1459e87e7077a1bec2d682750f1e0c841cc8987124710941d9486b8e9a22ec49c897b1326277c73585990f620c5455d866516aa2c842658b4c869703247eb86c50bce0d2c43589491416284c81a89c513062fec820899b16aa2c84602839108322f0c6f985651143253c34f8715104620bc23582cf0a1a297a435c6c501920d2c644886b127a240445f8a05137e26544be8fcd16ae106c6e08e2907aa083c19a81790f8e350c518486b81921d343d886451f7a1f2e5e28af114c51bc65aa8a0e8d4b39e41748b1e83af0dbc1b8895082231d344d540c982220324646811103ae286a1a8c0ef0b99075e08880c906a21b7c39b81d7209e1bc4352476190d62282352c6df130a1b1436e89d91406413c39b88cf129a0d4450a86850d4a1e8c3d587771a6a155428c86b116b2088419e8b91112a17343a780af13d219b462f848519291a9639b835118e22942088c111142e0d4406486a50e5a1ac410081110ec21f2c113821b044a3c34528851d2016265c4e08b2913591f2e1a880c90d4a1cb435881110ec21f2c80983fb114308a45288dba8f971f2c809886b85821cb41108d350a3a3c32352c0c910d622841bd83fb06821a941148a510f552286435811101f21d84064908f202e19147fd868511421c4455286a50c76100c1a381810c0e141437c48a1822221ac06487cb1a6a18e4629486b90d6044406488a10ec22b4c07c90172172104432289230e221e743018505141e1a1437c492386a2248c3d583ff1456097c3584a2b805a333c30249239a7a2942450c86b0ec2044480b8ffb0d0a1b8487780f90d8a2c02435c1110ec2404a3e5c7bf18e91d8606481d7154a18ec0aa81110e5a1a8e85c86450c09044606483510e6e075c08886a30de31ac4114822114a23c346dd851d1a691a8e064873703ae2c2436e86c521823fa43a68baf089f423c1a9c65113750446064873703ae1b7c1a8811103e626ac73289a682231cdc358844f0f4631d41608a50819304440648a1a85df04045cf40c98192044450b42438bbe28aa064c0c90222090c1138b1f077a0d445728a1884870bbc064824302220d4a1d2c10b00810d4e1a98a1906a234c43a583a51d6a1ac438487070452088445c851d00f21a8c0488d6101d641f2351c7af1f910e9638886a50e5e3adc80389c086a7405c85c841f083a03e43628941118625fc5078cb1164217445cf831914f5067634386ba8193090c08880c90dc2404a064c243022203244d68353033a28621a9c3530622265a0cec3510486044406486eb135a1b1420883a51ac2265c1c083110796381c5cc819d0e2218341b58eb50d62080410d825f06662fac1ae80cd021603fc2e68b7512b50e9620882470c8a1ebc37883a51c0e2e640ce87110c1a0d7c35886030c0a086c112851d0d462faa1d2c91d11c20e944c546f19d663ad43068b92874b198c1d246a382a601e21a9c9971432069e1e58e070e22069a177c243022226b2064c24302221d8480989ad06a60d7c07c87b30822105c4cb8a192172270418883cb1732381c322860d0e220d443018605027e0e9c13a86b10436097c132802d05de06cc06490e70a3e2faa1a9c351132e28640cece0714ea1c4452c411184860d4436e81110e4a06744ec83530d6208a41108f0d0a3a149403c88950d82054c07586a313d10d4e51089b30dbe1c941a8899d06220f2c3588a1f130a26741b48201065906761a8819d02221c94358822904860884786851d00f21b0429286dd0de208a439282211e1a147403c85250f961ecc3da874b0c8a1c2445c90cd01221814075819101960d4c1a147cb8822105c3928f0d0a3a01e455a85250e8e03ac0a9859301960d4c087834307f2324a3a3c08f11be02441bd90e68de3268443789a302a603ac351c4c50d46032a360c0f71b05067612186df033a43aa0cfc7d110c6067a0d3c3a10f6609d45df419d8486044439286dd0dbe0d4436281a70bce067446e8919130625cc4b683cb17320c446a183a50e961c2413a84bd074e1ebc6d1816f17c6201405c43a5898a1ecc58086c1083a107c34487ca833b06741d246a381fe398a25ec3cb06220e821d2c7b30822107c20b8bb5123a227c4c58989098a2c046a18bfd0d821a1c07f8233169a) (q (ReplayFast.packedGroup 6 0x1bb426b8ce1083628ac73c843b1e9614747b0c5910aa93d2e64a89871e773b347a38fae992b34d43d5443b8fca1f4c1b7860d14a219d45bc829f0876013406a820504b12efe03280c90dd2135c5df88bb127223f44ef8a0b13f23eec5e08e990f321ec4579867305621d6429c8bfc977f019464a898312ea19f43628f3b1232237444d8bbe9e7725d448c88dd1136166455d8e3716ae2fdc3da4c9580ca432403280c90dd2135c3628c9511e2279c45789dd18ea2f045688d0915e62ff279ccaf3197a1ed2771cd51197932563628065192a3b8a79bc9a71dcb32f46a6c62d1a993b8e33e8a9100762efe3d887590eae2efa64ac67d00ca032402c86e909ae1b14548803b1a12432464a89e713ba38dc63a8af30f6a106c51887e510ba2faa64ac4350f7a1ec464a874b00ee1ca428e85911d933f9c3c182db0e1532367a48c8d1471325621a867d00762a4437687b51d922b4464a4bbf977e1ed276dce7d1d9b0ed4646c3b302aa3232764c4351a1219f401d8a910dda2bcc3da8bf7192b33cc515899a97ef31d45d44065819201643748c5f192a01941c943539d5a1a72032c06506de2c241a9406580ca2fda672cb09136d2d9614f87229143104420b89a31e8e314a427c1cd1df219ec29a8f208493195c684867d007619545188833109e2a4439187c71e4229bc0e5849708d61aec35f87af0492110a032c72700ca029405080a3126a2c2433d89250c1a2d9422240658d8a342433e803b15221c9c26b8ce500c20194475820d0556363412c848d11423ad432a8657038e1f942cf87d3009a03442db866f0f1e02ec08e48a191d619f401d8a910f221bb45158ead114239e673c899099cb1c9c3288ce51d6b2c244dd4ce58d8a194433e803b15221e443768a2b1322339424a869b1d1f14fc5b64ce58ca239e45628ce49cf3104420b89a715de388e7a38a5099cb1b14684867d00762a446724d499a921ecc16582d504a537de10286990b7616d40bb8b38992b317c06486e909ae1b1464a889b11ba24644ba898312f2195432b862318ea3a645ab871f14621f946a58e230f8e21746fb4e378e3e389e1eb8796992b317c0648c950dd1388e32a86570c461f9464887991c2f21740b98d778b1219ea64acfdf1aee2b4463a86c51a1219f401d8a9109ae32544ee8dff8caa195c51887e50f8e217431485890f32360e0b9867a9aef0294050892d126a188c33d4d4b8caa195c51887c71a7b18a41ec87989a1308dc3ac8ef299e7104481a8e7d07662fe41da828d045a1d8c1a34ce58cca38345254cdd8a7e1a6a64acc750d8a2d5c568867d00762a44578c91515e1324e7a484251d1a0ecc646c28d00f131ee1ec8ee50f3131d638e8e271e4100ee01e803b0d7d245633e839d16ae2a443d78ef30d7600ec48a4c71923a0da46bb4c5f81923ef2629ca511c712f3e28e8554889b14f43ca407b87ba3b3202cc0c90dd21b1403d8059140a25f42268bcf18a618d45508f3b137e1dbc6708aef1355314e50987b10eb22bcc45f8901127a135c56889fb17822ff4613c6270e3a1e525fec0670f8e218c51885891bd219e25c4c6c509062e240364beb8f8e162431481cb0ced2f3e4be8a051fae2f3c58489bf19c226ac5f587b497df1f1c41f8d2314612fae1f884111d0a2ae40aa815d1fc2224615b8890979f2784509893d120222fc57987b50f621d64568839d17522efe5ba8e6b0b32069405d85d7010e2e7c424831708412ee674c862317823674792879897533b3c738444d80b211325c9cead11d522861b786570caa1ebc20c8cb111421fa4475820d05560ac43eb825911ee013248ac56512292bc656289158cca28c43f587c69143195c06a47eb8c5a382c3cc439d892a1c7434d405980f60324362874d114201643d883938ca225e202ec74d1f4e2c843b88565083206a4043881f047617440f8878e80b73a9c6308bc5167a2c845ab8771055a14ec0bd8db880b31d347eb805906de017458487b1124a0c7402d405d86be2fec02e8ef11291017618e8fd700b7179c5488b55073a2c8202cc74d063a179c7d387b115222c841c9879116120e7402d80590142017404f80a3124a352c2228baf04020ef41f189211c9e0d0442080cd06fe048c48a439d8ee2159411a82370e9a253c1ce8823175e17443f5878e87271dc45908a910e9a3e9c11a82370f620c741c9843515e20e760d48565046e00ec0438849084217441ce878e872719142f383930f9625221c9c565129e208c2e8878f07261fae3f5806504fe3422578c94914eb0dec778439d86320e745a6847314bd0e4e1c88393167a40d23f5c82f10461faa450c0c906971d347de87b080f703247eb86c500f61e441a5893d120222fc502899512fa37cc10783690e2201b434f88a10a7a27842468a2b137e1ee4523829f19e629444d583eb0f59291e1b4872310e221dc3f080df164a291c1984a2b841e0da434f848d1be614f42618a2b0eae2bc420d8a7495e30da43f288710e4601847918315038d29d6756872310e221dc3f287e11bd20f4c2204a2b841e0da434f848d098632c435d86bd0f621ecc2b281a9129e2d3469f8ce4914318d42e687ab019a2ee2435c0df07a60cd21a5c07b16120d2a26dcb210aca2d545e18b370ee206a416a8db9010e348426d434b8e9a01ec06486e90d8a1ec4322834b0c6a) (ReplayFast.packedGroup 6 0x1d7c2188cde80cb016450e80c91412260437486c513ca08bc03289af10c22b44579867d13fe0e744a28909118e3b8c3da486180b22eb2032c3e510c23b6c51c83b30a3a01940ad8293156a0062430cab5084e10a466f422f93862eb4117824999c226ba117cb951db601dc28e859116d21ef4764420d886210bc66f40c5946216240e2867680cb3a040ae88d480b30324374805900ca031410687110e4e1cac5e58a0b1822264c51b8e07137a32344d4420d818a0324374805900ca0e4c1068635192a3ad47ba420d819203144bd88fd127201942d580590dda1ba450589f90492264c0f98369135230a410687b116ca2bcc3da8759137a106c5188a3707aa2c543f988330c4e1c8410582f506c20cd447b8860841b0324062824900b201940f989a90dd20e4c3228a6d041a1d2c3d98411045e2a5e78f8e3894db0324062897b0492264c1b4805900ca07cc4d489f9141623f449c88bb0dd20e4c4de8a97146e2c5420c866f0c4e3bec6a54249818a032402c806513f2282c03688fd127222ec374839304923ef45e08af30f6a104476d89a91b3a183431385cd1dc629b480a829f04590e3e145901a84930324062805900ca01b4374824312f625841b989f9141623f449c88bb072626f463c89a91db6104454b87b4818b0324374805900ca0e4c124863515421c9c03687ab192a17142e685df19f20e3c6d886051baa006c062866b18b23a8c522c24506b9092606486e900b201941c98249148a1cac5e580c90dd230440f987110d8a19f46798c8d17122faa679c9871be625ba646c15507d22b72608cf1f0d8203dc7ff4a458d8a0324374805900ca0e4c124806d17d629144c18979182207cc4b78c719e6a10947664b658f6a10445b24c119232237444d84d7178231d45ab8af317fa0a7c3608078948b1b1406486e900b201941c9824900da29140f9839317d6135c63887b5082232345b290111a1219f401d8a9118212d961c98b64991b269c5b2cf351d992916362806d17d6135c7a4867d0dda1b14548803b1a122bcc3da8411191a29144a48a011362368c1bd8a6d1066226463e8201038201e45378cfd16c929163da8af318ea2b4452290c918232b4463a8af317822ff2522c411191a24d44d38cbd02ce0dec536807912160adc10e8a4511ad2fae26b8beb1136237448c898312f225c46088951048632243d8896d0eae1d641698c75083638dc602cc2914952fae33e85ab09ae33cc0f98c890f621d5c3ac8a9118e200ec5f589bb131227146148e291b822ff25f5c7b5082219f4376841b14621f943f9883310ba2fac50089b1133630146f98d8d1ede14f418a8ecd0e460ef403082f5006237fe47b80e297d731d456887c717d60f644c88799041e05e419a4cf389ae090c33e8a9100762bcc3da841119e63b6c63a8ad11bfe26ec4928ee3133d37fe67089a712422554608cb790f6218a431387570eb238dc5fe4bbf8c1a3c7c3cc828d1821092606486e900b2019412483938e5214742c884a90c661552124c05900ca1914124872b1e3e1a9c3b1867d17121732124c24907252b4e14f807894b331d471b8b571a950926036867d01921ba402c80650d8a2a4401d8d09049210d45698a590f5e32c435d8bbf0ca224d25dfc5650352021c42484210ba21e3c18c8b9e94b319f401d8a910f662efc0f9901118e2261c4d38ad11852195c52c4bbf8f661d2c684867d00762a443228da10c1a3c7c14f8fdf177e0294050867b12692efe56284d718ea1e645df865714621f9470b87c6977f269c1e787c70cca28c2569cf35041a1d2c5df87b2841b3cd432284e9041a38e4183828d1a4e40da106cf35041909263628d090cfa00ec54880c90dd2135c12489c5137624945688c751bfd092603680c90dd2016403286c515a60924774c7af1a1909261b7867d00762a443d98b930e963ba412481f320220b4c4c342498c8a16ac37684d70486368430682489dd3028405184429b43181475983510b9a4274806424986de342433e803b152236845008969109e09226d0cc751556352c4d34ad386de016406486c515a602840518c71088639f45dfc4111d992b4e1b786c51a1219f401d8a9101921ba402c80650b56135c54b84110f5e3b3473e8fdf15a231d45698d4b1b1a083c4c84a9780b2019432287b30e9613a454b8eb314aa38e4693888505a6236a54bce6d1e3d13a63228e7d041a3acc52a8e391a4e13a2106cf1f051a3684385406580ca032402c86e9177e1c9c0368e79041a2a5a75acf311dd105c630685b50ce614d475a8170952f1ed45848a969eeb07cc4d44a9788223cec830420d8e4e01b473c84d70d8a083454b89749b0b00546c24a9792f2246446e889b0cfa1ec45798759145618343108625192a2ff40f9829f12de2a5c03c420d8e4e01b4362820c9edf19f46f9836f065a0d846c683d30a7a336275ac75719cb156c35d41718c1a29442db86750ce60a7c0b8443b8ab619ca106ce79041a339467089a30f6a104479d420d9cf2135c21d90c90cfa1ec43ac803b041910ee33e87b10eb22a4401d90c9087539e6393851d0b2218e42aa420d95e62a4433e87271d6a28ac30686210c4a32545fe88eb041a0ac46c685b31cf23d2e3dc8f6e9cf3322419a8988945719d43398de90fca21742c484950a721a6a21dc7b508222bcc33e87270f22))) (q (q (ReplayFast.packedGroup 6 0x2d9c5f582af092626c44a4890d11961bb42f38a010caa195c1ac8c871eae33621acc78d0b3e204c0f381e91de61ebc3ac83a907421f7c0b68d5284cf3c7c35386030a3a1d8c2e641a781aa00fc48e864500b21b8c12386c504ce0d643068e5f1242237c07e8195034e19546a886230c4e23c449688af131a2d5c3f282139b821f620d3c9dd126a084c1888dc1122a069a1acc7990f2a0ac41ac4267807e0354322805904ce235c490c6050c06054c6fa48d78d8a1b8c18e891d048e194410940fd956a03f400b4213939a22dc4ee893511f2235c33e8c750926079458c8a710e3e084c409881711cb3d5c3f048e19342268c72f8b1111c21e62133c05901aa00fc48e86450c1a23943cc83bd1242147403c818f04ce3602490c60b018e421a133c2670685247600f8f6491cb035430687990d8a0164371831d0f2a23841e7871d05620ef447286550cae247410c8d8104323ee248ec0351096026c87648e5939a22dc4ee893511f2235c24987d903ca33ac2da48e18e3a26844d189a711462394490849314b216ec0bb8f2481fb1d7c851403f80da035437686450192016414f80fd117624e450589a913f219546a8803f11c2264c5cc8e070c4e37aa470c9a911fa24e445d8077053e238430686271b423b8c74d48e18446056201fc0c91352282c7dd803f1732264a07ec0fd1fbd0bee292848116d62fb207ec64501aa03f403680590dc60bec3028bdf02be031c2e6415f8c0a3acc182807300ee01b40af8cf3213a06d40d582170ed2101c232838d1b62173217dc0d5053e0164362860d05f60d663cc87950e3a0d6432a865704d22e641e7891d113e23848764269914609a21acc9a717322642134c98711ca248413442fb844618340accb9b163d03f606a86450192016437182fb1d660c14039807706b233cc3028603199e05642918f271886164c4a1904c807f0bec7598059060a01dc06486e3044600fc302860302b2148c7938c430b260a1c07e904c807f00fc46f835985160d6201fc2231736085c048803e99e7023c7804217842e0a2c1634a75919624344eb89e7133619f42498b670b6a08242cf859d0f9233ac04e88750fa616ec39180dd14e9323602584e49823124c5b6403f90de023c049803f00862aac1358387126d035632280c900b21b8c06a87110e562a5c6088beb1415304638887950c1a38e25f5c9d71d8e279a06ac0c901aa3ef25b2c51d1d01035602c86e30d8a03543228a97051a0d643228a970c020c141468077053e01bc5b2815d147e3aa430583e70a461ef42c9878308623c9a5b2c8d7110a00d404d884b11b6195432b8c7504d330a487640d58d8a0164371864516ca09a406a8e3891bf238c31188d681ab19f401d8a910c8a01bc46f829505262fac321851d0c16057444288e311ae221c42588db0caa195c5b38b571b82082406a4beb831e0554305852317d6236c0478fac97d728fc6eb801491bf237c5f5864291bf05540c883b884d31b1402c86e30c8a2d9403782691c7101be2928ab519aa01ba134c6c500b21b8c3228b6511be1db41328269182231e603a8faa982301e473e818f0691237e33e86c500b21b8c3228b6511be0e1c09483e518220a5463c851d15ee221c01f804320622d9a63cc3e51e0e01e2608cb69076614742088e9b0e15237e36280590dc619145b28c1105260a543de86c500b21b8c33e803b152219145b28c790a3a152c30587830eba237a63cc07918f205543054c798192148c3828593209930465b48beb8a3a1c3246fc15d02b6370c635884b14b2237a5b4ce9100f12d9617d83050c023acc52a828d00ee19f45b28b691a4e42bc3a58e0496d3235c44288db11c6390446f4b659e6a21840944a75809614e42724861858e3aa4100821716ce221a300c3ed060a0a3411182c680cb34d43d340598c02019439f8a510e4e1dbc02c8e3b1db1180602c860100b20194388898101922824374872b179621846088a7490c32874388886113c9165e73e859690c33a644ff46779612270a032c05900ca28443a688610f6116f652883071f3509266e686730f8e156c42f80c480cb01945848059175a270c12480c90dd20164032806d1cf216f479d81bd085e2ad466f45bd80b2019406486e900da39e42de8f3a80cb01640328601a01e03245048a1d14221c4c4c086c50c02270c33b8a75971a266233bca7514211806508874d175e26bc06486c507222824508874d143a2b4433e89451212198c3328fb5083228c44118601196209fa300c7130df5019602c806521d6180406486e90cee2d861c98c708c030324374805900ca260450489990cee01b44e188ff135e2d8462c86010cd606f40ad8c331b923c7c207818d0b9918063de85230eba163c300870b056a3f9a5b0c5bd147e29b43ae875f19be056c6e486a694db312c7bb88d48b7b10c42178cdf0a461d742de870a8cef01640328999143a0324504867d1302251448488c70dd2135c36289e5175a27fc311839d15a230a457987b100ce1f1c3ac8863146216246f4867689d33a045fc851d1e6908be20c8ba880cb0164064806d0dd201941c98243045e26bc5d684e89133019c3e38863113129163ab84cd0d752266518858916c113a667089c31e921ed4208837b18fa22641a181dd035a405404a8a44845f0e4c76d84110f6a0e4c76d84e90eba) (ReplayFast.packedGroup 6 0x251448488c70f6a2d3c578426184d20b9c01f80590dc603243d887b50e9610441a6815d147e372462c8f1f04c20ec40dd892b0bca17121a6cc4b14da23543958bcb0a4a3c7c6e5426985ce00fc06480590dc6179c13488bb127223f44e78a0b13f22f043da8af3199211f41a689a91b4632f440283cd0f2e1c44152806d17be2c5c5f189930f1a02e484f434d819209a4505803f00b21b8c4e782e713f21ed420887b10eb21d2c47e8939117611f46648af30b56091c2f383b114b2264c2c28b17137a165c3c683d506ca30ac51b426989c60d3417386ed007e016437186c511ae43243da84110d8a19f45c48bdf04d223b481a426995e619f401d8a910f6a31d44728af1130e37045f181a504d1235e3da84110cfa2a4401d88d711db13145f18ad501fe08cc01648e5934e29d44c848d78f6a40d4864860d08fa30f2455c98719c22622271ca5905ce00fc02c86c509c619f45c488850f621ed43a584111896236c0ae8a3f1b920ed462c8f1f04c216140dd8e2b081d221629282fb02aa18dc30444e394b20d34173803f0192016437182470d8a1ec43da874b08222efc1d885850f621d2c3da8411177e432462582d90b56179c33e8a9100762bcc63a84e31b82165a2c2c6e3061216142e285e5071a3cd422e812d0b99165e2cb84750fca1b060d28be28b2f2ce44dd44e38822138c0ae8ba317c6372428e80ff1c5601e22c2c7290a3a3c3c2aa870b075e1ddc86144e3807643244c888850b0a14946e582fa813f029404f84c509c50ec60368b6f1b962f2a1a6c03f00b21b8c4eb834d0dc6268449488ed115636fc57987b5139a354477186271b390d3602c86e313ae0b9c01f834d1316273463a8dc1185222ac49489cd11da2bcc3d8875917f90d3637186011e3e0d34394806d17bd0d3678f8edb16d201e41d886c10b2e01b2173c6ed007e032402c86e30d8a179c1a688c71212251450489d5143a279457982e71332124c33e8a71073a370403d82090fb21f7442a8ceb0a221e3c18a87c9097e11ea173ca1d13ca0b9c4f2867d135e1b14579839d1b7e251448488c70f6a3b8c4ff42e7943a1b1437189d50cfa2bcc2498a71073a1a6c1578711128a242446387b10f6a1d2c3ac8411175229b417389c2869b00fc06480590dc6091c362834d11ca2edc376867d11e2232c48689d713ce2fac4d8899b16ce0abc46b48f18dda25245798a2b11e224b445789a3131a29d618883cb18ea2e646df87b51b4632f4411817902de0ccc1048280945719f4579849316ce00a463a8b191b4e00ec3da871f16223b944c34949915623b449489a11392262c63a8dbf00f63ce2472c6e3176e1bb437182470d8a19f451588cb121a25244eb89e717d6266c2498b670422082453a853f0e4621c443b8ceb11c928ae33e86e30d8a31d45488b5700762bcc3da90c914562dac09489dd131a26dc5e08dc11ce12dae3da8af318ea19f42498b6716320abc5fb8b1117722642515ca2b13912ce61ea8365162a106c6c4808702ea3e02588c07b04121f64675878f150f0c942dc434d8dda00fc06480590dc629641a6890d1292282c4eb89e717d626c433e8af316ce0abc3da8da3106628046748722869b296401f80c900b20d3418e86e3117624e447e89cf13be26a467089f919d22ee21a6ca59063a00fc362867d069a2bcc63a8a9116ae00ec3da90c9150e27744d18af19b7e3b8a543c7b518ea19f458c871f17ee2ee479b434d8cfa296418e803f00b21b8c36289a1139224a447688ab069a2734555839d1771296602c8601007e1ec43da874b082231e476d48d387ca234a515c34d14562732521c493148524862dd85b501be2ce201fc03f17591806395860080b70a34754821711a900fe06480590dc6091c36285e7007e3f5c02d893911fa362c4e7891d1409016e01f80c91fae016437182470d8a179c02d890d1292284c4eb9041123b2d54590877105aa15944a784bf03521fa44178a87165e069e0f7823a80b7069c01f80c900b60162470c3ed212d016e7eb8b890dc61b144708921135636fc02d4915879a1e5a02dc6c5127a240445f89ab18ea2d5c02d86550cae354452548e18c8a248449e8901117e31d45ab88e11e3e1a9c52a86031a8a05540ad888b00f2145400b8301047a24744ca8dc11229247610c85cd01ea015475548e19242238448e49218c8a1d343e5491d853e24f448088bf132a31d45ab891580b6195432b8c0491c30fb41d4c223163d069e01f80c900b21b8c3628ff1007e03247eb80590dc61b141d488cb121a252450989d713ce2fac5aa8b210ee22d9c2498b370e2e069a1d4c8e10751016e4fd88b7126a016a470c8e10e2637bc58c892900b523861ce893d120222fc4e88b5716ce2c641578af08753278449688af00b5069e16a81e71b72253c69f8f5681ab088c7dc403f8c8a016437180c9007e1c443958bcb01aa0ea450589df1d3227e206ac03f17961cac38880d50c8a032402c86e3048e1b140d383a99e3e1a9c301818116de17320d3c167034e2fac3ca8e071cbd069e6f783a911c21e5c3ca83cd069a069c76389dc834f195432b86230c4e23c449690ec807f317c01f806d01aa1bb432280590dc6091c3628267034e232c48689d713ce26c433e8b6717d60abc1d4831d11af0c441048a750f1e33ac29f88710e450ea64f389d70cfa)) (q (ReplayFast.packedGroup 6 0x19f423e81b5019200fc2c38a2118ce1e5c0bd89c707ae28541c88a0d0cfa233c4a686c50c0614145018a630dfe1a74313875103d2346a0daca551d66225414a8bf9077206d40aa8bcb01f911f651089c7141a1b143068587155611f44d9458794421616633879488fb1834510847d0e222f2c0c78b150d3a29944ce447d80de161407e847d112a148c57b458582b61614353828d077116160ad83b5077206e414a88950196182c0c78a3488fb03f47b5889505263aa21acc28d00de349c754889485cb0b941da42e79dce1e8c56d8b7f03063e4a130c73f07fa1eb2051c0191b85016e678878e80b3006c07d403f80b62d7c064805b007e016405186450892191437186c506b20984550908e84c319147eb8261211e0b9c3d88ae70222394418887b517f62a4401d8af3127a27844768da284c33f5c3068a51053e09821acc6451fae1e4437186c51b5618d45508e3b0ede01b457787ab0b9a0ef479880cd0a560b9c8648bfb152200ec4df899506ca3e5c0178031062a1ed43d88af30836106449f8a311a8e3c82051c05b00b21b8c06486c501463fc20f3c3110412290c59d878e8147016c2c386c501920164371803f06b23f5c12385e70ed6079c3a6847d1542181483b8be50b9a1dbc0c0902f0f56333c75183bd00762d545fd8233123a0d7405080a3124a0d7c222447d8bce1d3401d858517f5079e3b5805b0b0e1b1406480590dc600fc0f38aa11fd1079e7eb824713c22d9c58c82af1b0e278445f893d0f22179c4fd847d03cd1dae02d80590dc627442728bfa8b0f00fc36280c900b21b8c02d835914aa161c302860317ca056c3b787690ef21eac1f98f31075e0eb46a2851517f6222c05e80168b0f1b1402c86e300b6139443987af208d161648e892d0926369a23ec6250c4233621accfd7048e179c306863914a218d414f85851fe209863c882470bce00ec0f390c917f61ed457989d113f627844d5847d1b45079e01d84e50b0e00ec2498b671b4e16d4130878d00762a444fd89ab03ce195432b831d06b116167eb83910b0a24e46c589cf140a27e43d98ab10d762fec32a82d5097e253c33bc823105e165e1678b2e8b0b2a4401d858521922fec4e889fb13c233a42498b67148616ec1008995019a3b422c2c03b09ca16142c3c9e1125a09822c2c03b1522124c5b38da70b7616d410080cd0f1a393c0f382618e9a24720f3c4930b7627ec4ca8a4301ba235404fc5870faa323202dc03f03ce027c130805a89c71c9c0368c951c6a1ddc5e742618b0a098202dc059013e079c01f805b04c326bc670867680b7016c629409f83ce00fc02c80c9013e09842c284e313511616393806d0b0a3ad403a8077179e1dac7d5458594a217ec27a42618b2e1c9c03682610f561e8c2e687770ed206345e7807905721c22130c6e311ae1b142cb872700da21843938261134633847a589b684c31c9c64a87b10e961bb485b87b10eb21d2c8648af30f6a19f401d8a910f2209842c9819514621fcc41988f10b0a43bc184903a91af165c393806d0f6a104479d88618a3a15543bb87a28b2f29442fd87b10e9623ea04fc1e7007e016437180c90b2e027c5db44e399c2218204fc6c50dc6165c47287b10e961ed4208809f1d661c9c37686050c0614742918c95213a138c130c5930f6a10443d887590e962bcc864867d00762a443c888d719c2368c3f9883311e2161413089b491e327344c887a911db124c46a48d793423c2c58c8b6706020abc81d88d6813f19f404f48e58cfa2a4401d809f2192294414f860d0dda1e443d887b515e61d6458490ef11ae33846d189bb136e11f63f9883308f9235e86489a71346267c6748dcd1ce1079e0f38fc691ab1e3c704869e80b70c14393806f07e6016a0f3c0c9007e01640f38fbc914304fc8294861961226f221fc3bf06ca10fa10bca510c72085a0f3c64503ce165e393806d0c6a181430187ab1d661e8c2e6851d0ed21d8c84e83f3205d079e36286e30b2e079a3d4c9a706222642272c6511399079e272904703cd165e37186c50c1a079c3288c1113b9139632286030a3a148c2c98727192a181409f8eb303ce19f404f803b15221bb43c8874b0f5e15a43ac909d09ca195c2cb849316ce2c646d382af0fbe1f445188cf50fee21e423e45978c0a04fc4d1898d0622414c3d487b9136d1616548867d16ce2c641578cf508f913964d389911b86414c180903b1375138e4508261136d11f633e803b1522124c5b38b190b6a16ec391859f1a7e018c2c38ef90412139408d80e083cf191433e809f0e4e1bb44e689c91342079c301851d192a262c188878f08fa1ebc2e886ba88fb0c44302813f0f52414c65941e7934218e452881e70f6610448778261952a0e0454641e7853e195c32a89290cfa00ec54887910eb21f445188879042e262c188878f0ba234fc56a81e7010a1a7c29e8722842f34d41d4409f8e4e01bc62983f3060a0a3410b88611d52238a01fc03f04c2403c36280c900b21b8c01f8261155a027c7f843b18b4a1e3a04fcfd7048e0b9c57984c517c603fc01c8c751aae2a44134809f16ae2c8456a87b5046610440d2835d005a021c518835f06fa26fc41687c71ca23f341ea834d82ea034a173cbfb13a109a638f869d055a1e5a130c03f0192016437186c504d228244ea8a1d13fe09844d7867d15e6) (ReplayFast.packedGroup 6 0x324506867d0d8a1ba44c281f309ae13245c48ad10b9a03dc1cc83931e9216121ccca0314423544467894d18ce285463187970f2a189c3ee88510a5e125c37f846f07321e3a2c2cbcb0ed913c62ef8e948993032401f81f31442283433e86c50c1a18dc78f830707ee2e245e28795142a1c4417d847d071e225223ec37b1215079e01f806f1366288404f80c9141a19f450f89e91406188c5cc879903ce2672222c0790567088c80341e7877a06d4371838703cd06d650189e90d8a3544506867d073a233c4a683cd0fb21e5448889851bee3fb424680bd062e16646fd40bd99d62d0c3e1406f807e027c0648a0d0cfa1b1405e899d00de06d47f186e30c0614144ec8a0d144228545e18c67072219f4467894d1406318c248869d04121f2c61486ff0ea2346a0daca55036a3acc79a88950e522d92037c03f1442027c064860d088a27a478f858507ce1cac146806f05651116306803f14422e6c306803f017a0e44510809f0192283433e86c514062e245e28a15080e109456e8bf9030a057417d8fd0880f28343628bc50cfa0e744ce8911119e25346e08a4313b21b8c4c28b8b041e123426184f0817b0e4401f8a21013e10d40648a0d0cfa233c4a686c5063a0f9405e8359036a319c50a8a030f2e1a741568c63178a14ec31483de86b319f4362860d0c6e3c7c5c48bc5142a22145e5828d05671e6c1dc40bd813e0f9418e8391007e288421a80c9141a19f4467894d0d8a27a405e81b518ce28541ce869d178a2cf4156862d07bd02f601f809f14420324506860d178a02f450a41e793b220845b340bd87ca10946498add17f2154c0ae806f1129027e01f80c9141a19f42038359017a15744d983bd143e0acc4ce90d90622345c1978985019a2e2479185cd1366271c4ce86c516521b8c4ec8911119e25344f48a03013e18840f342b3807e0324506867d080e0d6405e855d077a271c50f88cf129a1b1469a84010806280c39e8f1100da0acc30285cd06a2333c06680f5205e0ce444a896b032a3a8c0f28371039a0474222844105960d7411982ef15a90ace1ac84071a6a00fc0648a0d0cfa02f42ae873d00da1e8c3bb85550a0a14ac2718a1514060c744d983bd138e287c36289e908fa092650186c513d2283433e8911119e2534371898506de0acc7d082490c4a33d43ec87dd0fea19b47f6820519d616e43c78319067e038423d81cd0992110420a8a308cdb12342d6878f06320c5c3e1455d943e183431a863914a234d414f809e817b0d64203803f01921574203835907ea0fcc788803f14a2295444a8f310e7a01b41f880c90c0a243c3018be5075e0eb40ad86e90a2a1da43bc80bd1ed51576798873d07ea0fcc7888a5114aa22545b28a1f07e243644e3866d14050d662038359013a111e35387a6813b00fc4d98a03138e0324506867d143e1b14306863514a227a414f809f013a2cdc2ae82498d8a2444467894d09ae1b8c4c2836f1f42092438281cb078619ec22384408e0b1f643e387e510be07146bb409f94061b144f489b3138e2444467894d133a436482783bf062234b447f8b291a421b8c589888d0412276446a809f1241027650f829f13661e444e3809d0abb0ea4374409d94061b144f4860d141a19f448888cf129a135c371898506de027424a884f1fda16ec4b58201168d0276306809d1b9a072c1e1867b088215742098447882a28f204ec60d0fc221dc391809d0d3a1234100833f015e111a1acc407007e280c4e38a1f01920d6406a817d21b219b458786a78ede1eaa336c99d0d8a283450a8bc3119e25344f48b37018a18943ee828f0dc611f64ec84930cd90a3e4ce8a0d1222233c4c28ff7041e12342d98b2506620c543e440c5942a1b145068b37133a2f0c33e8911119e2534062417d95de1dbc71d40d5807e28544e380c9141a19f450f8911119e2534362860d0c6a18e4528863b13d20a7c5018b3701aa267486c80c59a5a3e744ec86e3130a3fdc1078fa1091a092443587c7038e217c32980c481ab1b1401f89e90192283459b829f07221e4418e847d01aa0ed41dc8411056e39fc1af8441039a0dfc4b540d5807e0324506839113d20a7c50f86c5166e0c7423e867d027e05740be80d50dd105f618e86c5053e0e4448888cf129a135c371898506de3e8412486a7039605f422080cd08220a3a353c7d90f8e2fbc3f2885f03520312124c74f0d761594124447d919e2534705883e86b31c9c0da8a5106b21da43d24407807e03245068a1f144211f41de8b3d142a1a9c174876b080e1e643cb860d0e223acc301806d1b4217341a8874b0e0a0cf444a8fa903fd1a9e51083bd167a28543538a970e5601bc4308e3114411e6e2ff815d214e2252353ca21077a27a435388d70e2231043cd48d794420ef459e8a151d66218652a8895052a03f40ad843107751a9e7198a2088fb00fc51089c70192283433e8a1f119e253423e86a713660f1475b8b3d0e22319c38e871f0ed616ac302813f140635443ec87dd0f8e20643fa88290eda267486c8d1706220cbc06c8d7305011db6301851d0c0a3acc0368da10eda1c142e683510ec6406c44a476b819200fc5068a21138e26cc75b871f0e3a0f1459e88cf129a27a476787d910aa27a433e8911119e1b142f38cbf1cd629f418c83170a221f0c24684cb08f51a9e064803f141a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d42e68cf9031a3f743028dd50c1229cc522866b0e0637c44d68ca31f92169447741b58e22259434e821106d6241446189411476059c3c889e303fe12544468391149e1f846d987a710821efc21a83e080bb18d452887351fae091c02e4171807e05c486f405d932e03e402e89e3086a2504461890512ca283c1b584db0f6105c603680c9007e1b940da828f0a3a05c45e7428f807e03140da90c683ff25044618905132e25944fe89e3135a0dac06e83110f1e016c197859d0b3e082410883c90f9222343ee86210b7506d60628a510c7218d4306867d020a0364064803f0dce1b140da8a950606265c4f18d2d03fd099e4c3836b12a907fe4a08905132e25944f1836b01ba2c6c3c6805b0b76080444682c7165a0a344d641b5818a18d406c803f0d8a1efc0ff86391e621e92082c03f142e00fc06486e70dca031406c81b521be041454a80690c721474036855502e3163483d41059a6227f44cb89051186250433e84d70d8a1d5c3ac82670bbe278c7ee900102e2321c26387ab0e2228ec34e8f2102ce084444687c7020a28c2133c7590eae27f41c6805104ce1eac51d81db027a04ec07980ff098e278a133c9051282135c306863513c6099c07f84c684cf04e409d80cd038216ec33a867b092a195c51e41b5807e285c01f81b501923f5c37382470d8a0172126c5df0b8909263c685b6836b00fc50b8249036a0364062803f0d8a19f45c487bf0f4628ec527818d0b9a07fa125c6451ac109260da80c5007e08f63df87a683ff27044cb81ff077e26b210bca3b0f5506d606c80c5007e1b1431a8a51036a0ef41f981ff9282230c48289c1132e278c4d6867d06ca105c188805b0f1e082469f8ec1087d06d601f80c50f7e18ec64d417d8aee1d9206cc0c501b20fec064803f0dce0e1c362817d0f561c447768a6e82fb18e41598a5081b30314064803f0dce1efc06c82170f4e0fc4879405d81f2250448289c1141e01743d840d99e1238d206ac22300f1031601f8a1b007e0324503803f0192285c37284d70d8a25044618905143227f47ee867d18ea2f041348a4516ae2ff204fc23d1ef5027614a81fe80df061c0c48342807f027c584803f013a1b8c4ec809f00de191450f80c50c6a111c1de80d50ede01b406c899d21b23e5c0afc78d162d036604f80c50c6a111c06a876f00da02743718bde81ab18d417340c5807e027437189d9166201ba04ec09f161200fc0648a1f00de027c3748a0309ae26143228a0d0cfa24444a686c5138e0dbc5c4809d0b5618d42e684470b8a03341de85df12d6073446488f719fa19e4091811d034a0b2c126824b0d3e1af4539855f199a125a04ec0c9007e283433e8a1f130a271c362809f0dd22e244f480c51366413c47f809d09c6111c50a83bd1a6a2cdc124873d0b2214142aa409d813e032401f8a0d0cfa157404e40c5807e271c0648a1f00de027c3748a03130a0dbc362864513d23734506867d17121e4448888cf129a03544ce8b8b041e37cc29e848d018a1bb406c8a4708222e4a062ca1f141a261433e899d1be61b145c5853d06de233c4a68a15018a2f0c14787dc81b339e479d40d5813e01bc1f8817d14a217ec06a873f09e9027e0378645019200fc506867d143e2444467894d0d8a179c510809f0dc627645018b8901b2057c4f481b513662f042c2899d062237043c7847510062d645f18ca50b4a02e43e181ef213d06d6506867d13b219145ac8be3046603fc1c0842506b9057e311849316ce1e642dd8201077a03341958fa31339036601f809f0dc627640648a0d0d8a288433e8a1f14062d3c5c4824700de1914467894d138e057c2d581b513662f041e28aab1d6e183438f87dd0f8e1fd44148bdf133a436418880d90f1e090e19781e7816e038a0dac6c5007e0324506806f0c8a027c37189d9143e280c510867d138e2e2448888cf129a06d44ce90d907aa37045ac8b17194a396c2d2904a836b1b1450686450dc62764510867d169e271c0af8bdf0c1a3c7c300858682bf280c51088cf129a27a43118dcd09262c545bc8dd90fba3d542dd87f501fb167c070409f807e288403780c9141a19f436286e9130a135c07e89b3013e07cc0af85ab09922e24568847d0b9a0e6407b839317960bec7a4807918620c1c1c7415f940626cc4f48623036a1e6207ec0c90dd2135c01f8985144201bc3228a0d0cfa287c467894d0d8a027c50180fd0b56057c4ce820f06d237cc38e871f0d3e29cc6168c1282bf280c21a83910c8a283433e88cf129a1b1418e83e518660d645c48ad106a219ac2ba857d02be319c5e087970f2a189c1ef415f910a299c44a40fd872201bc064803f141a19f450f86c513d2188c5c48bc5142a03f44ce8369080d03f61f28c3302be05540ae8bcb05f603f444a415f87ca2b7204fc0c90dd2135c01f8985144201bc3228a0d0cfa287c467894d0d8a271c1b78b8915a2280c0af809f12d6090c2ef899d07aa083c19a80cd162a18342e3409f96f207343138629013e19e20afc6450cfa233c4a689e9073a188c6e68673013f1f1c42f85890abe3392037c09f1612032401f8a0d0cfa288403789b303ce14bc5c4866d133a381c5cc871118ce18341338e9f02bd19b6064803f141a19f429786e31712079c04f858597be0e1c78f83f7212d14be01f81e70b5601bc4d98a21013e) (q (ReplayFast.packedGroup 6 0x144184858f04e2218428081f9099e010a536c6e30bab116c4fe8c1906aa276c2ea803289f70494028838d027203d40668a6d190215e42b786e306b613ea60cc3550cea306c4f34a6d824a09340ec866a813f086404f8016888b01441c681250272039c07a8457024e22a412681d9088a133c492c94300311116028838d024a04e407380f508ae049c45483fb088a127427f84fb0dc61634492854b0f55247e2a9864088af0e34078840983b630ea1adc48321090496092803f0dc603fc22d43558b32115c2db412784320fec7dc4125821a049c1c68051024a10241aa8c99099e042c1ad4355871a01445364125824e0e3402880e701e2049448f90c506aa13fc2678c9914db0bfc536491f803e0d6a1aad0c5093a3d2403c830306a923ee2c684fc88b727c46d789fc824f177c09380ff08b61b8c084445b93c616647ee85d888af306c30789f486ab09c41aa845c8847026404a82ff04e2247c22e4409871a014461d850109fe076c2a48f49084601e21adc04104ef086411f826e82130e340288343068a0b9c10c835b04e20c2417f845704ee04cc0848c99021601042678f8e821303fc08480411f1e12ec73189e286b70e34028840906b604ca204c38d068a096c10c834307f20fdc1f282e71536371c02881d908b60d6c47d8241127602b42c6840909fa15ec5268c192089102624184090aa23c343c38a251d2d30c61b58315019e0cc2038cb6d006619cc2418070948302d40bb8a40985b3414358822904423c342a28078985709fc37f44db93d2136c506472b8e56313c3bf4c1d84521ab2609c1490501304638c871b0fb9222e00c8015002e222a602c97106e6255a082c1d90209164e36e85928e771cec3c043c7829207a41d342798f861f243ec880704f20f1c5fec149074d2fde15b829897df089c1c5834097d7133432788cc97cb03347274bcf892616e25c5ca171716281a5dfca17140e1b4c4e94bbd94d2089403c4bb980722e925dbc6230b322f045b188cd16ea35a433986750ab6066408a8b0c83ff1b1c0ff4ba98d9a27323a2c7a70e8a1e8a5d1c9dd16fa27325ccc38500a20c025c9c05109a92e2e36a897e97132b5c5054b7f8dc23d02126c38d1889065e12681968a77088435845358a7614d43394b71942619fc5054a97961e2a5a5b5c2291a0d065e0cb860496d334544fc4b678d4e1e3a5b2c68712412d6686b83a696971b344e94b47860a088c1394b438b022dc259dc37112c92206440875a96731b1c36689ce966b2a9403c87ab05821ab23a2c7451af92cce0ec8bbc96632844504871314392c9636986d512e50fb676883ed056e0ee2588c1cd12c11c3e5b7870e929325241dd4b0f851a1cac3844b0993be28347de88cc95ef0b6c1d94adf9d62283a15fc30b056a0afc1d94ab79cea1812556c28d1a0a1c32548cde90881240645f8901127a292a53ac8bb11fa24e45254301860229b6120827085cb0b941dc4a678e262652532c7990f2e298e0da87131f75165628084ff0a92165252dcb55137d29663d585551e61295625286aa948f148c3044a438e722fc251fc073045229a251ec59109f928d673e8e7f068608a4078807894571cb4599806d8d6201b435649499b920a620cec4cb033925160e48674927f1ed43d884110e96312a496c78f1736161a495ceb71f621e52443c0150032005c44349299a5a0312492c54d0b2924862d1878e923b0c0c112886092271054829490f8b222b7a486c0df0c4a16da3edc0df0b6d1dde3bb89ae85d71e2417547558eaa1f6a47dc05111f523de0de88f69217166c7a643ef87de3a3226ccf9509b1071e36581c691ff32746ce48f58ad223d244ccc9d113123ee2ef8912902700a440948f7812a3e2a478c6c716ad23be3658d088e8f024c3a348ed8d0a3e8209bcf73026d23ae3078d0a91cb0d9472142038d12080a46bc15521992356188909e91630da4592445388a622c2130c7b904c123461bd8a9a912b0264782488d8b863a0a442c47f11a121ae1628e7290c30e3460e4841882a348a410c72d0d591f2e32987b7838a19d23cdc4190eb21eda3bbc9c30edf287c3b6cbad19c11dae05982808ecb1cb4355859d8b3a1ab2038c4bb00e11c163c385710b251b9e1138b1e8d4f16945a5466d844239ea2fdc54f0d55171e2658ac88b3f08041a4459da0ba07867cc88b90e19064e0c981af03c113e625d858109f103ee063818101f5161e3c68a5b068516162a9854b0f0d15761fc8f068a5f278426389fa89c7025c81f44db89262762159c015056513261008b3488fb0d041008a7088eb07e402144659ca22672223c9d10e9a2762203cd8b14190f864f0874d13d1032606f80c8879315dc2944399956e1eaa1c9c9fb039a258a1c7c2271cad0d6620083a886a3060c03c432b8a76337217dc2251a0d0bae34386890f8a2e7c6c785d6837306bc0dc813a85cf0e1c82142c780323d8a159c017003221f2147c71711d507fe5e28c61167a1c4c753802b0a760ef40bd82ad07661f6413a88550df6386437f41b585fa284a0b8c9a120062c5a082c38d08c9017629282ea807f00fc02e8a1a8193035c446405d819200fc503803f00ba285a06cc78d1a3d031633e8a6f111a1a6a02ec03f21be00fc06486e7018a036408281710e2228ec4cb867d0d8a01744a088c3120a1a741048b891e42) (ReplayFast.packedGroup 6 0xd60d48391086a006400b8015109600d421088490cc6021a129ccdf11be36143678f6b196210441298851002e006400a82b311c610d404d8035193202b447782370d7a1e243438747172e1f246a08dcf0536035c69682570b7218ac024849884a7005c00c80150566238c66f88df1b0a1b3c7b584351096026c64c80ad09c235041b4807b188a0e442e8886d0f6206a4422823705961af41298789172e082c6e787dd0c562c6a422c845084121b67b580170032005415988e30ba2212c01a87570eb21ebc3f481a516e913867b58435002e006400a884b006a138400c8017002a10443a345d19ed6006400b8015109600d4270c7b30f6a2b143ac86650fd10ace2e88cdf11be36143678f6b086a006400b80151096026c01a8c99015a2ffc6a18c4d084a2e5c3a38dcf1a823af4627878f0cfa0acc61d88871dbe1314024886d09c200fc6604c4f8f160c4c18a87c9169a1fa43ac86bc989b3dac622843516932d240514c458032005400b886f11be310676e8d8497ff17447b584cb0bae2d8632880a28ba316942d18f6b0ba22bcc3da82c70822337c46f8d8517fe222c3c484350032005c00a884b01361d1c6a085a118822ed4436888716c221ba2e8ccdf11be36143678f6b0032005c00a884b013619943c48d430ba243c2620c6cf098a2f8c35f81a516992ffe7b588df1b0a337c3678bfb0ba22c82128c72d04a1237e46f8f6a97e3168432d8c8f0bae11cc28748df8146310449b865121422d6c46f8019002e00544258035193202b43da8411083610641ae83850cd6373c7328d43039a222c3f28cfd0cf23d1c42e858918a60bcc64b48df98d6237c3d78abe91bf1d2c49b8019002e0054425809b006a42843da841b17fe35043358b150eaa2fc446f4c4387e21b9a620c0a31ed6006400b80151dea4342586c479161a19d261dc093011e024401084ad0dba24c44458e6501450cde00c8015002e325c64c80ad1c221ec4208874b06ba30ec16387250e0e221429389310d6201d436f816104560cdc1da419b992e16847b5864b07221bb400a80170032212c01a8bb10336184455d8e110ef600cc16c81a5146220bc33e84cb0f1e143c05d8c8e83373dac0518c9717622a7c16c864b002a005c00c884b006a11e433a819b146220143bd85a1194217ca61fc073051a3c4a61ec7b9187d30ee3988e6c9833168c345878e97ff326400c8017015a00545a48abf0822105c1ae886f06fe373c3358651171e2d6c3a68b7911c61d2c5f8c2c711162a5c6264b498032005c00a8ef50e8d2d1e4f4862314412cce06d85b6961303dc7164a9d8a9e0d1c6c085c30c8129b643581910d62153c23f8f8900f1242e36a8ea6849b0e1c47041bb8b3639343ca85b5056205dc29e87d90f9e019c3fb885310f2242c53680e1064606ec126878e94db002405a8ec29217166c2da853d0926121439081bb01c202d4059878f0de6242a0ddc5b50a7a34b40dd87c2928b0024059890b1b2a24962b0850e87270e4c4df48fb8b322772346cc67144117564f689f50e2627ba27fc9d70926282a279c59917fd139e6e48c6f076906260c481ab03bd132679883b4893b425c03c4475845201e222bc2010669111630a89448607281c4a0890513e239a44fe42ff983627d4500860f13cd09366f3868b0e4106ee6de83130e421a343c7412d90d63d0a093c4a90b9d049626485b8813f06ec335404580f22a945f840438baa027c2ef812500860fec02284f309d6049c1d48078824f0e3454d894301ce049c454812d07f60e347f0826508ba10b454e8018808b010c1fd85d5013e177c092838d00a2011418182ff00f209340738127115204245a4825b084710b41ae424d871a2a6a022c04311a21754430822300f20e34028827100860fec04f80e7025a11d421184ff0211010e092838d0086033460581c1013e177c02286e3007e27f412689e713ea183c447424d983619d432389f08213127400c84cf11f5011602180cd0211010e1c68595024a01441c68045038204cc073809f0bbe093425d84570baa0e3418486e317d2010c430801f08e90936022809f0bbe0e342738233049a0c245f4424d93c627f42cc85b70cde2332022c09f0bbe0e3422284bb008a0e3c126830917d208cc273c4e713ca28744ff84fb8c462d8a273c4fb0d8e2c22126c9e313fa16642db88cd0c463f7a022c09f088a139c27584bb071a0144073812d049a289c4928219067a0114267801909fe09c418487bb085a118227fc25b09fd24962ef838d00a209bc43082330612289427dcad51611111604f8925025a039c2ea85df071a014422284fb04e221840fc833d00861eec5a94925813e177c22281088bab04941c680f103b6302a2cac6e11b8d13fe2168b3289f70c2422bc9e30b3231242db44458dc600fc2ea424d824a01441c6813305fe108c19e886080870e340288b4700f20e3402883090b222fa427e849d0085027e092838d00a204e422b824d019a03d40e0844509f6027c2ca803f09fd165653684ff89aa13fc2ca8549168e01e204fc125049a01441c6813901ce13ec0ec809f124a011227dc4fb00a2115c60c803f18760c0c03c858d0a2a41542814c3b824a01441c68139007e039c22b827110c207e40218223099e3e3c03c4c19888a049412681c100a20e3409c80e701ea033453685d5071a))) (q (ReplayFast.packedGroup 6 0x9d44cb802114360fec1a08201153603343c589fd0122278c124860f13e21eac38882b50d3a281c6dd8aa503021a8a15aca25142e089c5f3409184ea265c1fd8021153603dc15a809088d3192c85c42b58f562a94512409184ea265c1fd8a9b01ee00841a082010f161eac3888aa50121008613a899707f60d041008a9b0f22285c3c6878b120a230c30682b5135a0c6418b89fd09ee18f45ee8635212e03bc80a829f045227c44bf8021140e11a436a87c914361a7434f88750c9614f46d6872289ef278c13a8997153618340668248856b27f450d84250c1a1e347098a39056e04fc52889f10c9617ca13ac311135a0fac21288671c2604fc4fe8a1b04ea183427b82b508ba07047ee867489ef18345288bdd13e2278c3258d9484eb0c444d68a1b13fa219c09f84251c260fac18a83130f1a241446187ab04ea1bb43998a3b18e22fe4149814d02a227c404780150c9611a42ab87c910b213a62fc880f0a1d09d6388827501f22b7a22dc7890f2a16b434d430399fa288a038ca990bbe278c27480ff176e40041c180710086265c50d8fdd119a2fec5078303135a0fac4338c0d181607040ed86750c1a085a181ccc5194501c61c18a990bbe278c27480ff176e01c422d830289d3131c50d43038606286c7ee8bfb1dea283c1ae8a3b14910c0e4f18a1b1fba2fec1818a0f14763bd41ae84e903f22ba4809445b80e20e0c5db8a990bbe278c60485df13c600fc27b89f108b6191c30780ff16c619d40668dec80e30e0c5db8a990bbe278c0ed884b188a01c44f8845b09ee183c07f8ec516c501c60b38c4d12fe2edc54c85df13c6285c0898941120a230c4cb8c4506d227c422d86470c1e23ac038803316da34b433a8537008e156c5398d5f0332096412a82c9174931364bf86cf142d3116809815510cd302655280450d5601dc2418b6d0c1a402a5f3c6cf12fd2ede54c85df1432278c21a8b4594363f7457bc337176d2bb60b9817b0ce92a664e98cb9022625044828a1b1fba2c5c2ee85a515e63f2419b81a51749293e07a8b449487189c3ca496d92320fcc5278bdd0f4524663d3863f1935237667689e2915b03d46f2474397ce280a233c1cb0cf106be233845f035e22b22dec18d05820cf4202456f9e5a2f743a18e60872b142479542e39532119a130c07700e6190413040cb8196023a0ffc1850769043e4d9831113390106087804083fb1b74521410b821607cc4b7410b821625dc4bc8c89084a191c2d081fd1c26260c30987990be60ef409f83b683fb0d7c6448425021625dc171839503fa07fa1cacc89084a042c1af839485c70b8c0ff439592ee09140ffc35d01fe1dec4c2410b92da0dac4a88c8906be07cc4b7842503fe006c0858aed06ba0b8c12241ff92f2261464481f312de109432885e712fe16f41ca8add02aa07fc57b897d17f626120ffc42512322b6c5e58aeb130625f44bd867f03fd0e562de8979191207cc4b783bd1e6a0fac4c188dd0f2e1c441ca851d0a8625f4389897b007e1aaa1cac7110c0618241ca866b0ade15f41d785550e1612bc5cdc97d0e2625ea46ece6712e916f664481f312de25fc30685bd13062e6c644896d03e625bc4bf85bd130626144bc88dd181218cc78a8974981332240f9896f084a2b740aa897f0c1a25e44c2835f0ca201e4183845d038219d22a3c55310d6151a2dec7b90b792bde5fc805d1fa10c3622e8c0915ee0c32620c6890f1e07c435f491f8f4e247c3d24c3b8ca22672616c0f11ae12a76078837f0685028e54e87aa801f028c3968e3514fe003c0c88c2c81d703ac0474bff8e8630725bfc47506810b7e230846705be0c325b0ca5d0a9e09425a4c3851ef12ade3ae875f0029122e3e2848b0f8d25c638485770e1924de1ea8ebe91c7153c2e548df885e38fa219c097013210ca46dca7b141d151e1da8547030a01e2076c0ed011d235e03781dc91630a541dc48a98eb210743d9488b8d0e334a443c4ad16fd21f635686ab045212bc03c486f8f2a2882436cdef117510a62148014909703c44684849943e1dec4f940918d3a281a047c08f0121024e1c38c7d1e921272048c09301220052422c4db1fa915062a08706829f053c30447638c3227a23a3c2b506191bce36789708d871cdc58246bd8412001c017832d02ee32b22e8c37d11c22f7457744e18f8a34fc23585b888431bcc2f843378f620b643da42ef8dc22b82165c65b0bad0b1e39687a30d56153c36142b38aa2171212bc5c50b9215443b1419b96c6276a051c3f10f4a1e9c53f8aa50e8606146c0822106ad026e3258ce0806b18ac00cc7190f29005e198832d02ee0ac470d40159ed62d8484a8019002a005c04d8035126e3dac20b886f0e9a1ebc4458257066e21f40cd80a284af006400a80170136104401a89371ed6105c437874d11161d2c1638b0f17a23eac03a88d70cd62ada129c5350b69026e1298f6a806b00d400b8019002a026c46d825710de0fac61e8020806b006400a801704ae21bc66f88df1b0a1b3c7b5888b0e9a23b43d880350ee1095e46f80150032005c04d88db1152310204dc4351ed6026c5a48c4481373dac04d8253957e028a04dc0170032005415988e319be237c6c28f6b086a212c04d8c99015a104412987b10eb21d1c5cb8d411b9e0a6c06e88b116ea166424d82ef1199094e7b587af04a6) (q (ReplayFast.packedGroup 6 0x2dc08b82a51b4a0e9c0d085ef0292201c3fa80e302260dac4f289f3007e35b457085e4822f02dc2d781790c1a14fc06680270f9e1fdc071811306d602a44f240cf86220f2c199879902f2381c29f80271792028406785af016e07d4071836b022e242450f8a091b82084c1d18cbd08e2179c424447184623622109c7cf1012183409f85ef029227cc0ca86051baa19aa0fac3cb0f32381c29f80a106221fc43fb88030f9e37041528da5141a0e9c20f85ef0291033e18883cb06661e640bc8e070a7e009c5e480a10f1e07d41b580cf121228246f3821283eb0c443c78e0700761bb41e583330f3205e429f8027014211c447e8a0d1bd60a946d283a701661a2434387cd001a20243fb882503ea3934071447187961e640bc8e070a7e009c05083111b8236f43e787e110121fdc41285c3050218642384b6787962f2450b836b12ca0c4419987910f3218340668c490b92177c54c447180f60f2c3cc8e07062216bc06b878f0292068423841f5883a107c0fa8bfc88e312f457d847103e924d61e587990c3e381c29f80a1062224d45b342a1854212f25b3c1ed0f1d28ce48488c71465253636f8309070209ca49ac5ef19c607a446a41ed855e3da40f6447181020522052c1ed120a2d9a050c94d126a028405286510cf107b634981ec88df11bc238481b8d9e2612191c323049119b6200881a8c9b19343364b0b8d0639ba163c72d14fe0b1c69987a314da1b845854b098f9e1f7440487c908da38920a7c191031a053c29280ca82e705cc0bb812295db007c2934ae98e32317a56fc2c1031a01e245cc4ab0a0513e65b684830ce613e4466488590421cb40f086ab110a12ac25080991172149a3cec0f50f39149e384870d0aee149a565c3b3086210bc00a4aaf820604045194125824a1a7a548c9b90c262712533c48d0d3d295e07580ca927b24f417286050c1215d400a493d82b6295a49cc3db174e3712480c41919f522b633087e51c5e365a444ccf909cd1e761a28229155e0d0a3b5c651138d170e07180070ed50e661cc840197ba10042e1439987322a9407b84031c590e66444879d073122262e6879d895e32522e1cbdd04520d1c5ee82290c7e2a942e186b0814715bc4448bdd0c6a1e7411480a30d6122265778b09154902ae03b87410155197630f87dc88a30bb4228403b8f2200ec34645d98b42197408185d8837718640dd4291871622b201dcae900760a4475c8bb704623bfc69e89008d8318a43cc42d78d7e0b5c35d467788362a420e4c37f1ba500ee3c88b31007619dc2b481c9174a2b7c3c88ae917c22edc346840711e2195c4808629185235443cc8a67189e05dc4818d2b181119de7eb8adf16722c045f0403b95be2ce43c88be11fae1a3454d8adf16721e445748be117821a3433b8fd7007622246228adf17c2175636087b483933f5c56f8b390f222ba45f0803b111224e4576868d03922f043da86c11889072656f8b390f222ba45f089390d1a23c43898aed127a3f5c01d843511123174388864b0cae1754622803f0c5207246a887990cf605dc2c08c630e961e041848b9b14c62b2a631c03b15b21eca576cfd70f222a6c346493995be2ce43c88ae917c21a3433bca050e3624e47eb8889176e2a6c6c58b5516422fec3b88bb105aa12fc6dc894f1aa219da09cc0e902712b7e3c8868d09ae2ba47eb8889176e2b7c5768bc1148a0cdc5ad8c9d1202362c6f4871f1aca19e2576c7910d1a2b7c36384488737191c3098799056216842ec8aed0cea343c3c785f3033202ec3ec839b1f0d317e38d8bfb0ee236e45904c53877a3872627c9ab0e2626a25dbc71d0e3228122b9c5790ae6180a3b3c77f0ae21d9a574cc4f13f124065748a050e3e2402574c71b0e2629d256fc651189e3ef2531cadf15d22cc45db835f1d0e298a627c71313f5298e3468a63149e374c10083bd01ea3f5c3cc860d09e217347f88c4d89061a7a531cfd718121664531892c988b1c4c38f893d125530363328ed4976f2ba45cd8bb714cd30264f0871313bd2f864e88713139d2ede1b48b30885710ac216801495d31a345098e6514010b2e2d082cb1441299e533899295bf2ba45cd8adf174b258c389896095d3260c4b48adf86e62cc2497c6730cea14e449740c38f6a0cdc3f281a10185093e05b824e95371d5c54546618cc2106c3da4a7396c616d46968dde949706943da412d923204b471a405b8412016c6de4a4186562e1a516c635218d25162b482cd0fc9020e2cd85f30be225140a380830a1d25063168b32926f18ac226c44d16d900d676780350fb208bc71787b2925731d44788a4a91eb106c5f048eb839a2b3a43ac6571bd219d2425c6571d5d06ee0dd8e4a901f0da436a8d130d3e3edc66c82b11bb51ede18a80d70661016e3c4878d00b5122e5b9869d0d360824245414b8082052c06546a39a4223d229bc7910a6d0d562d5835482cb009c52040ef86c624da047c0ef011d05460a8808e8297052c047415782ae023a072c0e5011d03a6074808e81cf039c047415d82ba023a063c0c7011d02be057808e803b00740b24161803a058200dc01b02c119b630787b6891f166c30b848e8b5b0144516455b940227140e689688a6f397c75b892b136d13de5a38a0282a7054c04744638cda03ac1a142b58316118a13ac72d1a2102462cc8aba8043) (ReplayFast.packedGroup 6 0x352a0cfc0a10072067a0a0c03901420502169c0a100720b4a4a7c039014238ba49ac0a11e4920fe050883e9243028401c8f1a922300e478a4909814200e473449058072028464748ff8072338a47ec0a10072378219fc03901420cfa0e3c0a10072071a47cc0a1129d23a60508b9e91b302846dc48d5807234fa42bc03919d521260508cf4902f00e45b946a3814200e435148158072028469747e9814200e469c47e5807202846d147e1807202845ae47df814200e465e47dd814236223ecc039014232423e8c03911fd1f3e01c80a11b1d1f3601c87cc8f8b00e43e247c980721f223e1c0390f851f1e01c80a114611dae01c80a10fd11d8605080390fc91d5601c80a10fa11d1e01c80a10fbd021e01c80a1010d1bd605087ce8da302843f040678142019a35ac0a10fb91a4e05087c68cbb02843ec45c381422d322d7c0a100721d522cac76b1375151e05080391a86196c5618bfb066e19843e8885b119a19f432d86190d6a132c1ce850f0be114de3688b00897b14dc3ca431b80720c6a238cb2519ae25ea1e5c8cd13450f1e073834287470b6c3a343a180720cdc5e08b0c8667089c58f86df044e0fe453442a58e7230da0b6cd6b044a2f7201ec0a10c26301c3cc85f10be60ac4299816d1bd500e601c803d122223e432885dc8543054c0654281987626420a6c295051a055c0a6851b00f1085604b8aca84271b8c74441f58c562e1a0f6c3eb1879079e54a87a482df10042e684af1a6a0d1a0a4c309071a2fa208bc3eb1296151c3d240cf82a201e2060ca5d1e6102de1be859481030fec802407d893e1712036c82100da2ffc39686ab03c222142a1905d17ba3252036ca2b0ec1017651090411711011e1d280ca807f394c33a400d801a187c30e87e0801b1e643ca83d90e3a1f82002c6851429000e18e81f3001a091c00180b7005202841e5831114062a3c7038799055e14fc3e781ed10121e3c01f8005000e07a45ac400d800635445014003806e00341e580030f32091c023862915820d944dd40478006381c1e587990a7e02dc157802901420c443e781ed10121e3c01f841f082e23a40678005000e0f1a01fc3cb0f3202dc25e8afb03d217bc002400d8006381c1e587990a7e02dc157802901420c444e18417097a2bec0f4816f0fc221dc006878f0bde00141238036801b0abc34986f50e41000e05b80291c0e0f2c3cc853f055e028402e8003001a1f3c41c87f7022610d41888bb503da0de4197878f0b5e079a006c62913fd000e02e80b704020f2c188831d1c0e1e6438882af0a7e01b400186290c3e05bc5608bb511aa0d7c08581e9061223e44f5803f04e6218402389cd175200344fc82150d66205c24188571ca9000e70383cb0f3214fc05b82af0052028418887cf0fba1f844048815104a00dc12381ed0f1e000c0678005000e07a41d083a7083e0522002c0b71c0e0abc1e587990a7e028401487e1104a1f7440a87cf10120c4410a8b3d050203040a4808103420a82001c00300fa001447c8215151e2cf4609406d80da27f2052d0010f1d00361578029167a1a4c140878f104a16942d1800c80db2ed448280cf1c0e0f2c3cc853f016e0abc01480a1062230a43ee87d9102a01b410480a480db27c4388820100da281a02ec0b7005202841e5831100ba285c4828965176a381c3cc80cf06d62c4c6118db3055e14fc3e787dd03ea362202ec3cb022e00dc123805d04262a3c47c80ce84270f2c3c8879905fe16ac01b82471c0e14fc05b82af00520284188895d13d60dac6118db30f9e1f740fac1f51012205459e833280bb045c01b83cb0f32381c38880b70402179c01f805d0d1e1acc24182a5042635ac02a894c842700dc1238e0707961e6429f80b7055e00a4050831113ba256c1098c2906d636cc60887cf102a2024199c215184a0f1a02ec5e7022e0f2c3cc8e07016e00ec376805d1f761a6410982a58c462bd44af42138796256c1b58db303e901762d58e070e220f2c3cc860d007601743768117006e00fc2f383090a7e02dc157802904020284188838104da08fc05781f511b2257c4b08c2904121a4c3ee89210f9107d670383cb0f3214fc05b82af00520284188836b18461f3c3f08d891bd620244128209050230940a441178f22381c1e587990a7e183405b82af0e2200a410080a10622320c4ff803f19ee30a44f287e1104a2ed44c081ed06121e3c1c0827304da015411f8d6b14122cc41048b3d00ba0a040578212819f02dc70382af07961e6429f8029014224d432e40b7862202dc05083cb0f32381c29f8333004e033c3478179022e29ec6f5411786220f2c199879902f2381c15283a7016636940d081170c32052440280a10c46280c47c8d431b45045e18883cb0666381c15283a7016604fc6d281a1019e1e640bc871116ce03345e48791063a045c1b4836b0216038c3f888030292179c54782ff0dbe1ab4355821b094e032c1d2895e822f0c441e583331c0e0a941d380b31b4a1e640bc8bc9143e279420b811701c61fcc41b8bb506f1045e5b38e070e22033c5d983111b4a287c20b89c3083a0f2c19982a5074e02cc09f81a1016e03345e4835f0142044c1b380551302253436f821b0d560c04253878f0d121a1c51980cb0aae010400a40b7819e0c441e583330f3205e43068e070e2203345e480a10b5e)))) (q (q (ReplayFast.packedGroup 6 0xd544ed41598272167c4f6822703561e4417f81588b3f27cc36389eb0356276c74c871d0e3e27ac0d589db13e61e4417f813906be22cc3cc83bd0b3e1a4424989f711e2291443a833b1b0624aa2cfc5b50b7603342cf85b0835727c409c89f318e2272c1af8bb913da1b4c33e81ab13720dc44ae80f51ba62c9c1de82010d3e120c633ce310b9906ae0d5843502722ee44f68c71139627cc4f586d306be19f45a78247063a22cc08989031ba60dd44d283bd107235443cb871f0de906ae1af813918e2272c4f98bb913da1b4c4fb8c67134a0f942128f2f147206ac46b4c71827227cc148895d06e226e405b89ed13e227dc3638c67134a0f942128c6f876a31ae5f98f2e98cf27ac4f988b318c735446df8c5f984a313e33e8a4512550a4602181b18bbe0a44278413993e6263c1b2836906d625dc4ae8c4f1372263c62f85df081206c409c89f0870b177c20481b1070904e62ef86e3027106c60ec81b098bf27ac4e5800313ee321455f823117c60cdc22543278d3a0c9c3cb4c5d80062692627c9db0f220bfc194c79906522d8a616c17707bd30162dc8f5701c12da655d893701410e361c680e502652bb64f38b15136d065e3228c851e3e065a566c5c50b9212a40768078945b21d423c8ad8874321d41d04145810e051249ec6cd1721070e33f8caa82cf070c0b344218c26301c210839a90db19f456a82d718451f465e086730f2a1e643e88539126919b6257866c909720140b541d783ae30123b9cdbf0f621d5c3ef87b48e17021c416413982722e6400a446188ba1dcc23042a78d8e3ab41538a6e8def072c33a4147862a051a00cc6270031185e330865f0ec117ee3e488588aef196c33e88fd11de291475e85f109962fa2293c7f50ed50c6e0a0831a8923192c3da8337046217cc0d08ad882d702cc0b58146890f03740dd447f879e1f7a0c3c18703c511560ab83b4888b125430b8b6c881b198419b87c6813b08fc04e433b959a3022122c1f904890b8623f86aa856f1ce42fd425f81ae037c58941dd9b361c2a0b3c761170d030e0618167147603dc468416781860fec3d58bdd02ce0adc040417d96d227320b3c0c307f61eac5ee863f154232d40b388d10e121c34271857703ba005420682e1067611720b3caa10e121c3480c817c81872a8450b8aa108aa149c12f83eb0922030c3068bdd053e230c4e989fd12ca1bdc4f88a2d1996212c32f84450eb20282061caa115da149c12f83eb132e12447e182171b761c440b389f110da274c4fe86f7140e332c5798f2114de120c24382090422173432e86b5019a1f0c47f83150185124631a821702aa24f212fcaa1132e2a8422a85270922285c46189d313fa259437b89ad13e22a7c118836b088a332c18887df053e3c8c5ee825f140d1246293845515da2a8431a8c2d1b76085c3d581670e22285c4d6899710da0c444e989fd12ca281c612823106d622a47908f230ec2124432e4c2d98fe1e840348a951542147486e45279542286a22acaa11531112e0d28ad884bf31fc550872d0a4e36ec37583ff0896115454a84af1a66078410d825f0a3617340748d9306b92bb655086c50a4e2efa516c9fd13e22ec450d440981e61022293c72d10421aac25784a7152a28b42938dbb056e2f72145c63d17ba18d41458aec88130e34204429180a20e2c616829085f30be4622c6d1105916b63ff876a836706ac0d9813a870b01441c28139002a09042c680790952140c2a585c4836304342d6413980a20e140d880790ada127c2c6823f074a04e22c6c26f057a09c20d8c4a90b1a140a0c0cc81013e19ac0d8813a80370d0c1a088910772085407d818100360584073492192421f1a440c755110130de0c784030685308e7b6876a982719143038c8497d32fa42874c1190aa19720b6c6e10c7e2a940b64c098ec233fa5ffc2191cad2ff604785c897e318f439e84a91ec106be56d87ad17ba0c1c0d74be9905e1f1a5f0c0f50716089c1a246b3895e1aca5dcc6df176f0df46e3447588ea401a2dec5bd0d6122ae455899c8b9f177c2e74bb5931e3a144d242a5844e0df41528e7e8d671ce43594ba7919e1d3445f4ba58432234a3eec17b0fb9103e01d8794829f056c04a8dc9076a25240a7840e973f287c7d38a0c9737056c1da8dc90a3a0b740a780789713057430443c7858208741bf83c6970f1c6c38c865c96e717e42fa88ff0c2a1ad25b3c2211b6d238e74a890301ea238c78c4b5d91221c225acc7c90ed52d3658b89ca96630cf419c8272964b1f344044b138f861972050c7610cb90036050800c961302846f540398072028458441bb807202840dd40c3814200e40614aaf807202845574ae981422ba2497c039014224ba456c039014222b2539c0a1007229ca1cac0a100720e52407c0a1101d122e050803909152516050803912892b6601c80a115b124ae0508039125500d601c80a10069138601c84e0925300e405089288d7b028435e4165807202840b24b0d814200e48394afb814200e45f84af5807202846ee40178142005a13cc0a1007209e2578c0a121312b0601c80a11a6d29a60508bb88d4f00e43534a338142336205ec039017928c6050803915e10326050803901910316050803901890f7e05083de85d7028401c82ea902700e4409489980722262117c039014208ba515c0a10072) (q (ReplayFast.packedGroup 6 0x208c36b89ef17f62f0c5aa82cf04c105664f68c8502b108ee11d81ef00162cba0acc0070dae26944fb87b50f622fec208874b13de27c449f87270e12378c06783b51e62150c055cc350dbe02aa00dc5890ce6119c3184007823e26e44f5800712ba07344f9837113ee22cc77f801b083205644fa8acf1d96066e3b0819b05532f0467e865c82b327dc00d8411063a1b5c4d28bb5157232143d8874b17f627bc4f8893f02b1006e4f5811f137227dc77f800712ba1b5c3da87b3158a0aa400d89f48553047c4dc89eb039a27cc1b889f7116638541eb8443059a066e5158ef91485006e08f89b913d607344f98371063a1e442218441059a25141548827107a21741f1806302ee05ec33d8ee10b11001e36b89a506fe001c51a819b13ea006c0e480f5095e0ef4633401b833627d408f89b913ee27ac5c789da800f0bfc1bf86d7134a001c1f881c90035001e17f897713e627ac4f686d506fe1b5c4d2831d13ee27d400380f50ca23bc4483893f13dd0bfe18e89f713d6047c4dc82ff044e27b40cd8eff000e0a4432887b50822155a003c00713e9066e08f837f0dae26941f88a9d06860724066891f0f7e3d3c306819a85ff0dfc59387730681001e17f80070f311dce36b89a5077a0fc44fa82ff0f31127669a8a9d09391d9e1bf8d35153a2dfa36bc11f137227dc6428ce08d2b105c6fe8ce08ce31e2434a85b886ab1ad457a87f5180905960e286710881001e08989db023e26e44598c1b07ae0f643ca871d0d6a1fd400385b501fa16ea003c11313d6047c4dc879507ae22cc1ec871d0d6a1fd432e8791091a059400380e106a905963ca871d10ae37ec0b285b6887b1b5c01f804d087a0962348c0f52065195629a84968b5f1eac1de8f9689e71eac225c3b3051a2f72176c3150f910ad63c8811f13720bfc58a41ff83fe19543e341ff8b5e1ec208fc11f084a07fa130c9ef0d0a09820ffc9f1089627d434881ff023d09864fb89eb0caa27bc3a687b31a321c045908ab105aa11cc286882f11f107fe3dc83eb123e07fc4a54159819e378a08fc11f131e2694188815913da19f434884f30f1d0566348844b13ea047c4d281f302b2272c370888513e21ee439b830904c2084c3b3890f05da2a5403c82b50f59056608f89a503e61a4422589f509ae1dcc4f781590ec91dce4f989eb0d9a1a144fb81f315361d345aa8b210ee222a461282470fca308c0f784bf105e2cba348c44b0d2227d2225c11f131e31744f9811f131e27ac45989f7185208c422589ed184e370449586c18d26195c6f4885f0f6a069474e468985aa2b62226c7071b361e02225c9f1089a276c34489cb13ee27ac1188391086a1b046428b5b17c60b64225468993ee1b74256893113de32145fd4687866e28b2226c44d13d6047c4c786230ee616ac459879907b613cc343444d93d6188c22646878f1e16dc344868704bd1dce191879882730f941a38343070e08b208fc37b112a27d418e843513d622cc4fb8c850d82350c09c87d1066e104408f89f10c4e0ccc4f68a31134a2b641f28773032a235c3f748958f3a22544f740b181621f1244ac6d913e11e764fb8e6513d51dce1f287910712240c1a189db05fe2dea37ec71b12291b661fd8c3c85a30b6416846c1957e27aa348caa113e11a2e6df892a8ce306940d48b748b6339f425786b1067a173203ec07d1599167e72d8c228aaf272c4f98ca511662d345f186cd098a2bcc3c485a501fe1afc11985c306ba0df44bb454d86fe2ae407d8e4e8a631b3c4768685148a1dc45fd81a915b10b461688530829b1c1c067c293051a053400a8517112a033a298c6fb0dfa1a2c2988561182214322a0c54d0a8110a6213842885f30c241c3845e85e31c74349425581f62b7209cc791116627ac17f87d0823f0dec21a8c7d023e25742cf8cb50f3a11d41de85df0aad047e4f5837b18fa25dc2d889cb0ce2080409c8f4908ea01e474589ed11220b0c10e80cd023e023a09cc9f3027227ac4bb85b113961b640248671040209540b989f716560b240898435116614ac17c82f10aaf1e6430684af17bd0bc6178831d086a0ef415481ad07be1a4c2ab8c250f8d0be629582c9040222cc4f68a6f05560be20b9c1730d8119c602489f30db204e41bd88b306822bf41a29007077a2694066852b0f2e1e6409187110ce219bc66d89f709061ed43d888b514621ac44f645b186f616c41a09007077a12a43cb871113d60dec57e89a51aa2401c29588b313ee3214358877313d916c62d88e8b077a3d243cc84a916a116c610089f313d625dc19e85b1202a088429589ed13ee242c4f78ef513ee27ac4598bf9134a354464287728b630cf4089837b18fa023c2d88475045207f4348842b035a3d6c7a980951dfa0d72348c4cf157916c624f820113e6044c4bb89ed045a242c15e89ef035a133c60041ad86f610ac22e88d7035a0254122835c823f27cc36a837b027201247ae890b046627bc08f80ff06ba10ac290870c83572a9c5fe41598dbe27c209cc13913e627ac0ac897706e60dbc0d5859f13b627dc6428af68b3f27b44dc895d13d622cc4818cb5134a3d2429589f7190a2f046df8c25066e1f620d5c9f302b225dc1b789b906e625744f5813903560ef47a48e6713b603d42578c66835704e44f9815912ee0dcc4ae89eb06be1e441a181c9019a) (ReplayFast.packedGroup 6 0x145400345258a4a001a28ec51d000d00e60138038810718640414279862209e2000c0010d79122e6f7848a861b0e0c186458d8f22299223fc3cd08fd15ce36f8bbc823f100408f44fd8d8e29ba27cc38911c5097e013825e854b1b74152405f80be2aba24ec02b15e910260148af087db01dc1f642b786fe1272150c5df081109de1be827684df1b8448e42678dc62e62067c295019d09063988c1c8437135c59c41df8d8e287a0eacba913fd06e613389ae8367436450f418f9e8a28420c5cc77143d05fe47388c68217042c4c040ad82fe062c1b280ad136a1b346ad818f0eae271a0c7c17f03160d9405689b50d9a0dac2628be3162e1e242d282d721b2292c534417f83160d942ca414f8c06001a072c607000d02b60c58365191202b437189c0815b32240c5836506d6255c1af81b3048202b407f810d1932063c4e040ad83160d944e080ad031632242c7836506d6255c028859506be025c65485df136e166446684bb09fa120c5b685b90c1a19ec066831f000e04cc3c781df02fe1a1452389be815b06cc6448241015a062c1b289c1191206cc11f818b06ca16544dd80e510ee000c0a78431133d053e43b8003133e053c0038a910b421e6462985f28367062c1b28c8906d6255c1af89c1173206cc1ae81b9002a039421888770006267a0dcc35f1912062c1b2836b12ae06cc4e080510b1a09bc2ca80970b1e32a42ef81b9043626dc2cc85d7097613f424184a109562db42dc80790cf6033415080068373062c1b2836b12ae0d7c64481b300a2025c65485df136e27042c7826f040216344dd89bd0d8e19f486c891112121a7c4e28007090629442b984fc836727045cc80ff021a32640c7c58f0b2a2dd427c85df136d062e4c4837112a6063c0c5898a831f063c4c8835f05022f8c07f835d08222afc4ce418f850208cc0c7898b0d9a40820c7c98906e2254c0c5c18b132d0606305800681cb0d941b58957021a16544dd8195012a32241af90d9026e26d40c085df136e166407289bd0cfa24240038ca3133e399445989be826f1b342628d571af21d5c3ac85ac81cb16ac36f89bb1cca26fc41089310436039415b8c35094a12ac2a1874b0eca2e24561800681cb1b7c410821b12621cdc0868bbd03aa03943b285e1026e3cc40c787aa81cb12840728c0a83031b8c5cc8051137606042ca84f90b02163c33c8015038204340dc81b3037d13e602886e30f5a140404b84bb173a32a20c5c35f19121fdc46090d900a21b8c4c88c3b030222d40c589931cca265439384f9131a224c3d68503012e1d7424f8ca909ba0e92449c5810b22224c7988b4089f316ac48488cd09f2001c25d860d1d6631420c5c18b11ad23064ce82811182235e5fd89949183177c4c68991050232243718b9906be22d40c589931212001c5ba80ff11671c9c55a80150862056c5cd8e230c11062e39380510dc6208449881fd043612847988bbd074a1eac072818b02651fde4c4887721b21fdc2ef88b313211fde3fb88b491672e3c4c647f7916643644c4887719120144371835f1322060461d8b8f16b62afc4c6874b087219d43fb8a97000d22d614088aa9167265486c8e65132122565d984ad0bbe2e0c5754877933628741b289c485cf01e4075905905ce08b22a3c9ff143a27943118a1f118e2eb437b8aab135e151c0038e6707ae21dc295865d1a86221677f83370ec121de21a8135172a3b6a2a3c623143e2aac4d787b508222b0c3a5893f0b32151c50487250f320534722483d80562db4457482b810a2eea0d1c5f10bee068c6c847f79336184c4c842cb843e0b2a3f7c71d180d1f362d08d590be51d6e265875b033912ce2e684f109651d6e16b875a8f5b1b8c5c9414d829a1c222adcfdf0bad10be149842f11810c0e500855b06051e762da85b701b62bd218dc0bf0a16141c18d47738bbe358a051c3f101451b5e20087a68283050435446b9962226f2354cb730c2217d20fdc1fb17ed19ee4db860f13750ace2a982b28b5324fc85c45578afe0052233c65f08190b4e0e2841b08810ad628585071625038e01482110412083c296859b11fe169c2d4882b0f8a1f343fb82b51366271c1df80d3065e07340e580e2856b192c54f87b10eae10343f2899e80fb2f7403e426186ca380a0fbca330e46390c0e58877083610646aa808682df19cc233832b0cb9047e2e6816f095e1aa464a40858d2636a2003c11f1372001c4c7808513ea2c544f9811f1372001c4c78365010a27d43ce89ef03ee27b44fb89eb116618a431382d31c6e3bfc20c865d14562bcc3b041ff87aa0d9458a87970c52189c38d82d30d263bfc20c81fe83ef27dc4f58b5b000e263c04289f5056a047c3de874b13e20566392870917661c1c6cd8f90810b27cc08f89b9000e263c1b286d713ee27ac77f82311d721f1c41181590cfa098437680850aae0c4c10481f71e460a0a2abc9f713e6047c4dc8007131e021445989eb1dfe3ae40ac867d17a60ec647483150761021613086ed13e6056436389eb023e26e44fb8007131e3bfc75c82310ed61ffc3c888b3190a1ec435c8085184611ae47e8d78810b1b1c33e8365062600bc10480851e46203434f83e38a7a28ca17fc6c70cfa0d9479182a704220c543d7869f0f8a11ac56b426193e6056436389eb023e26e44fb8007131e3bfc75c82310f8e))) (q (q (ReplayFast.packedGroup 6 0x2b6c3d5419591ce238c2e24097839206640ca809717ba1cd420085e50b962dbc27a81e1068d025e0cc819517ba18fc09687bf0e6a0a2c0478287012e2234301860d0a0e191c26984810a0a16842f84287956e2fb47898521050e0052283ca0306373b7c4e64199839206542008bdd053e180c306801d20ae0c7433685d10c8e19d42d08daf0726066465b87cd0be217cc283831b02d21bd45858e5c8cdb1d0c0be45d185e6273a2e7cdbb0f561c9c388821701ee0c3c1a3820109fa281a2dec64b211d0d662de89c0832b1eac3d381c906b206543df45bd8cb642ea28ac0f91585144e7908a0c89db3c844fc41078dae041c3df430f93860c3c1f884ea86db03d41b644eb8ede26ba219c5cd16de0782187c1c912ce270c4ff81cd116604b450f87bf0e4e1eac30686030c9619d212bcd3507e21d0425785bd0b99058e28e88e6823f147400341078e6e100464a811f0f5601d403b833d18d9007600e810702c6075c12b863d00ea0fc42e887a715b61efa00ec35f020e058c0eb82570c7a10cc2e784a90b8a01d40f180770fda104428a835d1efe08fc047801d17e212043df830f09d613b459887a6803b01d428c8513003a18240df80148a2b01d407f8ccf0cda239c28a809f0c091fb63f6837110ef16543da89c68fdb257c55f896a8cdb19b41b8877992aa008c4b5466d8b2a2e822e7c63d00aa17945ef81ab056612bc11f821904ee09ac37287791e8510ce55383598bca17220b1c2570c7a01d41af8a4f01ea21dc0e48359043217342a184a3074a032c0c4813304ba0d74840843302c619ac0a7435984ae18f407a836d020e293c100866d10ee11c41ac873d0b9a120c2a183770aa226f47db81e1137d15461b78979195e25ba1bbc9c706de26121b6c4a90b9d0d6612b866d1716293c07a863d0402173424187bf025a3f5c7fe42659676270212bc10706be34d40e48343068203dc03c822303ad065607b8ada824f1df43c182650dd1041e4e1855106be049c07f8359149e072416081071dd60d74208898f143d041e1ac80f50392293c1608bdd080634d443b81131386154409380ff063a091c278821906ee173441a84a30fda02bc0658107032a058c12b435993860d7c4b3836d13020d645568d3500f203dc1a14aad80ea2ab44b38aaf15b6285a557c9c306da26041ac8bdd0f552ab61f88776931f2afc4ff4551931e259c1b68981071e089c37380f718e634d2093c9c30aa22ab44c0836d12ce293c07a81c90bbe0b0469a8bdd024d2ab62a8835f06b22f7450f8aa701ee01e43bd8aad0f7e1cf45f885d10a3a43da556c7a714ba0fc44734aa7868617342548d348aa3287c3bd825793860d7c2a880f512ce0db44c080f50c0617945ef8b6f11ce001c470825715dd15463018a1f06be0d0c2e68d3516de1544003814f036e160c4ff870711ad019630184f10f7e2f7c7a1855100c921a63468a3714411e960d48ed283ef27444df88bf03ee27ea22bc4570d611d4e3d18f290f491bfe3da875305b218c66068ad886a318c437a8868858b1e8c3d382c5029e181452e83508df7148c0a74099803e026459f82988a1b1bfc37d87530a1909b6135826d0dc6015254bcf3f011d0d260f088e706912a4628e870c9517053451c4a6582aa297c62b815c94bf14943834a558a3a41ea528c28d09ea10a42ff8c649497148c2144a4394861c1a523c707161e290e28e8078947f26e45e689ea8d431ec45a18672855b1a6c3508683055a1022230caeb03b60fa42304a318c96184c1d049f78a3a053a022c3ff008927d60aa800693e70c741b4810a93e31b843b949ef88520ed24f6c4e7019527ae0ae860493b704fc1dc48ad86fe28d22bdce6f0179140619b88ac89ab14042bd84d48a6f14dc4ea473b800626ba25bc1fd147e3d4213ec27d096d17f62508045071b076c1c6456b8dbe2f32294c41107650f262fe815d0f56295479842e18dbe2f341e4815502ba0b8435585730a9e053a1e4c6df0c0a060430385ad05c214a41e480790ad60c1439d49cb9e5a1e942d68f309373129c355422f845e1dc2172c60705c926960ae80068147028c1f88343068203ec10a498f8cda1d9a4bbc64b0fa1257676f89d49173164445c494b99f202a248fc505029d0b962d68078842b0ee417281fa812b02540fd8214923b1f1c417867f14be2cbc005847316422b243658c22922b1e943d185ad1529242e3128b3291cf053c846800691c734045c08fa50c0913be680854316de3c743028c9509de060c5e348d79cca2842460c5df158d22ce5af8a1e9127252462c860490ef0fc40e447f781a212723d6c05917fd1cc630687a10b0d0506323867f0b421e3c585831900fe329415a81408e331a1472c8f9e8def1a143a78a8a8d7b2bac5d9466787ae1a4a320c6ab0d621b84479463b9ba20052210c5a108421c6460341b9863a0dac0dc800312d1175633285d480030c4c00041a38f1a068a31cc6290ded18de3288af6861b1094186414d89ba053231ac0731559179e2f38640803b179c00e41618bce05820b1c5e702c518262f38666800f182400346058c0a001a0aec15d000d054e0a980068a3f147c00346338c66001a305c637000d181e31d80068bff17fc00345fd8bfa001a0aac155000d056e0ad80068c0718d400345198a32001a2d6c639000d148e29180068a2b) (ReplayFast.packedGroup 6 0x6340988727025e05a400e80ad06722a145618e1121de418416c87af030e332c0af80e3065a0cc41de81770f5618345ee847910ea0a7c0504187831226ea098c169050e04be0b4801d0c0604bc0c3899d143e233c4e381b3021e26cc50a8a0d140627641df867f0da621047cb878f065e30642418b6f0b4a2ca434d814f04121c54322880d04f104be3018169031a007477387270f560ef41878405178e0ae416081410b9a171406685e5025e04c4526876904e607cc67789af130e02b419a418796be05a4301812d0bca06340c385cd16de43a40a74187803a02b4301812d0b8203cc56d908f0c060a0485983110b5d05a60c3860302d201941acc60317ba0fcc7088411089505a60c38bdd053e180c306801d06b226744678a15141a280c33f86470b4232ac189831515f217c433a816905690d660c3860317ba0fcc0fbc60d0515061e0c6801d03ee1c9c3d58f3107ea0aec304818700c90afe17989d8830f0aec7088ac308221d2c62581bf030e17242e685e516de15243878293075e1344065857f0c75061e62580e9030d06fe28d8706830f17940c38cf90f0a364c2e281bf16de1524387829309a2155a15dc51d000e086e532815b156d07de459801d015a07dc4ce88cf138e28545068a0313b219fc3698bc30576191c6658daf0b4232ac65280bb1b7a1f2435a83d3101a086a15dc1f7142a00744ce80ad141a27643698bc30cfe280c4e388cf0b560aec0cc83bd1e6214ac10d80cd0b9217342f28b6f0226053c0008645194a20346ba8b1284372834017832f16ee1e3458b84c514fa194c43641f7803a1e4415f8ac31c221ebc0fb85cd0906086c3d58f310a56100a10dc4830e2219b42e88fd7088e086c34d41f7803a0afc7088ac30f5e1e440fb80f303323cc429583590906100a1acc1131c22104456187af0b8a3df4098835d046610ca0fbc0cd003a02b415f8e1108222b0c3d782d90e96063471d83910f22179467c85c509060ed41dd83bd1e620fd43cf852b094615240458949015e0b6c3c086c50cda17447eb839f04621a7c34d821103ee0cbc377878d12090afe0c682bb15b6066479883590b9a120c5b784f5096a15240a783ad075e056c0ae8c590b060afc7e0820116723f5c7fa42bf857e1ba43c0435985760664798852b003a1e441ac848316de053c322840396723f5c0568ff10d3e1ec434d82af08ca2fec0fb435986b2044c2e28f7d026221cc208835d0466100c219cb3914b61ec447a8137088d100e2728fbd0f5e086c77943598bca33e427a85c48577055427a85cd0b8a03cc2f2418d94360aec0c683590c05063615d87bf080624643d18a3b031a060c2e68b6f182642fa201c01d0e890aee3df8a1b0ea6100c3018bdd10d6384415d852888071efc4b68a1b0a2a1efc4b68f8305890e7e76f898a8047008c4d74353941a043c0e18a148673196c455430f831a060c2e68b6f000d095e3d583f51e6233e42e08d9311be296428b8015086206fa0a0cb6f0e1901f62e48cf9028206341f9808b00f9050610b88b100e601f204bc18d030613d42e6401d812e34d431e830f06720db408983f1003a271c4cf89b5137616546128136803b025c69a863d06720db407a825707e2293c00e8733086501964ec82f31405007600e830f012e34d431e825706720db452782010a560fc403281410312191c2d085bd162e27620c4ca03082e269a0a0ce11119e28344d989d9142a280c0a086d30cfe0d4a032c33906fe293c04b8d350c7a0db407a825708060fc403281630b9a1cf427784f5029e06246678c5917aa04cc1ae825d00ad06de00381b7156e1c1a1c9c1eb08110ce604b8d350c7a095c1f88339073e229c4de89c712ae26ec4cf85951c22107c20e85a116162aec3e380331b5e040402f881708e60e4c3c7439f8672025c69a84c109ae18f412b852b07e20ef400e85210ef20e7c37684ed1366280c20988410b42191c0e68bd9181219e21cfc287141a26cc50a8a1b140619fc2d08bf10c8e1e3c2828393873e17e219cc0971a6a1304254863d04ae0fc41de830f003a1734066833911ce147428c808f03ca0e4c4e386d7937e18fe73289ba87270e4c20890570b9e28344b589b3142a280c2098841039a1b1c08e80ff02020d744748233145d173e20b8567a166423a1c9c44107261dc47b8896a8983025c69a863d0a560fc41de801d0bca06ac0f281630b9e1bb426089b5138e255c4dd899f0b2a384420e85a11b5e2aec652805e898314843bc84c109db2b0c2768567183d173e2e78287138d173e0f285210ef20a1c260c9b313b2280c2098647006636bc65284c100bd14863bc8e111ee211020b1c63d025a058c2e444ed8836106420b87c7105e1dec0808afa847b1bc450d41959c22286a096c1950b91025e0e4823d012e04b4301860d0f7e10042d0865b158617c43a585051bc508f62e780978392025c301860d08020a2c14341078d8e283204bc23d012e041c18787ab0e220d1c1a1820106fa17342418fd71d0e13b4289869d0c8e112204bc097047a041c18787ab033217343888483093e0d1c10084f502aa054c10c8fd71d0e144c34e8a0520c21dc227ac0071a02181211ec23d0c1a180c2008287047a1834301828b0803280c4e3896b0c8e2de2145c5a11c22196c70f423d81ee06660cc823c850f423c7748e108333)) (q (ReplayFast.packedGroup 6 0x23e448e8c2310460a3c13f42b99e7a2c0c17242798b5a27da097d0e10f7e286c00d812f0e5a003c53f87a303220ae43a582c9137626245d88279133e101401b82c1058d0b263df90e1025e0ae43a58a1b13fa2ec45d782fe85731cb43d18a7f03221c2438382b914ba01e2097c9c121c21bb450d801b059204ba06cc0d9121904be4fe8a2503a6281c4cb867d13c63f743cd8a4512123bfc09742c9a1c21efc50d801b13fa278c71a860d08f20b2217fc27913590bb639687090e0e23cc82e8d3285a700ac01380291d26227a164ce35058a183477f809b0c96327c6ca884b08190b1671a86070b5a34d464d42799e5a272c3038aa482d31e940a282d902d1095e3638960849f1dac3e38dbd0d8e098417f886d075e0632125c315093a2a1c34f4207978619720f1c59b0c361f6a0d9cedf139106661df86a283072c6c4b5416f8e962b0a0b6c1a90d11057e2218ef70881050e51d808d00ee3252097c7c7105e1dac33e85991b7a1e3c1d8818d091a11ec34d85330a2102fe47487c7017e20bc27440f38b321ecc606868881c714f474740d3891a2d62058c65b0a0102be3c78a8714e102ae2cc8ca516ea2f3c58580b0812f055403c408d9476290a045c2270dd500761148be48037006c00e808b0e5a13645d987be803b00744e184eb003a27fc045827905e62752045c01d1165017e61f8bdd0e5a050a00ec01d015a006c02f8989138e022c4cf8311006e02344da84ad02da3e5c2ca83bd1b76423a046c05f13760bcc02f808b133e271c00e8989015a00dc188801b0c06023439b86df0f560ef419682010d59023630187bf04960b12045c05f003615bc3df873701162ecc4da408b80be006c2b787bf0e6e26ec4e3801d01162ec454f89330e9610444df8c4b09e63cc425780aa8117017c00d856f0f7e26ec3668737138e00744c488a7015a180c13c87ab137e4124798823116aa2fec59082d5035212bc3b584bf0365017e00d80f30e6e2ecc046812f003603cc39b801d015a16ac02f808b119e280c4ec89b3209e043c36683bf048e1b7c5e6832f137202bc4458b2901c608044108a1514f61c6437b876b010e1fd43e4882d01a6081c723408b803a006c045809b05e62682045c0ad0f52269c1df80370dbe0cb414382011041017e046812f003603cc39b801d015a1a3c30187ab077a2f5c0af805f13b226cc827810f0d9a2ca469282470dbe16bc1008821012e13d450a8079027e1c6437b829f074e1dac0f48e3c80bf0074097808d0c06006c07987370f560ef40af80ad01160b4c67089a10f361b345f184c5162e356c65287890b4a1d5c35f8a691cb6017a0afc01d011a006c07987370c061eac5eb812f015a280c3d489a70b5e00dc2538a8919c22cd432281830c09023600d80f30e6e2ecc0af80f3003a006c0b7864703320afc39b87b51586095c49f84110e960fcc79883f518da30d436f808c836706342d741998c8e066449982be83332e144e8418d86260bb20b7c50702bf04bc00d80f30e6e0074056860302871eac1de8f31095e17340668456825f04bc00e88b4825f006c079801d0e6e26440a182f3025d050e00d80f3003a1cdc13c8465132a24f4097cbb3131503ce00d8a1b0f7e15bc4d684171f95038e0a1891281a7072c127407d84121a7a011c1cb0c2a223a00dc02300fa006c506801d021e06cc4ce89b3138e0efc19780cd143e0984594904f048e280c0718d25077e233c2d587910c0617242ef896b039a32ec596812f01a6104c327870a8037006c4e1807d0eda26ba00dc01d015a01f400d83391c222b0c5429061030e03cc4cf83110b4214b2079c2d90cc200cc2d0835080370074056807d0c06022c4558a85004603cc3c887b50f6241840c3874b217a1b1c33e872714be1eac1de801b15e6267c18887e519462f245b285a504121f1200dc7b5066e135c2d5841b148a006c3b581130bbe1ffc6bc85c90762079407440f38c060074045908e80373384442895510ba21940e68cfd0035022e32282810b2a42cc3028417114101f600e807d141a280c4e3899d0046135c2d5808b0b4200cc323816f142a1964265867d003a287c50189c7119e267426b8dbd0f1e078c18a80f30f8a25ac42f81cd02be288a0b7ca1f0066168450688cf0cfe36f43c783150d8e19642658bc30f8a1f0c42f884d02de19542c487150a25022e50f8a03138e233c00e899d0b561e44301818d01e625ac0e6808b082223940cc8c4684af1ed420884f283c725b43068bdd0f4217cc14689da80fb0b2400e80230c123844561839f075a25b41ac87bf01e601f439387ab1e620fd4254859103c6095c2e643ad875a0b642d08c1f0f4a1adc6c58ba71b7a0ec21d7c00908e624121d6ce6513290e7e56182d9116e26ec4fc89910cc2168460f83519b7a19f41d842c9804606345ca808a83330f4409740f38bbe23042e48f3101e60662045c2790c0600741648f3107ea12a446085cd19f2022c44942c98c0606640aa83b484f3180c4b687bf0e4e1eac15d8f3084e7057462c8948831b180c00e86450c0a05540cc83f31e6212a40cb418996de239a0b4c2d5173d04c646784431c8604c432e415f8c22213a098c9450ec20b245cf412f8cea33f41a84023803a05a40978023133a271c0d9810f1366283450183bf01c62f22011c12f02d204c401189c28263) (ReplayFast.packedGroup 6 0x9ec30686070b5a01e414f817f15ae159447c8761051e20cc42e806303961c8c58c803e82ff15a444041258286283409780130cfa0ddc1b8812512d6191414182b681ab0b144f48a0d04a626cc0e282a701aa05fc30687a116f225ac1bf819996f60d0a0bfca0d119e1c9c3768791192a14ac28e8a331e42120c7b084da81ab28340ef82a704a626cc0e2831d119e1c9c37687910c8a05fc5cf8ad70aca09ec329828f046e08e406a417f8c8a0b143a58a5f050e183430385ad0f4201e40bf82cd088607344b5837f078e0d020bfc569063a194c0bf4143825e004c129801b0332105c0c390610832106c45189a3028602b44c382e181b219f43638a4500b601fc3b58815031a0844533414384a6105c4d1841704a6106c20c90b31b9a050a0dbc1b719290b3e6e6860d08760a3a0a1c67d0d8e0c743938a450f621d2c1478c9500ea050a147c60d0c0e16b4569817e83332afc0cc41b78a3a06dc141417f8ec21fc40bf86c70cfa1fa432e8a41109e03f2141c5ad04f71c9c143419984f627e400d812f0026094c4d387270f6a2ebc14180ad03322642141c7b50c8a0b1414386070b5a1e8403c828306be0dbc1a0822312f10a0e33e82a7050623ec3c7428386320c5c141428784f23252141c78d116e1834398879d06fe257a13dc01b157e2772129c7270436094c2d682ba84a7237c79883b5077210c4146801500f2148c30389f4840709e430280e18c0e01e206ac0d5190e03820e2c1cb07861102070c409146613f206ac67d10ae204c43884fd0d3e1254391407f8cfa1b1c118805b0f1e23543e3401d8c42094a009c8b30026035400d801d038a271c4f48a151406183c2cd89b30b6e1934066868514f6328c0878319071e261436788ed0c8e2de42f8807f01c2142429341c5803a0a1c00940a393ba26dc04d89a2803b0074009801b13d2280c307859b142a271c467839101aa29ec32680a3133a191c2cd85f1022a142c0c688068147166c30785b7019a193450a8a7b119e0e4462183f10b0e393c4c2821506fe1b3c09f896b11da36542fb890b072a192417a81451a3900761c88013003a028c49989bf02d7183c32584670cc2201408ac59b02d5028e009874315850076009801b13ba0f845d84013802628547f48391002627ec00d89e1137e285445f812f01aa1cdc328801d015a26544668dcd099a132c26289d10f3605940e287c70ed625f4411818d06c20a0c1018814803b2bbc30685ad16f222b44b140138d0a028c08a80d5025e006c65f801d1366004c361828e8027280c4e388cf025e1cdc1bb89851cd61b3c18c831711da004c0b288e91199004e329864f04f6176c534890b15820f04009401d8146045450189c7119e04bc06a8737003a02b44ce80d917d60b3c4668b7d099627640e289850d9e23b40b287c70ed606341b088490d2614d45b641658f9634a40b241c58dba1cdc5e681c511ee0f2433585830b1e15d43c08007060a0b92167cbeb01b20e4446786450ca607144c286cf11da05147358313062a0ec440a8e6307a22324534401d825e1cdc577860d0c0e16b45b1801d00f10a3e0878e6a83e316b43d540a3822a035409780a30c7e07c45fd8ab30c8a0a040e287711d7206a43288e6b12f20c4c36783b11641028e051844f014607c62e78770814704bc06a873700362bbc30385ad115a01e405182290a9a10443b841c58e6e0b8208ac01b13d239944ee40d59166006c08a89e91406283450a867f138e233c06a859b0c1e339c222878f0b6e0714056899d01b21b1c10341c5816a280c4e3860f0b360c740988dcd16f217c40f886728263191c50140d5803604545018a0d142a271c09880d5038a2672103c207178619fc02d8324838b27a44678dcd0d8e2cdc5e186b50cfe32fc46684cb031a1e3a06ac131022a283450a867f01aa049600d89e9141a271c097835f06ee0dc44b582b70d8e32fc09288cd0906136c25d86e300a228f206ac1150262285400d89e9141a1b1c59b831d138e280c6e6867f119e32fc3c78b75017603544d9833b16160714081833906a9035600d89e9119a132c5ba80bb14062fac50686c7166e0c744e38dcd119e04bc3c8839105fe25ac06a8985051e0b3c0e342ff82060bfa192c8570f1e0c5424e85b9064a3eda098c1150262285206ac3f1071640cc7a7834101e216b406a43398e2e20745374131803627a450686c7166e280c33f89c7119e32fc3c7865317d60cec17f80ad0502016c0b48bc314e619bc09842ff9366006c4f48a0317d6271c0978791063a0ae419c837706e20bfc4b5433b8cfe1b1c5f5878f06320c5c13d8e6305ae21b453487c7051e21243ce427b899623a43e4827b0ea221645974339941a1b1c59b88cf02d20a9c706883f0cba1c643b042ff87161cc47a741f18a12162407087f910c505ae2db816b1b2904560f8811517f626fa08ac1f1089207c400d8fd7022a0b1c5fd879b0a5e16645f58b7d190e0b22167c83f02c90b2677f878f067602ec33c81cd14d10b1e5fd89fa822b2fec4f040ab866e166460684c7119a1e3c64387c715b20c6418b80ab14d2138419d81150cf109fe19d867883e3196c0f84207966e081a0f8c65103e108ee47c8087123a208c417881f059e0a3c11d41f193f627e433f801b137623ec33186650e861b1c35d878f15621dc45d78eb903e2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c000804507f602041bd82290042017c17283991b76026e80088da80bf005c000804511a203344fe8c9f0732278a022c0170192011480980c10149011602f80c9002e011486f405f819227f44b2899706d6005c02f8603013604b46b780a2819327f44b2899706d6005c67689e30187017c23440c18002219c067815502b62a947e182e50bfe0a14144801502ba133c61c40a58002219c067815511e62a9437586ac808b03040008381014a1b84410822505ca0112052c72d0002245402a80a51b76022617286070b5a0bec82e84b10e0e41ec271857d01120602052c001152a0ff422c8a910a3a24ec0f0826a8147180c3028cf908ed026e30180011296219a02fc0690732265c809809b00be1d2c5d8407194a2148c31a4045808a36ea034c72d00020bbc06140178002281c03483830042005c1fd80d70392283c33f80a4802f000403483830042281c4fe88c3086a1e444cb8071171625fc80981f313e6083c1f5830d1fba070419b87b519fa2b3c56c8017181a1e2434e407193fa091c070800100d20e0c0108a0713fa01c433e878f2002168406182a10c0603040644069a1be01a4000837b00422344503867d0f1e168406a900080d3259450389fd1186000421a8791132e0dac0348b8b12fe404c0f9820f10ce04fc67c80a3141e2eac7db87150906005c3c6811513c617343068af90c0504561b5890b040d028e06080a311b901a64fe824700d203865078a07144a03e411e8469202e42e411882d5035224740f78c2280d300041c0802112ca265c503867d0f1e40042d08a25140e19f4522836b1e4600040618fc901c2180c54a8069095216ba070c5a50b42030430189ad0f562cb43f287110915035e000808111a20fec54e81c91476085c06b889101c2087438685451af5038644880e7045a01dc38685e70a49035e00083fb153a085c51d808111a20adc10c85ad01ce05bc0df40d580020fec07b8603042d033e00084251c2503260b18a95042d0306000842510ce3d1c7098293019e0302062c36b12c503060ad8155002a28ec03c87070afa09e2059c95b06d62632051c00110ce10941f58bf91e8e2f7410b85cd0186127c0a8409b8c06006a01fc5d915b100c637d860502b6005200dc00107d61eac10b89f50a461c0c2148e1280270a6c085400f84be19c41984001803604bc009800f007e00044e189ff13ca287c0188a090c96026c4d787270f621ed43a58411018a0352018ca1f133227fc46380b30722183c32586611a5a00c2000c03f001e04bc0098727003600044f48a030b36183c2da848301461aac69986dd0dbe23cc827825105da25c43b480c11595028e4f48a03133a166c30785b5193e035c4e3864d119e28340648b29026200c62cd85b5091a36f459281148003006c01f800f025e004c39386ed0f220004018864b153e1ec4208874b018a035405180d98c1e018a06ac14d099103160fe8c350dbe0bb2018c0130f22006c0978727001e00fc00088b7137627744c886610b36078c0188d2d0b6a120c35586dd0dbe27344bc865f1d72123c24289208063004c01f812f0e4e006c3068dbb00621ec43da874b030e378c3848f310a8619045d140318cb6003a000c0ad0dda035400080c5136d00063258a9f0cc2026c0b5898d13be000423c8b790cea10340e58437100a1fcc33e80310f1a090a018c5f3028e1e3a000c09b02d6277c4c688af0c96185430880310f1a17bc2f682610d521a4c00088eb081900c63088615013605ac4ef898d115e19843258337153e305432f84670f1e1fcc349831500620f4412782f51bfd035645b89bb13ba26444fc86610b3636f406a8d2d0b6e16d4064848d16521f24403865b022903564c889bb01aa105c82985eb19c103564ee80ad088a26440f1859b1376198445b865b066e1ed432f84670d26093c10880310b66203a059c09b135d00fe007801b007e27a4501860f0b3604bc00987270b6a120c05986ab0dba0afa059c00f003600fc4f48a030c1e166c2da8c9f119e004c3768a0d190e123406a89b31616191c2f88d950ce6156428780b30bf5035600d803f001e27a45018c9f019a183c1f8834306fe100201fc00f00261bb400d803f136e26ec062c67b00c7192c2cd8875003a16d42f883370cbe11b45f4403f801e04bc00987270036018c01f800f018a061c70840c5801e04bc009872707e207dc577406393ba2a7c04d841113462bbc55c860d027e2be201fc09b02d5003e009812f003600fc129800f018a07cc03189ae818b094c39386df179a1d9441086ab03fa078411284a10ae6148c30381530f56080c56f806d829619aa031c01b025e004c01f8253001e02b439389b3133e268c4d38987216605943cd89a301b2228c80183cb02e200745f584cb0dba1f1c3b5818d10421a4c1008e00801f1c9c007806d0dba315428e905d192a2dac070403f807e2eb401f8a1f025e004c129906e807f00fc4de89c71376006c33e86c7148a26dc45388770b2a02aa01fc12f0026094c376801b0f22050c46789e9140628344d981df007e02b4087899d04c2347c1df832f01ae03145198cbf190d00fe0a18a03003627a40098a0d03be04bc12989b3063a049406a8415082600fc6e680630c1a0b3c14786730abe2b5a031c727036d00fe12989b30826105418e8a0d03be19f437687910c8a) (q (ReplayFast.packedGroup 6 0x21c1ec882d069a1e62095c117024b0f3c3e041179b7e1b1c33e8a4518ea24ac3ef85d2805f000433e86c711960c4c104802f04c20cb4537869f02ee0f8a08ac00111961d543b58879031a3c8c391404b8cfa012c03e80a2821f185c44e865c807f00fc70841058f1a0c6460688e90eaa1f1c60f885b0cd21f12078c65d056a206461540d581aa1df2070c001138a26c481a8311077e2ebc670843f0cee0b344a288271c920bda06fc7090e561dfc16d830a81af0c84353878e81ab366c38340c5980e184c38886a080d3115400a404d82f205ec19a400f809a285c02689e3009a281c026899700d2003c1b28b4513f9003e4cb8a25001d020600189ac80ff000450c406980022864026c069009a287c21a89e51332000450e89ff175a16646a18cf70f6a0cdc3184069800201344e189ff143a266472089e480b700044ff8e6714390136000805b131a279c00189a3009a0314056404d8002016c4c689e713be277402689c91852370445789e9184e1a4c03489b71dfe2c3420c82310f8d01a600089e7131a370461488af184e1a4c41486b50006268c3698435025225d43f38d671a92122402487d9031a21d419687931719016e03f804d00d2016a007cdc1001e0b4c040400f8f16003a02dc0011336227c4c8899d1316188c74c849310ea1c7c3cc85bb08f205dc495404d80020134056805b131a279c4f981290187000c4d1405b80b601fe4c98a0d000227e44888a0a80b70134056805b00fe030c50180c90cfa32fc3c740c3809a016c0618623107a1b1c03d887512521c7c118892a8193188c18f8248818722dc33e88fb014501fe000843514421b1c33e8fdf20e202443da8ca316ae18c202dc0ad086a03544c8404d8002016c4f389dd13be263445784d713d237046138c290d2601344db8eff161a10645158af30f8d013600089e7131a30a461388af1b821a4c41486b50fae000c4d18435025225d43f386d51a92359c02682311256195c44c405b8002035c02d88bb14163eec4fc8cf713522c5403d89bd0f32103c3ca83bd07b61bb43888b090a72283448b80c280b7016c06b807f0002232c5108a01138a3ae477f82e080b7035c02d807f9b8201fc541800f0d8e020203fc78b0f1a1b1c064405b8002232c5108a010d8e19f402d8b5701be01fc3c78f230cae37a443a885719fa189432e40df8d8e10d406f400f8f121a0c34081f5001d037e0008ab30f1a1e2c0648a211fbe28043da80910155035e000899b132226745c780d58002266c31b899c819f2c845aa877105aa23a2064c05b0f1e370403d824a818b04a44f9404b8d8e23c45228dc1098a028c2d185a515aa1e342ea892b0ec2067c2e180a50fa60dac02540c384362b72057c8e910d901f62d185a500f902961ee8c210f3101f6033865d10a61f0c24b807c81471b1c4788a451b821e3c6de8c0d062a23a449585db10da29a410783690255026e30c883d037502360aa8bcb043502262cc878f062a0c4c1d88a691cc501a659c80890cfa2ce40e980690b3236f2044c00120e2275c27f867d015d020602d80699b8201ec1ce865d10ae092c3c740458d3e3c841578392806f30345b44017829e14944f540018002005c01b837b008a00043dc82b915ce249c61b85530bcd011600083fb0f7232d463e81ae806f005c04080010f721cdc04480691b6a005c040809b011a00043dc8737011201140348037142a043c661409b811a00043dc8737011201143d48cc313f5023600087b900d229fc7738b61152900de01b81111761022660780008103000400b87b90102026c04480a3011a0d4a051c9f913f61ea40e1408d80d2000421a864703e626ac2d086ff1585022600080171542026c0f685a100d202245068a03133a27a40c5810f0c1e2d8c06f8df912510226034909300d2000421a81f30186268a040c425022d01a6000801700d21cdc36f8e210f720c24040890f03cd01a6034801700020c241c08a1f141a1b1c04d87b90b4202947eb80a307f62d4c04482f908a627a42158adb011a15c437189d88147005c05185a1021e1e3a052c00106121ee455086d9014a27a44ce8a03156e183c21681050305030e32d860f01831a1c708409b808a005a046c00107f611f2034c017011a01a4022809b0e86101c48483e08137005c02280c11dbe026a060c01700020e0418480010f72030454a873d0b0a1e8a060c0010f720b8a034c017014600043dc8727014a1d2c0348914814b1c9c00083090f721e0c1098d9b1bc5028e000838107d610945464069802e000436c808d176201a44ee409b8dc62ec44e6408d802e02265508000810300043dc87370e0a152c6cf4069976227e43d4867d14d5018e7eb878e80bf03144ca404580021ee448a873f15b60b945714017942e005c50d40218712076c078813c80370af44b881ac802f000400b804500360fec1cc88d10ece03343a081f113c6327c4fe401b808a005c000805f00c60e0c010809b0e5a006c80980690e5a006c04480010e5a36ec54a83fd07fe1474046907b09c6160c37d401b8e5a000400d82e50b5a01c2031c05f008a005c3018cd11531017e022800100be278c2cd8063141e0e0c0108a7a80c727f402f89e30c1e1bb40314069800209bc3708051179a1aac2fe84a10749017e00b89fd132e017c4f980c280bf005c03490e0808b) (ReplayFast.packedGroup 6 0x1c43678531117e274426285d50ca223f409b40719cca25f2025c72501da012c0b180710457182c03c41bd818a027c0f98435032e12b436e8931037a084e4fd853112f106f636e8435018209e20cbd0b30f621ed419b8af302221c945d989a10baa2b620b3c61302ce301a0a6c16d038503063258613018103b63258725153e1ec4065c93f08221d2c587814d045631b41f483b4813f03140cb81b7013e26744c88b5b0e960564728409f832e031436f80ed02e2280c4e38003162a28dc4d9860d0c261c4451f8bcd1372057400385750cd6027c0de8213019503b60cb81b7018a0a0407680d5050503b61408197036e03140018285036e1b7c12380d510e61b5c12f8411162a28dc30686130e2228fc5e689b904e5035636f872512621ab406a8bcd137212bc1128ab700f203b40a542859a1a159c3a581588503065c06286df095a24c4140828383ee2fec0e142818dbe12b449886d7146e1c445d9427b931226440cf898720521a54815425f8e860b1c0ea89fb139a26ec3d98ab103521bdc1ea87190b3d065e06286df0612065c4ce899116b61d2c728872517661132129c6fd00321a4a0cbc309018a1b7c0cb817103ee2fec3d881c30e961c9449887811766120c2c0816b043e1b3426f41f9923619720cbc309086a031436f800304a61094130826b03f212b444386af044a065c82b825f14062854210827995c207f45758155053907e61358261084a0e0418486df00aa17941388301129a07e40fd8279095e129c79a857302a20eda13cc6df17062bac355426b884a0e0436f8461179a26e41d280e901961aac0a884af0ae5098636f872512622f344dc84af0ae6054414e425f8f6a0cdc1638a2d009a18344a5889284a7000c12986df134e26cc36689a1095a24c40888b5a84a70c2421a86df0006269c4d9823102da26ac3928931179a26e42578ae10ae603b40a58ab7089905b63b88bfb02da2d520abc1570195064630e879480db058c04682131b920ed403c81910062001c292852300d90316062802f035e270c50f89ff133228244638bad03733bfc118879b0f8e035e6e08c2718521a4a062c02f142e00bc50f89ff1412003c4cc81af018a035c46b8795180e183402540d7835e22cc4638c29084a01f63898391086a01f43258231066e035a000c001037109460008546849f0004165424b80020c0a124c00115d9090e0008888847b000427c421f8002087a02ec00100b908e60008a62846f000478b421b800213da10bc00110dd084e00084e684230004838420f80022d1a104c0010d19081e0008b70836b00040da420380021a920fbc0011fbd07c60008c4883db000480841e7800241020f1c00120e9077e0008e5e83b7000480f41d180020ba2035c00100d5072e0008748838b000446541c38002284a0e0c0010f7506de00087bc835f000450e41a1800227120cfc0011335060e000896882ff00044f34177800228020b8c001144105ae00089d682cb0004321415f8002102a0a9c0011415051e0008982822b00044d840d78c961ed438e871f0c26019c023885b0f8e06840b28490818b00044cc873b1439011e38f82f0805f00bc0238a06814b00045058c0713f1018658a8a370a7e000c5868d4311ea3ae43e38761105e20c4419880b0e42018477d82af0c5e07446188afa81471ec43ca85e90df1012e046807d1496001a023c001005e282c4c989f9014626f402386131629011e000802f1416028c81189bd13f228344c988bb1f7a07fc58a87970c722d6c02586270d2a1c4458482af0e9626a477d833509ba297c04686b9019a011a051c001005e27e45058a0d132622ec0078fbd16b6362c3a6800313521ed4208807d0b4200f203ec163011a3cd41da404d8c960312025c001141a282c1188c291176101c502840f00761ec43d980191236195c1688a74805f00040178997001e16ac50c8a1b144a19f40e989fd18ea37046148c4f0146175403e402f8002035c00786c703a600bc510899d1406271c0018b1510d226cc3068613011a001c30285250a46012c00a809f037a0b744f6404b8002288400188df136500be00086c70cfa00bc4cd8991131209a477f8d3d189d00be00086c716ae19f4522804b1402271477f87c7014a39942d185a5005e1f12025c6c70cfa29142d5826918ea01346278de90096195c0af404d98520f744dd8799025a083c02640d78002003c08a86c70cfa074c13481470006054c50189b31852309c32e816b0d1a1a743cb820901ad05ae368887f0d6a1b1c33e86ed02d616840b7c08d02c60a720b5c78f14fa1d6c0c641538d8e19f413481d3001e31d4522815318521b04627415f8f6a06940af41658b4e184c28785f482c718cc39482ba82bf19e45f1808482a716ac025c67d0d8e012a0a3c1150d8e074c09e899c8287023456e413f8c8a060209ec6c70cfa291463a899104d20a045e08c4f0263019c6f485d5155104be2918180822b00044cd800114421b1c5ab8a011cca2afc50980a50b42168c2d281151362023408fc435145a183408f829c822b00043638b570cfa29144658c250fca1f1410484fd0d3e14f408a40a58cfa1e3c6de831500022884465855b181a23a2025c04b014a1e34051404b98ea3704025412d8d8e2d5c63a867d04d204b46f4841b18f631140af412d8d8e19f45228b57189e))) (q (ReplayFast.packedGroup 6 0x113455b810d03b22d2409d825d0d5901a60008051006a02b41b589f301d203ba028c035015a0dac4f9800101d201a402880c382e2280c4f48cbf018a2852028c035015a00040348283006a27cc13380ad029208fc000826f00d20a64028836b01d21b7c0618425025206441d989491e6a056c084815c818700d40618003134e26ac80180c5819229ea034c9f30dbe0dac074806902e227a410980c480d31c944f986df06122184028814904de0dac07481dd02ee05fc104839102aa183c034420982fe1bb411f893b01b208220eec36b13e603a44f986df03ba04a4109c19102ab055449841dd886a0772104ca9103c201e429283a507190776001814b837a269a074c26b112a01f406280918122097a03ec89504d61b7c1848725126226e4356856b095e0e9407482250ae6250c14b814b156e07741094001806a27cc1b580ad001e082411a895f12d6060c44b89610ca219f436387b5064e10440008bc100fa00ea104cb39049228340b88a0313b219f400182f3064e26cc0b7820884932ce41b5825f04923fc401d8fd7064d097e0fb813702d509260018435049205bc060831a849342cc4d081378baa04da11ac6e30709084e3928ab70f01082e6a88c5e83ff184c4ee41678092059a0f6c6470841030e061898c834f14f41eb8b08832318642cd85b7004e121a0b6c7950f320f3c4548ae8818b03140b841558956128479a829d12460554441815c829b1e5437c860d123d04464ba853113c103f634280f3948a05b2077c6df0e4a167449840e18d9e1b344b940c5800626ca048c0031342044449e89aa80b7016c4f2407b970e064432e404b8c6e278201ac0c5009600d40f9807b143e069c4f288b3135e27fc0d780898c4601a621a80690b36124203dc04b00f6022425c8170811301ec01a804b018a1a3c04880e1132205dc45b89bb12f20f5436787990c5618b47d98eb90cee2ba4584820b127203bc522808881c30314347804b00f603ca048c0e113b901ee01a804b018a1a3c21a80fd13d205c450188cf041e26744c2904f0d9e01ec3ca879905620ef41918091142a006453d88ed170e1a4c42b87e1105235fa07ec435006a07cc02580c501fa05344c88177116e269c109827900d10536025803503e603f421a80c503fe07b40a382310d9e097c0a641ff809600d40f980fd086a18da0fcc53112a103f621a80c502fe27744d189750a62278421a80c100d100d60258035143e03f40d3c9c304a22d7a0c6cbad0f6103f64f280c511660356392830913fe06bc31186df175a1a8201ac04b018a1a3c01a89e902e2280c467820f133a33dc58a89b3138e01ec10b879905620ef41918091142a32fc53d40918dda2c2429c853d0ce616d4322859b046900d6123804b0122035407e899113ba05dc45b89bb07aa2c543cb862b0c5a2c3475c8677031a1d0c4fd82c70d0a246c5c3803511b21fec2b08ac9034e1c020c6c17713ba26444dd8b150c3218b4315860d07aa1e5c45b80c50d1e1bb40468b0911be24e4157803111f639ac3db86450bae0c4c47440fd818a012c048868f01e70384079806b83423ae400ec23103ee084403588cd16fa1ec400e86b7059103ce062868f0c463a6455188750f3211e4158891113123b3c75c80350ec22c243f8853d1df216d42dd81cd01f903864c6817f115e26dc1248fb3185208c41ea81ff1d723bfc313876116121fc476582af039a231206ac0d5048e09ec06180e10c4640aa061c0c302fd024602580c5086a07e41c88129156609844c8817711f601ec49b809104f201a43a189fb123629ec07986b50b8e0632034c72500d109e630c8b1d037501a6212806884c3012c0fc8129086a031412f86370505097e21286ed0e4a0364034c069011a1d2c14e87b10a3a04fa034c08d05ba1c243838a4714be0a4c29183e900d108d604681810a4627ba0fcc435009603540de81f9041b263431b819e83f30c4400181f7198e05fa0dec9a30c6e045206ac99102ee000c4d3404b818a012c4cc8a1f13fe03540f989af037a06dc46b89ff0e4a2ecc0ac89d50eba1d7c262820d0066023416e806c837b012c062899901aa07cc4d789ff143e2eb446b80cb8e4a1ec406587b481ab27fc50f8061036e027e46b872505de0352030c9ff143e018413088d680c31cec0d7404b818a027c025806102e2280c467899d138e26141ea86cf0f3218343148627146e1c440de8a1511da2e1c0fc89d9098a1bdc5178761046a194c3538b1683f312b436e8d6b0b9a08040668334837b05c44e38a370e22233c0db868f0dda05645848bb30e9624e458089d880c3012c0db809f03e616ac062868f037a07e44c88177116e26ec4bc8eb911ea018436786850e9a2c8465883b083f307e436b82831dfe01c41188eb90d9e1d1c400825f1cca22fc4e884c50ca211aa12fc4ad0dba39944ca8a29146d07e60db81590e961d7c3d887b30c8a192c208803102c6023473a41bd850a0312025c09f018a012c0b88a03119e26744c2904f18521b3c0de8a150d0a0064476827304be276426286f7145e08cc13c876103f109e6262865302422f8c4b580ff172d09ce1cd8c0684bf1b7413c41bd8e4a2ecc4ec80ed85e605ba025c435013e07cc062819701da05dc025828281db031404f81f3086a065c0de80ed139a084c76f816e81db031421a81970096) (q (ReplayFast.packedGroup 6 0x6c017804f822a05c40d081f719c100be00d809f119e26cc50689c70cfa1b1c1e28aab06563adc59e8269005e32fc4f48b0b0c5a29f4023865d10f61d6c05e402f813e006c4d989c700022834363867d04d23adc555832b0c1a0f144678a03005e354442080470cba1ff40278d991c2a25ac6bc84f1098a2762027c8030cfa104c3e787c7099a29f456a85dd0f1a1a9c05c804e813f006c04f9061117626a44de80bf20f23adc3b88ead0a7e2c2204fc01b0d8e19f413481d3013e082c00780b3189d02fe20b8c7a816726ec0c38c7a813f006c363867d04d2074c4cf88f5189e0f643cc8629134d006e00d81530cfa05c408a81c5013e05fc10880a98f1e2c2c363867d148a0c646068a411152033c0698104813f006c0a986c70cfa05c4522805f800204540b8800f11520dec63e81530cfa07140bb81f70506399403f87b117961d2c02f85a1183e1e3c58584cb017d017e000837b00be024c5ae9006809f07bc1d3401b886a006c506804f13be18dc4fc404f8036013c50684350006196c45d89f90c261f42027c00106f631f400d8435000622ec4d48a0d13f23ef45ad874b0eae1d646c58a0717962f043e8800f0c4e29d414f8a428037000c059867d0d8e074c134804f003632fc4f48b0b0f1e0e746a683190cba127453e835510aa15ec63080a9108d006e02786c703a619f4000837b1de2285463e8a1b14062f2c613827300be3d24049900700f20724448801a80bf000431980c0809f1b1c0e980b3009e1b1c33e826911e2082c4ee88fb00bd013e36381d3025631d433e82690416027c01d8711000204ac33e86c7148a23c463a837b001e24ac3b58755079e1f5c43187990b1618340bc8175018a013c4e68bdf098a305a027c00109ae13c44af811d024603fc080804f06ba091c06140c5882210ac3da86450df5030e1198a4917a6079447440b3886a26cc33e86c718ea09a44788a450165030628e88e703c20d12059c8a3134e42cc55f8bc102622b62056c0031c9a30b472540a98b3618647258b0b01a21e7204fc6c70cfa09a43ca87971e420f3c3ee848d0cba116c2bd4097897a269c0ef899f145624ba048cfbb20f102260e989b3134e26a44aa8b5718ea38dc1188eff039a28ac3b082a880db184c4bb403380023bc450a89fb04d2082a017c7990c26187c45b8a03022e27e2009c8a7137a267c4e389bb0d8e318a001c31d0003000450b8033002602240098001143600cc03689fd000602b401780011f92104432889c1217a2c54121860d015101b601980970002265c00081131436024400180ad005e000c000806d162a270204bc001132e0226001800113fa02244e0409180023f7409b89d2811339044f1408187ce30ba03ec6450299000e0008003142d01b63068cd080d3239c2e6406192ca06542d0865b0bb22aec19b8ad880bf1fac01b4051924a020a01ac74b16b5003e332841f0f69000e000807f0002265c000800f21b6000450d802f001e000421a89fd000603044d68fdd1f9242e419b8637145a047c4f1860d1295003e000807f001e000401a89f3132d00d600089fd0002286c0288113086a00d400081f11fba0e8201ac113086a28c4000802f1fba42e43d8874b00690146000800f2025004e0008996801f00044cb800113fa00cc0098391001e000450d8113086a28c4698874b01f23f2401a82d90252188c516400f8002286c0898435001e27f40198003018226b47e4865116b642e42d4833707421d2c08f860d02b6057429281cb0902053c2bc866a806b10945e8828d006a1cbc31984af0a3a15042aa4035812e0a72019c00100fd004e0408001806a00040d78999143e27fc019896706ce0d8c4c089c3002601844f280dd09f5004e4cc8035001e0d8c4e181af000626bc00988d6806700044ff8a1f133206bc01a803300a2357409a81b71302027c02d4051806600045d689ff143e01444ea805f03e6235c4d780cb16fa279202fc9ff11ae01f406a89e480a300cc00089ff143e06bc01a835f00a207cc4d7842508c22ecc4f2808916bd014626b84350d1e044c50f824713e205241bc89e5046620e442186db16aa03545084033822600045d689ff143e266446381af006a003c504867d00a2275436484c511ae2c043a5805f00d235744c08033000626bc21787b5127e1044036406993fe00d421a8379048e07cc07689ae80bf035c41b405194122eb44ff8a1f1332231c0d780510372270a028ca090cfa003c4ff8a1f133206bc01a8235021607cc36589af002608e41934013886a03040b74001806a0d7c0568001113e26744c88c3b00a2264c034801312a60c2436f805f00aa262c13884c50d9a17545f182330f6a040435f833705d5017e01a800100d22674028899300261b7c4c88091095a24c402f40919322067c05684350c6e02ca034c991187626740898069026e262a034c99d00a2264c4c88035015a10d436e8773041901460cf889f0279000601a80ad06d60004028895f12d61944034813712b101a601a806900bf399402f40698ca200d41b5818313e61b7c1848725176602cc31186a080a3000401a89f306d602b4074805100d2030c4f9836b012204a406480c501df07dc0b58211162d03260ea89cd13f61d0c5c840c58c460ca2034c03506be02b44f9800100a20dac07485e100d21c9436f8309084a) (ReplayFast.packedGroup 6 0x291404b820b13ba23ec05440718036004c1b8808912d604ac4af405f8002001400d8bb900b2004c1b8896b12aa32bc4af4059800206c40e48a4f03a208dc111830f00f100160008005003601c40c18373028e0ccc0a9867d02e2071421a81770462017c02c817e80bf0004002817702e2006c038818306e6051c199823100bd01c60028071013f044c12f817080e303140a9867d02e2071421a817700a605fc118805983ee02ac55f40538002177c11e404d964606ec0d94021930a0dcc4b54005886a006c0028021009a033c032831b146201b41b9889a809b3a1c0e980330c8e184c603806d0ce6283429c867d04e500ce4fc89a7024a045a010c001000a0ccc01088cf1406283433e87ef04e50086000800506660c241238435004227e44d388b70cfa1b1c2d0865b0f1e1ed46a18b0b0632107c20e80ae8043013403686c503a50016000801b06be0164019898506e625ac02980c3018a32fc10d89e900ae178401080051259014e50189b3130a354400d837312d62834098867d15a232fc4f48fd502121e3a019c00100b210d400d835f0066030c029811f128e012c05f837300e1012e0008725013e0fe42ae8343009603aa029c0590066030c02985e100ae10d40898021019202fe32883a10f62188c1f0403380b210d400d8e8703a602fc08f8033037a04ac1b98c6312f500ce000801b00b202fc08f8e8703a60d7c63e813f0c6603047eb80ff025600cc1b9897a818300045e580c0827f000463e8f49200e01e41a18891060e0b0c10e81ad011e25c428f840f0c1a239a05fc0591d0e074c09880bf11f627744fc89a7181a3534086cdbf189d02fe02c8e870262074c21a801b06be06f405f813f00ea01dc394851d17da2a4455b893b021a108a09fc0011e9204fc2928341078e35ea09fc0011e9204fa098c0010036072452783bd1e9222443cb8711152208e202cc00100360d7c199805913f2280c4d388b70d8e36fc0078c4f1a9a2774098813c80b30004199801b06be016450689b30cfa1b1c6a88269029204f44b58cbf043627a47ea8b0b0fee2d8a0a4c0010006233c12384350226010c1ba89d9106e2d3c349405980020ccc184843500360d7c09a813d037a02fc02c807500ee1ca428e87ad1e1901660008f4902921494291842b068611741d4806f00b20b9a05fc231017d05260008f49164604fe21a813f11ce0d0a09fc0030c1a05940c2813f0fa104f600080930c6604ec2f28bdf0312172209dc001012618cc18484a90b9a04f419e826d047e04ec047413d8002024c31984a90b9a2a5c09dc51911cd04d60018247086a006c0898375106a20ec4088131037a30946a881cf159e22a43b041318002010c0e48a4f01260ef41fb82190c661e5c5ef871100762dbc786412b984a354444b896104621a2a091c6dd17e9047e4bc837312bd045e08b8a02823b163c3ae8780817f00ec6a8840f0f2e083c31182fd0c4e0f3461288af0cba1f7c05f410593c629e408241159436041451888b6821718640ff410996160c6424e4105943601b44fe40ff800226ac4b789a90daa3bc2077c00101ea177c68140cf819e014a076c5cd094e0e92074cf8d000103960dd895a81bb07b44b140d58dee23b40b3402584d20f7a00dc01b004a013a045c2f5055e096200dc01b14360094865801b8116009400d80d39366271c10d8aaa803700940db808b0036000425e8d0d0e221d2c3a68fe915fe1c2438380df1f221b746cd408b804a006c04580011366271c1e28a03119e2ee44c286cf155618a475b884101a6285447682530f8e1334327874f1aad034e3888a030c52189c4e388cf036e1a3c376815916122ecc3a58ecb13b219bc6ad408b803600940db8d0d0e961d340ac8fe8804b0094045807e817b2ec40bb408b804a022c05e817f02e205dc49980d8817b00940b8808b02ee192c00d80cf0b42078a045c02500fe006c01280c300020ccc02980ee804b009450d8001004a02f400d8333130a26cc347808a817b009400d80bd1406033c15f40bd804a286c000802500360ccc4c289b30d1e030c045c00113d20dec467821b0f321e541de83cf079a3a2c1a08587019a08042dd85b70a7a11bc3c4865d161209f405e404b800214941a4402f800221f404586b0804b00bc21a804b13fa28c4012806c8097000401781c100360dec05c847521be3414059851d0e0e14ec7ac84e318b6153c81780e4805f00bc00d804b1c222b0c3d780d301a9035e06780e081ab0004199843500a616845d190cf154601b2069c001158638443d7837b18fa11d429584af019e2f7c3068799077a0e5c0e485f520ae158c23f40cf80020dec63e86bc8097012c000801b066603840618052809700041bd801b066600bc21a80c300a6015c2f0804b0e4a00844a3809f00e60fe47868e8b0a4a03aa04fc001016611d2010c0010042027a025c0cb1566012a04fc00108ea2bac1bd80b30a3a14ec7ac854f11cd012e064862302da012a029c6dd018a178c02988b90002031402986dd06f63d2423a900708c61284281856d013e1aaa065c9dd07c22d6a062c00106f61b7425b40c380020dec63e8aeb08ea12bc3198bb317bd02fe4a787b2817300041bd807307f201bc37382de816701dc682851d1e19027e3ba81ac80db000c036402f803600bc21a814a805f10d40cb89ac8037)))) (q (q (ReplayFast.packedGroup 6 0xce1be8000803700046018690800f001400d80070066027a003c001000e02a44ec8a03000a006c4568739009a0bcc05b404d80020dfc4f4821b0f320ef40cc4007800e02a400d8001000a044c4568739009a07241de8e310b61001e00080a9000a006c0578057004a0dfc45680750e7202cc05b85e11bca02e404688df1522001c1d580808173032c5c780c8800f0004048808d0a3a039c1da8007067a29b205bc001115a072431985b0816700940898595026e26d202fc72500bd02be000838b01d102ae36789748153006c019800480d71b3c4bc4033800207f4456401b803600cc0bf8177004a01aa019c01b013e0004002807101ea006c019817102ee192c1bf8283127e241a04dc6190cf61874457897513be2b44477810e80473f5c4de8a0507ae022200dc0250226006c011809b0066006c042c00101ea293c0e48891077a1e643cb860d0e2200ec0a085cc80470004019801b08e2008c042837f015102160128113141a26144e383770155008e019800101ea00141bf81c9120e0ef4048803b0f2d006e01980250226001426b801b119e28340c58985138e0ddc5018c27015601c430986471bb2342c2d080230be2156404240ab9406309c467821b13d2085c6ec87991d9e011c32e87d510be10f434c820510ae16d200dc033015602bc085802502263a1c00d8072815f000400281c9077a39f4718836c815700cc743800106fe001403880a980d202ba04cc637137501ce0e989b712ea277c4ee8eff11de2b4461380a9189d01c600080f50bbe13c42e5860b0c66127c03c8ed1043a05741f64033806605c4089825f013200ce0198025036e01cc08980710137042c00d80ab13d101c60008005149e07241de8e7d0f2e01c43cc87110c26049c3a5817c8037166c00d4033800201cc01281b109ae091c089809b006501ce039809f013300040bb8025036205fc035c06b02e10246000808d012101ce00080730716001404c8b39108a01a400080af881e3eec77881b4813b000410c809c80d3001404688df00d20202055cb3903a626dc4ef89c913ba305471b8c2715363bfc5ab892b015328ac31c4099800203d40e48bff1cfa058c31985cd09ea128c0ae4091852a22c473e8729152101ce000802503621b8c26b824704ce00cc0488097020e06dc039840e812f1b1c7dd4073800a02340398001000a39f42c88005011a1ca428e877d1a9e0602048c003004a044c0e98091141a086c65f82170fd61c7c6fd8b6303ea1ad405a8ea48123074c03480810dae103c7eb81b51f7618ac1348089948a08ba040c005011a01ce1da841108621ed400a8645025d01a60008005077a39f43cc858d0e52013e30682ba806726dc45789e913be2774328812d0f6a31d421c841b083209fa012c04f000200cc00283e5004a2fbc034403380020e2400283e5068603344818435022601cc0198e4b115d01ce0128005018a01ca03bc005072227644b9853113a101ce0008b6707120f941a18a3500ee039c25285190902248c04c84d280d30704000838907ca109422f83a3124500960008005086a240c0298025009d0166000800507ca050a027c001000a240c0bf8171086a0e440fb8d4316ea1ec43da81a50eb22b62019c1bb009e27a2012c001000a00cc1c4890307ca10d42128e87004a02045fc822d0681009600181d3000a0e4401d840f1fae1e5c7dd832b02f60092019c001000a240c02183e50252044c04f809b15ba023401d8e99019100be36389de803716d401581ba801f00047778796800b006c002802f001e27041b7897e801f006c017800f000a0992007c001005e0014019800f044e0e3c10180cd06b61ac2007c00f00670004089802f000a2f841488bbf1436097c0198058805f0014017807e80ab000423a80731af500be0178435000a286c4f1863713f9003e00289ad13c62c8c0074053943627f44f1863700fd00be017801b00a600144b2837312fd014e002807f00020014017805300aa070437581c901723b5c43e4055800a01fc0898005086a00bc08a8130801f1664007817102a619f4054400f8fd6286c51281d3001e0434503402f8002022400281c1143610d400d835f00d2015437380b91e92179401789471a6201fc07c8105016500be25782b3005d01560018001011201a40028b4b00aa286c21a89fd0dca09dc0e985e50ca201fc3e886370c1a278c0d5809280d3000405b80030002001450d8435144a27f40e980910ca242e403f87d10c6e18344f1809309521474034409180da01fa044c001000a010c0898a1b01121b9c5f083bd04be27f473389e28113000400280430226286c21a89fd04be28c409a40718002152c2a48bde80df295c000404f837601b44ee401f8d8e004e4b0837113790016002801b0026007c0d0836f028d007e00d800500260ddc00f804e80bf1c1c38480df0a3a148c2c98f90809f006c2a889bb0c6e26da00fc0010036075c1af80f50392293c160823702be01bc00f80ef1eb2015c0768132803f000400d81d70392293c11b81d101ea0d7c483801f0965004e002804f000a006c1af80890002017c002801b177200cc59c829100260dc412b40338002074c03880331ece072202fc00500360d7c02f8089811203a436380908113000400280d31a1a02243a6809115fe3fa2044c4bd164619f438f871d16ae) (q (ReplayFast.packedGroup 6 0x1e5c34e861d0c3e0ef41eb820100521ad405b869b10a20334022898512d6285410288ed11fe03c4031800901763d7c24b404d80163f5c01d800507221e5c0e9840f0c3a187c026400f80163f5c01d8003000e003c03481d700721e543cb83d702f6074c03889e9130a25ac2898a15197e18ac47685b314fa1a4c24d87c680e301a4007800b00761e540da8fbb00e22cdc06540718006074c01d879700720f5c3ca8fd7036a022403940698006002c00784350146014e0028391022227a2007c00500163f5c01d83910b56008c3ca87970c1a05ec0e9803907ae00fc34d869d0656120c35a86d1023e214400784d7040a125c00480f508dd00fe7eb803b141a28146c5807d17f500e64de81d31fae00ec00283910f2a1e5c134832b02f604ba005c00b0006001c002800d03a6075c4e0800712ca27f450d8021839a3bfc7658acf1d72066a005c6ed0006001c01c80530b420084005803f115e256c4ef8975086a31d403385768043001c00189e9130a2834467896b004218645b68b630cfa125424680db01a20cfc34e84c3114a196402387c6807f001c00283910016256c4f489df182a291401f405380b2000c00381d703a600e402989e9130a28344b58a03138e086c7ea8b631d9e19f45f587cb109e39ac24680b5038d019e04d876280a701a401cc0050046000c01c802a80a30aac15780a6808b19846274039826e000c0e9800500721e543cc83bd05162834501867d0e3a0e6a01cc6130c3e27e44bc8a0311ea2b44627402b82c6023408283b9076a22441a780b880470014001800c802726140368978801b02bc491889102b5002e2cd8619000a0e4400987990b6a0f641eb802b1c961e5429e80670dea216c4048e2508da0142001c00b1fae00ec0298003048e001c3cb81d3081e00340bd80a30c3218ac1eb806710b600e401180450d36123434e818f0a1a07a40994039997e00e4506404580a6002c01d80030f2e091c0e9800d0146103c315812d004500e634e80710f1d002e001800b13c63efc4f187eb0b32074c00283910f2a1e6450d80e3020e23d455d80448017014c00181d30dda091c00680ad000e074c0028391026e168430c8e4b1c9a039476783d70b6a1e54068853d00722c2403386f5001631046fd885b1012020c2b280a4815b091c0018053000e074c0068069197e28344b589c70436280c7ea85b7128237640fa8a530fee1a0c53e882a801b001c4ad89b713d200344ef40a58a1e068a029c003000a10d4094805301473f5c01d800507221e5c0e9840f0c5a18ac0264053800a000c09484350026016402940138c32004c3ca4061815e050a026c12f04d20a8c5068a051b163ac201ec427052605d2009c59b0c3200141c887990b6a0ac4015853d0159003e3ca879702f616ac0038269032e1a7400986b502661794428800b09ae125a001c03d000600cc7eb800f141a0d2c502403d800600f43ca87970c1a0ef4026861313f901360028017806602740b780b3002e03240c88c3300f2128c634866a807b006c0018033007a1e5c10083bd017100f653780a4805b0014026815f015e001c2128add002200b412d8bf308b900c67eb8a0d140a362c05140138f2a183478185c48007091c0038005072200c400189651186281c50d8061001b0dc409640038062001c00180c500261c7433e813706e2225c1cd895e800700c4062813703a600ec00286ed0b56091c0038391007a28344b585a10e3e1c7433e800d0cb217643c7887f02d21d6c63d80470d6a000c3e38851092e131416b403d848e04b42d0865b007a27e209bc007000a0e444e38957137a197c01fcb57007d031601d8005024e1c4400380af009a060404981390322128c28d81bf09022984637403180761c441238007000a006c5038a1b00620994461812d138100c6057804d0302024c09b81390c66064452a8e770062128c634401b800a001c0938163011a04140498079076a03243058192800f001c00d807e810b31ec050407183d604ca022ca070e3e24aa012c6330c16044c05480788037001c0128a1b0036278c4fe8b8f1381006e0a583bd003601140038a8f13f90116002814b020a031431980710b9a12bc042401b800a052c08283bd029203140038075003605e40ed89fd0f32183430985cd0a3a128c4d24003800601120cbc003055900065458000832b1b9c0004191952e00020c5caff000104e609c80008313000c3e84187835a00020c2ca27000106065d2800082fb11d4000417997fe00020bace0f000105be1d4800082db3a2c00041679d7600020b2c2a50001057e469800082b740140004155848200020a5c1c90001023e04780008293293c0004141976e000209fc87d0001024e0498000826f093400040438086000209acb07000104ce0018408826313c4000412f80060f7a095cef10001049e3008000824b2384000411f97be000208bc9030001045658f800082273b44000410fa00e0002086cf490001042e65a80008213251c0004107800624d2082ce7d000103fe1f7800081ef39fc00040f580061f8a077cc7d000103b6549800081d72bf400040e7960a0002069c37b0001032607b8000818b03d400040bf9472000205cc341000102de1a3800081670d0c00040af87ca0002054c2290001027e110800080eb089c000405784320002026c3870001) (ReplayFast.packedGroup 6 0x287c4ff800700122794311800b011a3bd405f400b881e000a004c007022e02bc2128add18d60032003c0070002001400189ff13ca188c21a8a1f175a0622003c001000a27fc5048a1f000e2604365800913aa002c4b38bad098a23f2005c00101a603bc085810d0022235a004c0011412260436580d301de00240058a1117960044086810f00f222441838971030d004631980c0801704ac0014009821604c4319810c800f034c0498633000e04f40008a0913aa1b2433e8149023e0804626400781a6010c09d40058002231a001c1af0003000c0008005000e1b3c366807f028e05940b54007800e000c0008be71696001400481050329002600086c509560612003c0110012000c34780010026038405586f3000e166c30c800b002a16dc3cc802707b2006200ac81b0001002e00086c5000a055439281fd02463354356830b020a01e404f811d02a2005421883b4800f0044000801300120384001801b003a001400080ab01c2000c3cc8795077a1c44091800b00021b140038005019a03ec2dd821509061aba00ec00500021b140aa8725011a02440fe812319aa06dc09a80790616037c037857108a1006e00080ab0c4601aa009c00300021b140a040118012004a005c167016e057405483568013002c87080090016000c00086c5000e001401a81d701c21bcc256806b20ae003c01286130c8e2de406e400f81922bac09f400b80060004362814117ce329c07040098006000400280ed01ae2f9a001c0070016002400790570002000c0178097081e1e643ca86ed056224dc5b687eb0d2e2c22007c0010d8e054a001c001000a3a1c019800300761e5c1de80b30192045402b808f042a02540b086c7007d00260008007003d000e0008a251d0e2ce40058005024e1b14019809d036e000c08a80b30192023c5e58079093e06fc28d85910aaa1e1c2df826309a9000e00086c5000a041425487290b221df455b8003011e01040ab4003800a04141de851b1c621552000c009000205c400981a11d7205fc0b8801d02ed0006004807f0002002400181c3001205c44998176800700040048005000600d40a38171000e060c0e282751766087c32d88fc800300140018001001205c401182828003002403f800f0012000c0028171084a03fc57580bd0e9600040f3400f8186000a004c00f0012001c009826500060d7c00380e903ad003e0048003001e0d7c0018007000a075c03a819501ee0ef42578ae4801f00141af8007015e03b4075842515ba248c0078011117a07ea00cc01b0032278200dc0b100f62e1c71340198c32393475081a719150026004801b0032286c55985ab002627040228a0e8037002450d80090032278c0018005217203e43228ac3005a02bc07f816d02b605f456e809f018e18cc28c814e8033002450d80090006006c4e0800720ae001c4b2802113f900260188019156600240018037142a271c7678a77009200e4014404991da1c644c283bd032900e6003896b02062dd43298a02806f2acc0028391007200dc022c9011d9e1a143b88a45083600a201bcecf000e2acc001868f12c63ae46a18599126e303401b876107ae3b2c42687970e22039c4be80510116046c08c85b91cc6132c24c403981fa26fa018c0310dda006455985ab0012271c7678038807b186436e8a81191500e6003896b00061a3c501821b1faa07343ca853d1d962c22018c019156600c476780390c323934750865f0cc2322c1588eb90ec214f432e403980061c940028cd501020ef4082804f0f3100c600c8009013100a63b087c7170e1e543cb862b0ccd00660148019019627a2016c6d7005a00e200cc0290012006401e802d800e1b5c561802d00621d0a00cc005000600d40148009000e233c4b58985142a271c5018a7711da00141c881cd00323b2c0228049098a05cc09080a0808b01143298145010901165e08898807b00a400486d7007300e40039057000a0e4475c8021058e27ec3a188f51a8619143428b55033a053404387550e36209442d85968073001c4b18e6512bd00d603a86df01ce1acc57580c9022500c63098bda805b258c499895e8053002400180290e4a062c00389e912b626dc75c8d43005a06dc4ee803500bd00a60018009000a00a4011402d800a0e445618e110ef6168432d874b020234ec48240298e4a2ecc0db81590e962b0c0324023811a058c0db8159026a10c455b4009801216ac009c005015e001c12a816c80130014001843501da008c02980c30012001c82b80cf0026141c0148076804b00942e640298092001c82b806d02e6035450a40238006006e00280ed001f001401e80af000e056c069842515ba0914008835c8013001c002839112d607e44b14003800605c4004817f001e06840bb815316ae0072007c4350006006c00781c30006054c33e8171000a0e44079401b800601fa007c6ed000605c4004817f02ee036402c4009800601fc004800f000605c40f38ac2801f000c00482070386054c002839102e2079c3d88fa716ae01745228771035208ea004c009000605c40a9867d001606845ab8a450c2e21740048171000e05dc325824b09ae093a005c005005a0032004c005003600aa001c00b0076000c0078009004610d40338794804701340074009801e002c7eb803b0006001c00283910b56008c01880390f2a))) (q (q (ReplayFast.packedGroup 3 0x1e00380050e4a1c1c28e80d30096015408440078186001600480070002287c56180011412287c4e180031c6e1d5c3ac80050f2a1e641ec8010800b000c002861f0c3a1a4c006401180060014023800d91ea1f1a004c001143e001c00489c30016284447a8d43001a24043e3400d8002000c4f2800d081e000c002862b0c5a1a4a006c0030002270c71b8a088017000412840098012002c01580011165002e0008a1f001228244ff8033024a0044005816304560032008c0010c1a235c006c163020a005a004c00700021dda003c007086a0022005c00100062f1450840098002000c0028a1f00da27fa003c0010006) (ReplayFast.packedGroup 2 0x44598061000d00260008007000a00d44c08009001a284434285370dba12b40078024801b001400380c30045002600080050186002450f4007800600044d78007138600341e2805a801b000450f89af000e270c5d78001143e001c00280098e963ccc0db8158800f00044598001000e1d2c50f80010319)) (q (ReplayFast.packedGroup 1 0x22cc00280070016000450f80090002000c01e89e4801700044598001000a1c945d9800712ba287a004c00112b9001e0008009000e270c00588b2800f) (ReplayFast.packedGroup 0 0x6000450b40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h43 h44 h51 h56 h58 h59 h61 h64 h91 h112 h122 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,(R Z4145 u112 112),Z845,Z845⟩,Z1525,Z2317⟩,⟨⟨(R u7 Z295 7),Z3825,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1027 u5 5),(R (R Z1687 u105 105) u113 113),(R u57 Z2496 57)⟩,⟨⟨(R u43 Z478 43),Z3969,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1196,Z1850,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),(R Z4045 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1406 91),Z2011,Z2908⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,(R Z4167 u127 127),Z880,Z880⟩,(R Z1555 u27 27),Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),Z1722,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3987,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1274,Z1890,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z700 7),Z4078,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u43 Z2076 43) 57),Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3603,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z929 91),(R (R Z1610 u64 64) u160 160),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3930,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),(R u43 Z1751 43),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z590,(R Z4007 u56 56),Z590,Z590⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1935 70),Z2796⟩,⟨⟨Z739,(R Z4098 u56 56),Z739,Z739⟩,Z1483,Z2158,Z3317⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3694,(R u6 Z261 6),(R u6 Z261 6)⟩,Z984,Z1636,Z2398⟩,⟨⟨Z442,Z3947,Z442,Z442⟩,(R u71 Z1146 71),(R (R Z1823 u44 44) u164 164),Z2689⟩,⟨⟨(R Z628 u69 69),Z4025,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R u7 Z1973 7),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R Z790 u112 112),Z4118,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1505,(R (R (R Z2270 u107 107) u112 112) u124 124),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,(R Z4150 u124 124),Z854,Z854⟩,Z1530,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3895,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1035,Z1698,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z501,(R Z3973 u124 124),Z501,Z501⟩,Z1207,Z1866,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4050,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R Z2034 u56 56),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z889,Z1563,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3914,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1730,Z2586⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,Z1281,(R Z1901 u69 69),Z2782⟩,⟨⟨(R u7 Z706 7),Z4083,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z161,Z3611,Z161,Z161⟩,Z952,Z1616,Z2384⟩,⟨⟨(R u65 Z405 65),(R Z3934 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u51 Z1758 51),(R u51 Z2650 51)⟩,⟨⟨(R Z602 u5 5),Z4011,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2805⟩,⟨⟨Z752,Z4102,Z752,Z752⟩,Z1487,(R (R Z2166 u105 105) u122 122),Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,Z995,Z1640,(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨Z451,Z3953,Z451,Z451⟩,(R u71 Z1153 71),Z1828,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u6 Z635 6),Z4030,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R u7 Z1978 7),Z2890⟩,⟨⟨(R u1 Z798 1),(R Z4122 u127 127),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,Z2278,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3473,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,(R Z4159 u124 124),Z863,Z863⟩,Z1534,Z2331⟩,⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1043,Z1705,Z2547⟩,⟨⟨(R Z522 u107 107),(R Z3977 u127 127),(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1223 57),(R Z1876 u5 5),Z2753⟩,⟨⟨(R u70 Z679 70),(R Z4055 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2049,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3559,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z896,(R u91 Z1572 91),Z2354⟩,⟨⟨(R u1 Z370 1),Z3918,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1741,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z569,Z3997,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1914 6),Z2786⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2126,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,(R Z972 u148 148),Z1622,(R u43 Z2388 43)⟩,⟨⟨Z425,(R Z3938 u127 127),Z425,Z425⟩,(R u7 Z1124 7),(R (R Z1796 u107 107) u115 115),(R u51 Z2657 51)⟩,⟨⟨Z612,Z4015,Z612,Z612⟩,(R u123 (R u91 Z1357 91) 123),(R u70 Z1950 70),(R u51 Z2819 51)⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,Z1492,(R u43 Z2181 43),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3810,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1002,(R u1 Z1650 1),Z2450⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,Z1163,Z1837,Z2704⟩,⟨⟨(R u6 Z644 6),Z4035,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,(R u71 Z1994 71),Z2899⟩,⟨⟨(R u1 Z806 1),(R Z4136 u56 56),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R (R Z2297 u61 61) u173 173),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R Z4163 u56 56),Z873,Z873⟩,Z1543,Z2335⟩,⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),Z1716,Z2560⟩,⟨⟨Z532,Z3981,Z532,Z532⟩,(R u57 Z1235 57),Z1883,Z2761⟩,⟨⟨(R u7 Z691 7),(R Z4060 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1433,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3585,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u51 Z911 51),Z1593,Z2363⟩,⟨⟨(R u1 Z379 1),(R Z3924 u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),Z1745,(R u51 Z2613 51)⟩,⟨⟨Z577,Z4001,Z577,Z577⟩,Z1307,(R u6 Z1921 6),Z2791⟩,⟨⟨(R u71 Z729 71),Z4093,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3305⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3665,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z977 u148 148),Z1628,(R u43 Z2393 43)⟩,⟨⟨Z433,Z3943,Z433,Z433⟩,(R u7 Z1130 7),Z1800,Z2667⟩,⟨⟨Z619,Z4020,Z619,Z619⟩,(R u123 (R u91 Z1367 91) 123),(R u7 Z1962 7),(R u51 Z2824 51)⟩,⟨⟨Z771,(R Z4112 u127 127),Z771,Z771⟩,Z1497,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3817,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1013,(R u1 Z1659 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z468,(R Z3963 u112 112),Z468,Z468⟩,(R Z1187 u56 56),Z1846,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),(R Z4040 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1400 u27 27),(R u71 Z2002 71),Z2903⟩,⟨⟨(R u65 Z821 65),(R Z4140 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R (R Z2302 u61 61) u173 173),Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,(R (R Z4146 u112 112) u127 127),Z847,Z847⟩,Z1526,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1028 u5 5),Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u43 Z481 43),Z3970,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1200,Z1851,Z2736⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1407 91),Z2013,Z2909⟩⟩,⟨⟨⟨Z35,Z3519,Z35,Z35⟩,Z882,(R Z1560 u27 27),Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),Z1724,Z2579⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3988,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1275,Z1892,(R Z2777 u56 56)⟩,⟨⟨(R u7 Z701 7),Z4079,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z935 91),(R (R Z1612 u64 64) u160 160),(R Z2381 u112 112)⟩,⟨⟨(R Z391 u137 137),(R Z3931 u56 56),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1102 70),(R u51 Z1752 51),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z596,(R Z4008 u56 56),Z596,Z596⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1938 70),Z2797⟩,⟨⟨Z746,(R Z4099 u124 124),Z746,Z746⟩,Z1484,Z2161,Z3318⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3696,(R u6 Z262 6),(R u6 Z262 6)⟩,Z989,Z1637,(R u43 Z2399 43)⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,(R u71 Z1148 71),(R (R Z1824 u44 44) u164 164),Z2692⟩,⟨⟨(R Z630 u69 69),Z4027,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,(R u7 Z1974 7),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R Z791 u112 112),(R Z4119 u56 56),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1506,(R (R (R Z2272 u107 107) u112 112) u124 124),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4151,Z856,Z856⟩,Z1531,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1037,Z1699,(R u57 Z2505 57)⟩,⟨⟨(R u91 Z503 91),(R Z3974 u124 124),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1210,Z1869,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4051,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R Z2035 u56 56),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z892,(R u91 Z1565 91),Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3915,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z560,Z3992,Z560,Z560⟩,Z1286,Z1905,Z2783⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2117,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,Z957,Z1617,Z2385⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3935,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1118 7),(R u51 (R u43 Z1760 43) 51),(R u51 Z2651 51)⟩,⟨⟨Z607,Z4012,Z607,Z607⟩,(R u91 Z1353 91),(R u70 Z1946 70),Z2806⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1488,(R (R Z2167 u105 105) u122 122),Z3322⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3749,(R u70 Z272 70),(R u70 Z272 70)⟩,Z998,(R u1 Z1644 1),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨Z453,Z3954,Z453,Z453⟩,(R u71 Z1155 71),Z1833,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u6 Z638 6),(R Z4031 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R u71 Z1988 71),Z2891⟩,⟨⟨(R u1 Z800 1),(R Z4132 u112 112),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1511,Z2280,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4160,Z866,Z866⟩,Z1536,Z2332⟩,⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1045,Z1707,Z2548⟩,⟨⟨Z527,(R Z3978 u127 127),Z527,Z527⟩,(R u57 Z1225 57),Z1879,Z2758⟩,⟨⟨Z682,Z4056,Z682,Z682⟩,Z1429,(R Z2059 u112 112),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3560,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z898,(R Z1584 u127 127),Z2360⟩,⟨⟨(R u1 Z373 1),Z3921,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1079 u150 150),Z1742,(R Z2593 u122 122)⟩,⟨⟨Z574,Z3998,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),Z2787⟩,⟨⟨(R u71 Z723 71),(R Z4089 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2135,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3641,Z188,Z188⟩,(R Z973 u148 148),Z1623,(R u43 Z2389 43)⟩,⟨⟨Z427,Z3940,Z427,Z427⟩,(R u7 Z1126 7),(R (R Z1797 u107 107) u115 115),Z2661⟩,⟨⟨Z613,Z4016,Z613,Z613⟩,(R u123 (R u91 Z1358 91) 123),(R u70 Z1951 70),Z2820⟩,⟨⟨Z763,(R Z4109 u56 56),Z763,Z763⟩,Z1493,(R u43 Z2183 43),Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3811,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,(R u1 Z1653 1),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z460,Z3958,Z460,Z460⟩,Z1168,Z1839,Z2706⟩,⟨⟨(R u6 Z647 6),Z4036,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u71 Z1997 71),Z2900⟩,⟨⟨(R u1 Z808 1),(R Z4137 u124 124),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R (R Z2299 u61 61) u173 173),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R Z4164 u56 56) u127 127),Z875,Z875⟩,Z1544,Z2336⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1054 u69 69),Z1718,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,(R Z1237 u27 27),Z1884,Z2762⟩,⟨⟨(R u7 Z694 7),Z4061,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,(R u57 Z2070 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z919 u27 27),Z1595,Z2365⟩,⟨⟨(R u1 Z382 1),Z3925,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),Z1746,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z578,Z4002,Z578,Z578⟩,Z1309,(R u6 Z1923 6),Z2792⟩,⟨⟨(R u71 Z730 71),(R Z4094 u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3311 u112 112) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3670,(R u6 Z256 6),(R u6 Z256 6)⟩,Z978,Z1629,(R u43 Z2394 43)⟩,⟨⟨Z434,Z3944,Z434,Z434⟩,(R u71 Z1139 71),Z1806,(R Z2673 u56 56)⟩,⟨⟨Z622,Z4021,Z622,Z622⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1965 7),(R Z2830 u56 56)⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,Z1499,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3820,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1019,(R Z1661 u161 161),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z469,(R Z3964 u112 112),Z469,Z469⟩,Z1190,Z1847,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4041,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1402 91),(R u71 Z2003 71),Z2905⟩,⟨⟨(R u65 Z824 65),(R Z4142 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2304,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z4148,Z849,Z849⟩,Z1528,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z297 7),Z3866,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1032,Z1695,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u43 Z487 43),(R Z3971 u56 56),(R u43 Z487 43),(R u43 Z487 43)⟩,Z1202,Z1852,Z2742⟩,⟨⟨(R u70 Z668 70),(R Z4047 u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1409 91),Z2016,Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z884,(R u91 Z1561 91),Z2342⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3912,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1725,Z2580⟩,⟨⟨Z554,Z3989,Z554,Z554⟩,Z1277,Z1895,Z2780⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u43 Z2080 43) 57),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z947 u115 115),(R (R Z1613 u64 64) u160 160),Z2382⟩,⟨⟨(R u65 Z396 65),(R Z3932 u56 56),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u51 (R u43 Z1754 43) 51),Z2647⟩,⟨⟨Z599,(R Z4009 u124 124),Z599,Z599⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1940 70),Z2802⟩,⟨⟨Z749,Z4100,Z749,Z749⟩,Z1485,(R (R Z2164 u105 105) u122 122),Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3742,(R u6 Z263 6),(R u6 Z263 6)⟩,Z990,Z1638,(R u43 Z2401 43)⟩,⟨⟨Z448,Z3951,Z448,Z448⟩,(R u71 Z1150 71),(R (R Z1825 u44 44) u164 164),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R Z631 u69 69),(R Z4028 u56 56),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,(R u7 Z1976 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z792,(R Z4120 u124 124),Z792,Z792⟩,Z1508,(R (R (R Z2274 u107 107) u112 112) u124 124),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3470,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,(R Z4152 u127 127),Z858,Z858⟩,Z1532,Z2329⟩,⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1039,Z1701,(R u57 Z2506 57)⟩,⟨⟨(R u91 Z506 91),Z3975,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1212,(R Z1874 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,Z2038,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z894,(R u91 Z1566 91),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3916,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z566,Z3993,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1909 6),Z2784⟩,⟨⟨(R u71 Z717 71),(R Z4086 u56 56),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2122,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z163,Z3632,Z163,Z163⟩,Z963,Z1618,Z2386⟩,⟨⟨Z421,Z3936,Z421,Z421⟩,(R u7 Z1120 7),(R u51 (R u43 Z1763 43) 51),(R u51 Z2655 51)⟩,⟨⟨Z609,(R Z4013 u127 127),Z609,Z609⟩,(R u91 Z1354 91),(R u70 Z1947 70),(R u51 Z2817 51)⟩,⟨⟨Z758,(R Z4105 u112 112),Z758,Z758⟩,Z1490,(R (R Z2168 u105 105) u122 122),Z3323⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,Z999,(R u1 Z1647 1),Z2437⟩,⟨⟨Z454,Z3955,Z454,Z454⟩,(R u71 Z1156 71),Z1834,Z2700⟩,⟨⟨(R u6 Z641 6),Z4032,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1392,(R u71 Z1991 71),Z2892⟩,⟨⟨(R u1 Z802 1),Z4133,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2281,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4161 u127 127),Z868,Z868⟩,Z1537,Z2333⟩,⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,Z1710,Z2551⟩,⟨⟨Z528,Z3979,Z528,Z528⟩,(R u57 Z1226 57),Z1880,Z2759⟩,⟨⟨Z686,Z4058,Z686,Z686⟩,Z1430,(R Z2061 u112 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3581,Z88,Z88⟩,(R u51 Z902 51),Z1587,Z2361⟩,⟨⟨(R u1 Z376 1),Z3922,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1743,(R u51 Z2600 51)⟩,⟨⟨Z575,(R Z3999 u112 112),Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1918 6),Z2788⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3661,Z189,Z189⟩,(R Z975 u148 148),Z1626,Z2390⟩,⟨⟨Z428,Z3941,Z428,Z428⟩,(R u7 Z1127 7),(R (R Z1798 u107 107) u115 115),Z2662⟩,⟨⟨Z616,Z4018,Z616,Z616⟩,(R u91 Z1365 91),Z1952,Z2821⟩,⟨⟨Z766,(R Z4110 u124 124),Z766,Z766⟩,Z1494,(R u43 Z2188 43),Z3352⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3813,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,(R u1 Z1655 1),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,Z1174,Z1841,Z2707⟩,⟨⟨(R u6 Z648 6),Z4037,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1396 u27 27),(R u71 Z1999 71),Z2901⟩,⟨⟨(R u1 Z811 1),Z4138,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R (R Z2300 u61 61) u173 173),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,(R Z4165 u124 124),Z876,Z876⟩,Z1549,Z2337⟩,⟨⟨Z315,Z3906,Z315,Z315⟩,(R Z1056 u69 69),Z1720,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3983,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1269,Z1886,Z2770⟩,⟨⟨(R u7 Z695 7),(R Z4062 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,(R u57 Z2072 57),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3598,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z925,Z1601,Z2372⟩,⟨⟨(R u1 Z383 1),Z3926,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),(R u43 Z1748 43),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z579,Z4005,Z579,Z579⟩,Z1312,(R u6 Z1924 6),Z2793⟩,⟨⟨(R u71 Z732 71),Z4095,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2154,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3689,(R u6 Z257 6),(R u6 Z257 6)⟩,Z980,Z1634,(R u43 Z2395 43)⟩,⟨⟨Z437,Z3945,Z437,Z437⟩,(R u71 Z1142 71),Z1812,Z2685⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1967 7),Z2835⟩,⟨⟨(R Z787 u112 112),(R Z4115 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1500,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3375⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3823,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1022,(R u65 Z1670 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,Z1191,Z1848,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z656 u142 142),Z4043,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u91 Z1403 91),(R u71 Z2004 71),Z2906⟩,⟨⟨(R u65 Z830 65),(R (R Z4143 u56 56) u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2306,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,(R Z4149 u56 56),Z850,Z850⟩,Z1529,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3868,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1034,Z1696,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z495 u27 27),(R Z3972 u56 56),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1204,Z1860,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2022,Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z886,Z1562,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3913,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1727,Z2583⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,Z1280,(R Z1900 u69 69),Z2781⟩,⟨⟨(R u7 Z704 7),(R Z4082 u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,Z951,Z1615,(R u43 Z2383 43)⟩,⟨⟨(R u65 Z399 65),(R Z3933 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u43 Z1757 43),(R u51 Z2649 51)⟩,⟨⟨(R Z601 u5 5),(R Z4010 u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1941 70),Z2803⟩,⟨⟨Z751,(R Z4101 u127 127),Z751,Z751⟩,Z1486,(R Z2165 u105 105),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3743,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z992,Z1639,(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u71 Z1152 71),Z1827,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z633,(R Z4029 u124 124),Z633,Z633⟩,Z1389,(R u7 Z1977 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u1 Z795 1),Z4121,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2276,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,(R Z4158 u56 56),Z860,Z860⟩,Z1533,Z2330⟩,⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1041,Z1704,Z2541⟩,⟨⟨(R u91 Z512 91),Z3976,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1213,(R Z1875 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4054,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1427 u124 124),Z2043,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z895,(R u91 Z1571 91),Z2351⟩,⟨⟨Z368,Z3917,Z368,Z368⟩,(R u6 Z1076 6),Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z568,Z3994,Z568,Z568⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1912 6),Z2785⟩,⟨⟨(R u71 Z720 71),(R Z4087 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2124,Z3231⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,Z964,Z1620,(R u43 Z2387 43)⟩,⟨⟨Z424,(R Z3937 u127 127),Z424,Z424⟩,(R u7 Z1122 7),Z1773,(R u51 Z2656 51)⟩,⟨⟨Z610,(R Z4014 u127 127),Z610,Z610⟩,(R u123 (R u91 Z1355 91) 123),(R u70 Z1949 70),(R u51 Z2818 51)⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,Z1491,(R Z2169 u122 122),Z3325⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3797,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1001,(R u1 Z1649 1),Z2439⟩,⟨⟨Z457,Z3956,Z457,Z457⟩,Z1158,Z1836,Z2703⟩,⟨⟨(R u6 Z642 6),Z4034,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1393,(R u71 Z1993 71),Z2896⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2283,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,(R (R Z4162 u56 56) u124 124),Z872,Z872⟩,Z1538,Z2334⟩,⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),Z1715,Z2553⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,(R u57 Z1234 57),Z1881,Z2760⟩,⟨⟨(R u7 Z688 7),(R Z4059 u56 56),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R Z2063 u112 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3582,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u51 Z905 51),Z1590,Z2362⟩,⟨⟨(R u1 Z377 1),(R Z3923 u112 112),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),Z1744,(R u51 Z2606 51)⟩,⟨⟨Z576,(R Z4000 u112 112),Z576,Z576⟩,Z1306,(R u6 Z1920 6),Z2790⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3663,Z190,Z190⟩,(R Z976 u148 148),Z1627,Z2392⟩,⟨⟨Z431,Z3942,Z431,Z431⟩,(R u7 Z1129 7),Z1799,Z2663⟩,⟨⟨Z618,Z4019,Z618,Z618⟩,(R u123 (R u91 Z1366 91) 123),Z1958,(R u51 Z2823 51)⟩,⟨⟨Z768,Z4111,Z768,Z768⟩,Z1496,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3816,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1005,(R u1 Z1656 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z466,Z3962,Z466,Z466⟩,(R Z1186 u56 56),Z1845,Z2712⟩,⟨⟨(R u6 Z650 6),Z4039,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1399 u27 27),(R u71 Z2000 71),Z2902⟩,⟨⟨(R Z814 u145 145),(R Z4139 u127 127),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1518,(R (R Z2301 u61 61) u173 173),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R (R Z4166 u124 124) u127 127),Z878,Z878⟩,Z1550,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1721,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3984,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1272,Z1889,Z2771⟩,⟨⟨(R u7 Z697 7),Z4077,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,(R u57 Z2074 57),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z926 91),(R (R Z1609 u64 64) u160 160),Z2374⟩,⟨⟨(R u1 Z385 1),Z3929,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1097 70),(R u51 Z1749 51),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z580,Z4006,Z580,Z580⟩,(R Z1316 u89 89),(R u6 Z1925 6),Z2794⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,Z1482,Z2156,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3690,(R u6 Z258 6),(R u6 Z258 6)⟩,Z981,Z1635,Z2396⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,(R u71 Z1144 71),(R (R Z1820 u44 44) u164 164),Z2686⟩,⟨⟨(R Z627 u69 69),(R Z4024 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u7 Z1968 7),Z2836⟩,⟨⟨(R Z789 u112 112),Z4116,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1502,Z2264,Z3376⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3824,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1025 u5 5),(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨Z474,Z3966,Z474,Z474⟩,Z1194,Z1849,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),(R Z4044 u56 56),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),Z2005,Z2907⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4144 u112 112) u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2311,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
