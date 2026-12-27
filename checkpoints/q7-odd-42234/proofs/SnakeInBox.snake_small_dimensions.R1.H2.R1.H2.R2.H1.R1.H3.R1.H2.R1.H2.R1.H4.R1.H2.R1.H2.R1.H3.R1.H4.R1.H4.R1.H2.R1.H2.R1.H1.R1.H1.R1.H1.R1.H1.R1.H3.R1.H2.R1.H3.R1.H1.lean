import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2440557 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 15235342531) (lf 6913024067)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 1080969475564880040) (lf 7969930299079227113608) (lf 9150666052579048063176)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 114912858317001) (lf 16040911023)) (node (lf 125905424130211) (lf 9298023808194401697948) (lf 999920078253867162) (lf 140754468831452))) (node (node (node (lf 147339658756124) (lf 3244331) (lf 147339658756124) (lf 147339658756124)) (lf 15906250925) (lf 125358017388738) (lf 55531914428452)) (node (node (lf 101715094462601) (lf 109963242962996) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286629) (lf 13893198019) (lf 1941613)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 4501284810151336230954) (lf 14698569923) (lf 132507192074417)) (node (lf 1324083581899038754) (lf 140200686117051) (lf 16980353181) (lf 140203773386943))) (node (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 127008023060679) (lf 56631426072614)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819308711) (lf 15906480331) (lf 15906676909)) (node (lf 106113677893785) (lf 68723839311931) (lf 999917878962077846) (lf 811091)) (node (lf 252227970163589156) (lf 35738356260897) (lf 17114587351) (lf 141304224686273))) (node (node (node (lf 1243022086335799314) (lf 3285391) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 11215908654132681343016) (lf 43985364631560) (lf 136905372803303)) (node (node (lf 4093911069) (lf 126457259802696) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 14027448523) (lf 69826572574767)) (node (lf 12013854883) (lf 106115557187741) (lf 52232909905947) (lf 1153058409375531192)) (node (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 17248805025) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1613893) (lf 15369789635)) (node (node (lf 10671546515) (lf 105564391079976) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 8560262142083443753096) (lf 9150666052579047833768)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 16174948557) (lf 140203773452463)) (node (lf 99517413531813) (lf 1564735) (lf 1810525) (lf 139104060407996))) (node (node (node (lf 13691617436) (lf 3309873) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 47834058006599) (lf 130307766132933)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 1679437) (lf 68727060930637)) (node (lf 14966841503) (lf 103916399648923) (lf 52232641470535) (lf 132507057856721)) (node (lf 127004935774371) (lf 140200686117039) (lf 69825364451415) (lf 140203706269886))) (node (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 12819259543) (lf 14832738501) (lf 132507057823949)) (node (lf 864779649745649816) (lf 68723570860077) (lf 14564384921) (lf 1859795)) (node (lf 97318121824421) (lf 292768064666533920) (lf 122610245099727) (lf 17249018049))) (node (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 6241624093) (lf 1753174) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 13893198023) (lf 13503584176538181550126)) (node (lf 8338730055520019054755) (lf 139100906021045) (lf 4501428942383386017818) (lf 8523833435)) (node (lf 1400875) (lf 9445602263833815416992) (lf 14832771233) (lf 3260685)))) (node (node (node (node (lf 145138219417609) (lf 3277089) (lf 145138219417609) (lf 145138219417609)) (lf 7315234853) (lf 1459221259950268482) (lf 15504007331)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 1486237360290619458) (lf 15906463915)) (node (node (lf 6375596055) (lf 138553766936676) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 6107619411) (lf 62129789829200)) (node (lf 810742502202319010) (lf 69823350956079) (lf 1567320846287716380) (lf 69827176546398))) (node (node (node (lf 148439304618014) (lf 3162431) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 56630687948871) (lf 1062977070778040516)) (node (node (lf 7969822190145161560200) (lf 139650057355316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 7315529805) (lf 13429734148748914294828)) (node (lf 35736342732825) (lf 855787295844221082) (lf 51682885550102) (lf 9445818464107210014896)) (node (lf 11745419427) (lf 17114325179) (lf 69825364418639) (lf 17249067257))) (node (node (node (lf 12013723795) (lf 3277149) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 1035945575865450695) (lf 1071984270166999206)) (node (node (lf 120409073901723) (lf 125357211287616) (lf 120409073901723) (lf 120409073901723)) (lf 101167016493206) (lf 1695823) (lf 139104127590605)) (node (lf 3422855203) (lf 68723839311925) (lf 16711885001) (lf 2039929)) (node (lf 128105521160359) (lf 106115691421857) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 98966516727957) (lf 105563317338136) (lf 98966516727957) (lf 98966516727957)) (lf 132504104607919) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 14832345243) (lf 1966192) (lf 14832345243) (lf 14832345243)) (lf 12953526453) (lf 16040714439) (lf 16175194287)) (node (lf 29140078370853) (lf 106115557138589) (lf 121510733439179) (lf 68726792364093)) (node (lf 11745468587) (lf 6644359235) (lf 1153043565163249824) (lf 3211535)))) (node (node (node (node (lf 13423018121) (lf 3227943) (lf 13423018121) (lf 13423018121)) (lf 12684992683) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 252219172996694024) (lf 138549740404776) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824099) (lf 120410282221763) (lf 130857723248810)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 9150449853405299277976) (lf 6107586579) (lf 141303419363565)) (node (lf 1368103) (lf 11732417495893935505438) (lf 14832853149) (lf 572024230268092478))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 50029859659795) (lf 117660227125306) (lf 50029859659795) (lf 50029859659795)) (lf 846776247694688404) (lf 3984911095072614334532) (lf 16175177933)) (node (lf 10805829789) (lf 1548349) (lf 122609976533143) (lf 9445818463007429755056)) (node (lf 1035923583082487970) (lf 17114325151) (lf 14967070927) (lf 141304224751857))) (node (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 44535120453641) (lf 132506789404901)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 6375989319) (lf 69826572574823)) (node (lf 11208532131) (lf 68723570810909) (lf 1117012018962432152) (lf 140754200363192)) (node (lf 128104984289445) (lf 106115557171377) (lf 14967054545) (lf 3260675))) (node (node (node (lf 1252017190694215698) (lf 125354526933016) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132504104607913) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 12953526441) (lf 62127843434569) (lf 140203907735759)) (node (lf 10773132750418941878306) (lf 139100905971885) (lf 122610245066907) (lf 563017030879117372)) (node (lf 102816082649251) (lf 14161584323) (lf 1859683) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (lf 1417261) (lf 14161633475) (lf 6913024035)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 3959857203) (lf 8560226109437932765320) (lf 9150666052579048063144)) (node (node (lf 2214846491) (lf 126458467762266) (lf 2214846491) (lf 2214846491)) (lf 16711622809) (lf 14027448521) (lf 17114718415)) (node (lf 99517413499043) (lf 9298023808194401632412) (lf 999920078253801626) (lf 140754468831420))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 125358017413317) (lf 59380406452260)) (node (node (lf 119307280490633) (lf 1474612) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986916) (lf 14698537163) (lf 68727060930661)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 4501284810151336230938) (lf 14698569875) (lf 141303419363537)) (node (lf 1324114368627269666) (lf 12953575599) (lf 1135028616763637916) (lf 140754603065566))) (node (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 118211393151171) (lf 60480052314150)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 12819308695) (lf 14027432133) (lf 16980484301)) (node (lf 10805813401) (lf 33539064504365) (lf 999917328870719638) (lf 811059)) (node (lf 252224121671548936) (lf 35738356162593) (lf 14967038111) (lf 17249050817))) (node (node (node (lf 86321931657363) (lf 3309935) (lf 86321931657363) (lf 86321931657363)) (lf 11216124826914795126824) (lf 43985364615176) (lf 132506789404873)) (node (node (lf 6241394717) (lf 136352864600136) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 14027448519) (lf 69826438291535)) (node (lf 15235080355) (lf 139101174472891) (lf 4501428942933745877066) (lf 8523849851)) (node (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 14832836817) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 55530236715075) (lf 15369789603)) (node (node (lf 14429642899) (lf 109962437656616) (lf 14429642899) (lf 14429642899)) (lf 1482931) (lf 1663051) (lf 9150666052578913616040)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 16174948553) (lf 9372026984762097385646)) (node (lf 125905692598437) (lf 35738356244527) (lf 68725718605901) (lf 1153060608667254972))) (node (node (node (lf 385055) (lf 3178809) (lf 385055) (lf 385055)) (lf 1433647) (lf 56630151028807) (lf 130307766132901)) (node (node (lf 7969822190145161576596) (lf 131953475846196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 7315497035) (lf 68727060930605)) (node (lf 8191210140627843104918) (lf 103916399583387) (lf 51682885648454) (lf 132507057856689)) (node (lf 11745435815) (lf 140200686117023) (lf 52232909938719) (lf 141304359002353))) (node (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 963883583378350274) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 1572928) (lf 120409073885339) (lf 120409073885339)) (lf 12819161239) (lf 15906480325) (lf 132507057823917)) (node (lf 1335331) (lf 68723570860061) (lf 136903762043081) (lf 1859763)) (node (lf 101716168335525) (lf 292768064398032928) (lf 140202699612375) (lf 17248952513))) (node (node (node (lf 85772108734610) (lf 92369177608216) (lf 85772108734610) (lf 85772108734610)) (lf 132503030849709) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 10805813403) (lf 1785946) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 14966972619) (lf 16175194343)) (node (lf 1351717) (lf 139100906021037) (lf 122610379350227) (lf 8523833403)) (node (lf 1342097980676988962) (lf 1597507) (lf 14564335777) (lf 3293453)))) (node (node (node (node (lf 145140366901257) (lf 3178789) (lf 145140366901257) (lf 145140366901257)) (lf 7315365933) (lf 112713432342723) (lf 1859779)) (node (node (lf 18143619751945) (lf 126455112319016) (lf 18143619751945) (lf 18143619751945)) (lf 1532083) (lf 113813212455107) (lf 16040681643)) (node (node (lf 6375858207) (lf 139653278580836) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 5839151171) (lf 62129789829168)) (node (lf 1026915284316102818) (lf 69823350956063) (lf 1567320846287601692) (lf 69827176546366))) (node (node (node (lf 1433759) (lf 3211583) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 12027664488512367419458) (lf 1062977070778040484)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 6241755205) (lf 13429788191944442740780)) (node (lf 1297054836638056472) (lf 855787295844155546) (lf 119311441748119) (lf 8892402629997261095088)) (node (lf 127005338427555) (lf 140200551866543) (lf 69825364418591) (lf 17249067249))) (node (node (node (lf 14161207443) (lf 3342685) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 1035945575865442498) (lf 1044962122311188646)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 104465954029718) (lf 5436465223) (lf 139104127590573)) (node (lf 6644080675) (lf 68723839311917) (lf 14564270233) (lf 141303956185305)) (node (lf 128104447402121) (lf 141300197744829) (lf 140202699579599) (lf 3195139))) (node (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 10805813397) (lf 2031736) (lf 10805813397) (lf 10805813397)) (lf 12416622761) (lf 16040845519) (lf 140203907735783)) (node (lf 55528357437477) (lf 139101174472885) (lf 121510733439131) (lf 68727664902236)) (node (lf 102815948431523) (lf 3615931174303144902723) (lf 1153043565163184288) (lf 3244303)))) (node (node (node (node (lf 13423149193) (lf 3309863) (lf 13423149193) (lf 13423149193)) (lf 15906218155) (lf 112163609419970) (lf 59930162274341)) (node (node (lf 252219172996677640) (lf 139649252048936) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550824083) (lf 13758980291) (lf 130857723052202)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 14698602707) (lf 132507192107217)) (node (lf 56627600613411) (lf 12953575611) (lf 139103053766861) (lf 141304358887647))) (node (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 127007083520195) (lf 1892455)) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 14027432139) (lf 16175177901)) (node (lf 106113677910169) (lf 35738222026805) (lf 999917878962176198) (lf 1007715)) (node (lf 1384489) (lf 9371810785588751483038) (lf 17114587355) (lf 17249050873))) (node (node (node (lf 29138736029715) (lf 3195245) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 1946378261) (lf 139650862661696) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 7449731143) (lf 62129856897103)) (node (lf 11476967587) (lf 95507501207548606221221916) (lf 1794139) (lf 140754200232120)) (node (lf 128105521160357) (lf 106115557105825) (lf 17248805081) (lf 3285391))) (node (node (node (lf 1252047977422446610) (lf 126454038577176) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 864788446912544936) (lf 119310502109321) (lf 136905372803241)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (lf 12953526425) (lf 62127843418185) (lf 140203907735727)) (node (lf 10773348923201055662114) (lf 139100905971869) (lf 122610245001371) (lf 68726725247036)) (node (lf 11745452195) (lf 15235326147) (lf 6913040483) (lf 3178773))))) (node (node (node (node (node (lf 141841429446674) (lf 3277079) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 15235375299) (lf 15504023779)) (node (node (lf 118208171548823) (lf 98967321215016) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 8560262138234951729288) (lf 8855486620552901755048)) (node (node (lf 4228128799) (lf 136354072559706) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 16174948559) (lf 17114718383)) (node (lf 125905692565667) (lf 9298010295745849426076) (lf 990912328639266970) (lf 140754468700348))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 1630279) (lf 130307766132963)) (node (node (lf 119309428007061) (lf 117659824472116) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986900) (lf 14698504387) (lf 62129722662989)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 4501275802401721630746) (lf 981902380672499858) (lf 132507191877809)) (node (lf 96218610196643) (lf 12953575583) (lf 1826911) (lf 140754603065534))) (node (node (node (lf 5570224147) (lf 3195211) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 127007486173379) (lf 128108608643271)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 12416508055) (lf 14832771277) (lf 16980484269)) (node (lf 12953329821) (lf 33539064504349) (lf 14564384969) (lf 679987)) (node (lf 252227970163589128) (lf 35738221944865) (lf 17114587343) (lf 17249018097))) (node (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 11216124835161333678124) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 4093878293) (lf 138551887888456) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 14966989007) (lf 69826438291503)) (node (lf 12013887651) (lf 103916399665325) (lf 4501428942933745877018) (lf 8389615707)) (node (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 17248788697) (lf 3195149)))) (node (node (node (node (lf 13020446866) (lf 3178785) (lf 13020446866) (lf 13020446866)) (lf 7315267629) (lf 55530505183301) (lf 1892579)) (node (node (lf 14429708439) (lf 1376296) (lf 14429708439) (lf 14429708439)) (lf 12550840499) (lf 1486230763086635074) (lf 16040960203)) (node (node (lf 6375596059) (lf 131956697071716) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 1080978823360118984) (lf 1974385)) (node (lf 125906229469349) (lf 35738356244511) (lf 68725718605853) (lf 2089087))) (node (node (node (lf 647199) (lf 3277113) (lf 647199) (lf 647199)) (lf 3288719403) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 7969822186296669536392) (lf 136351522422836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 5436448837) (lf 68726792429645)) (node (lf 1318945) (lf 105015911211163) (lf 51682885648406) (lf 141303419314385)) (node (lf 127005338443943) (lf 12819325103) (lf 69825364451407) (lf 17249067261))) (node (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 1035941177416278210) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 117660629778496) (lf 102815008776339) (lf 102815008776339)) (lf 104465954128038) (lf 15906611405) (lf 139104396091597)) (node (lf 2617548835) (lf 35738221977645) (lf 119311441666201) (lf 1728691)) (node (lf 128104447402149) (lf 292766964886405152) (lf 122610245099679) (lf 9482770506747171700928))) (node (node (node (lf 98966248267922) (lf 98966247473176) (lf 98966248267922) (lf 98966248267922)) (lf 106114751783081) (lf 128107132035271) (lf 136905372803301)) (node (node (lf 10537361557) (lf 1867876) (lf 10537361557) (lf 10537361557)) (lf 11511056563710483300376) (lf 16040714443) (lf 17114734831)) (node (lf 29139809902627) (lf 139100906021021) (lf 122610379350219) (lf 8255135803)) (node (lf 1342104577880981547) (lf 4765294659) (lf 1153043565163249872) (lf 3326221)))) (node (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 125907571876035) (lf 1859747)) (node (node (lf 252219172996694036) (lf 131952670539816) (lf 252219172996694036) (lf 252219172996694036)) (lf 1466531) (lf 120410416455883) (lf 15235375275)) (node (node (lf 3468267126628559306774) (lf 131956831289446) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136902151184537) (lf 5839151123) (lf 62129789599792)) (node (lf 1026919682631049378) (lf 69823216705583) (lf 14832853197) (lf 69827176415294))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 12027736550504854511682) (lf 1044961022799544484)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163571348) (lf 7315497029) (lf 16175177957)) (node (lf 1297071879269629980) (lf 846779546229620890) (lf 122609976631447) (lf 9445818464107209818288)) (node (lf 15503515811) (lf 140200551866527) (lf 12913148743045081579550) (lf 141304358904001))) (node (node (node (lf 12013756563) (lf 3211615) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 131954281152576) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465551376534) (lf 6376005711) (lf 9298240007367613317292)) (node (lf 3422871587) (lf 68723839311901) (lf 16711884953) (lf 141303956185273)) (node (lf 101716705222821) (lf 106115691323553) (lf 140202699579551) (lf 3219847))) (node (node (node (lf 47830433718291) (lf 117657945423896) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 12684894365) (lf 2064508) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 8781650092566125297862) (lf 132507192058063)) (node (lf 55528894308389) (lf 139101174472877) (lf 121510733373595) (lf 68727664902204)) (node (lf 11611234467) (lf 13356277955) (lf 1153043564894748832) (lf 3260687)))) (node (node (node (node (lf 368669) (lf 3162411) (lf 368669) (lf 368669)) (lf 11879686309) (lf 1026932878649893058) (lf 59380406698052)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 14698520779) (lf 129757540335786)) (node (node (lf 14966595743) (lf 136355548954736) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 14430134467) (lf 141303419363561)) (node (lf 56628003282983) (lf 106115691405487) (lf 139103053766813) (lf 141304358887615))) (node (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 118211393167559) (lf 60480052543558)) (node (node (lf 50031738707987) (lf 125356808634426) (lf 50031738707987) (lf 50031738707987)) (lf 12416606375) (lf 13758980293) (lf 16980484325)) (node (lf 10805829785) (lf 35738222026797) (lf 999917878962176150) (lf 1007699)) (node (lf 26940786663461) (lf 1581121) (lf 14967070879) (lf 141304224751809))) (node (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 43985364631620) (lf 128108608659657)) (node (node (lf 4093878299) (lf 1638472) (lf 4093878299) (lf 4093878299)) (lf 66524816023605) (lf 7449862223) (lf 62129856897071)) (node (lf 15235063971) (lf 106115557187765) (lf 52233044189211) (lf 136904768684216)) (node (lf 128105521225897) (lf 106115288670369) (lf 14967054497) (lf 3350935))) (node (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328744) (lf 128107668971721) (lf 132506789159081)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (lf 16711688377) (lf 1513254010252525640) (lf 17114718439)) (node (lf 95119098552483) (lf 7084401006900703232156) (lf 120410684874907) (lf 141304224653533)) (node (lf 12550791339) (lf 13624729795) (lf 6778806339) (lf 3195157))))) (node (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 8338874188302428700867) (lf 1876195)) (node (node (lf 14429659287) (lf 102265856147496) (lf 14429659287) (lf 14429659287)) (lf 3557187603) (lf 8560262142083443769480) (lf 9150634525732254580904)) (node (node (lf 6375612447) (lf 138553095848026) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 14027432137) (lf 140203773452495)) (node (lf 125906229436579) (lf 9298023808193998979228) (lf 999919527894007962) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 56629748359235) (lf 128108474425541)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 981897982156300482) (lf 62129722662957)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 1761367) (lf 141303419347177)) (node (lf 11342766243) (lf 17114341567) (lf 52232909938767) (lf 140754602934462))) (node (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 127008023044291) (lf 128108608643239)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 12819259559) (lf 15906513101) (lf 139104396091621)) (node (lf 12953329817) (lf 68723570860085) (lf 16711885015) (lf 67076786634802)) (node (lf 252227970163572744) (lf 292768064666533936) (lf 17114587295) (lf 141303956250817))) (node (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (lf 11216124835161333661736) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 6241361941) (lf 139651399532616) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 16040730831) (lf 13503521126143398363182)) (node (lf 15235113123) (lf 103916399665309) (lf 4501419935184131276826) (lf 8389615675)) (node (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 14832836769) (lf 3244301)))) (node (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 1459208065542299714) (lf 15504007363)) (node (node (lf 963857191877664914) (lf 117659019165736) (lf 963857191877664914) (lf 963857191877664914)) (lf 12148170915) (lf 1486237360290627659) (lf 16040960171)) (node (node (lf 4228112407) (lf 136354743648356) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 1728595) (lf 62129856946225)) (node (lf 125906229502117) (lf 69823350956091) (lf 1567303803656044572) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (lf 3288719399) (lf 56630687883331) (lf 130307497435301)) (node (node (lf 7969822190145161576584) (lf 138550545711156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 6241787981) (lf 68726792429613)) (node (lf 35736342749209) (lf 855787295844221098) (lf 47834259308566) (lf 9445818464107210014928)) (node (lf 15503532199) (lf 12819325087) (lf 69825364451359) (lf 141304359002305))) (node (node (node (lf 10403111059) (lf 3195229) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 1035945575462789314) (lf 1071984270166999238)) (node (node (lf 120407194820755) (lf 119859653066816) (lf 120407194820755) (lf 120407194820755)) (lf 104465954128022) (lf 8707854109071898132676) (lf 139104396091565)) (node (lf 2885984291) (lf 35738221977629) (lf 136903762043033) (lf 15168323762)) (node (lf 128104984289447) (lf 106115691421873) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 98966516703378) (lf 102264782405656) (lf 98966516703378) (lf 98966516703378)) (lf 132503030849705) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 12684861595) (lf 1884262) (lf 12684861595) (lf 12684861595)) (lf 11511308769138242289688) (lf 14966972615) (lf 16175194319)) (node (lf 55528894275619) (lf 106115557138605) (lf 122610379350171) (lf 2072701)) (node (lf 102816082665643) (lf 5033746499) (lf 999920078052524192) (lf 3162383)))) (node (node (node (node (lf 11275534473) (lf 3309861) (lf 11275534473) (lf 11275534473)) (lf 11611234469) (lf 125907840311491) (lf 1876069)) (node (node (lf 252215324504653832) (lf 136350717116456) (lf 252215324504653832) (lf 252215324504653832)) (lf 1466515) (lf 13893214411) (lf 130857723248842)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 6107586627) (lf 62129655382064)) (node (lf 1026919682631073957) (lf 69823216705567) (lf 16980353243) (lf 69826371108926))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 113812943986883) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 1523770) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 7315628109) (lf 16980517101)) (node (lf 88521357631641) (lf 855786745484361882) (lf 118211661586583) (lf 9445818464106941382832)) (node (lf 15503581351) (lf 17114325167) (lf 14967070935) (lf 17249067201))) (node (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 44535120453701) (lf 1071983720075411622)) (node (node (lf 981871590655615122) (lf 136352327729216) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 7449747535) (lf 1957999)) (node (lf 3615787041520735256611) (lf 68723570810925) (lf 136903761928345) (lf 140754200363224)) (node (lf 97318121808009) (lf 141300197744801) (lf 9371950412022486253726) (lf 3227907))) (node (node (node (lf 47830836387863) (lf 119856968712216) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 14832378013) (lf 2080894) (lf 14832378013) (lf 14832378013)) (lf 16711622837) (lf 1712209) (lf 132507192058031)) (node (lf 55528894341157) (lf 139101174472861) (lf 122610245066955) (lf 68727664771132)) (node (lf 12550774955) (lf 13624713411) (lf 1153042465383121056) (lf 3293455)))) (node (node (node (node (lf 630813) (lf 3195179) (lf 630813) (lf 630813)) (lf 12685025453) (lf 125357748953282) (lf 59380406698020)) (node (node (lf 101715094462613) (lf 105565196386356) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 120410416439491) (lf 130857051963562)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 2287666513556575436826) (lf 14430134419) (lf 132507192074449)) (node (lf 56628003266595) (lf 106115691405471) (lf 16980353229) (lf 141304358756543))) (node (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 127007486189767) (lf 60480052543526)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416606359) (lf 14832738507) (lf 15906676941)) (node (lf 12953329823) (lf 35738222026781) (lf 972895731106496662) (lf 1007667)) (node (lf 31338833174565) (lf 35738356260913) (lf 14967038159) (lf 17249050865))) (node (node (node (lf 1243008891927830546) (lf 3211631) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 62126769446953) (lf 40136872591368) (lf 128108608659625)) (node (node (lf 6241361947) (lf 125357748158536) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 4058707078566841499718) (lf 69826572574799)) (node (lf 11476983971) (lf 106115557187757) (lf 51133398278171) (lf 1153058409375531192)) (node (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 14966988961) (lf 3178761))) (node (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (lf 1080969475564880044) (lf 128107132035209) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 1513271052884099148) (lf 16040911055)) (node (lf 99517145063587) (lf 9298023808194401697964) (lf 999920078253867210) (lf 141304224653501)) (node (lf 12550758563) (lf 14161600707) (lf 6778806307) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2440557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16942e7852d15df14444754ae785f20a4c16681af11de06644dc807315ce2374216864115db1d042974ae785260be41668ae70dae06bc47786d911e209e433e8aeb8f96142c39b4ae785f20a4c16681af11de069c57349a385f20a4c1ae89a295cf0a4c166819915ce16a4475863f0bf22aea574c4190c612b9e3c8873b0e7a18fc296819900e60b4a4fec337065e03bc4aa46cb8d9627f2572c7750ef61d943b3858911d622dc57280d1129d2b962c085830e9a148c4b9833695c7187c31185fd081d2b860d782cc95bf06d416a4add8afe089c077896d00512b6e216853095b316cc3ca4a5f8c22297a56bc73f054526762cf899c95ab0094013837c95a704a41dd4ad1856e0acc07c806a959f0e9404182ce959b060431946fb8df60ecc3d24acb8cf60c043ac4ac98a96273a563c66d0c712b161dc87a69587146c2c04ac1824a150a3f7c8670fdd2afe14182a2957b097c38b4abb92b61d3a55cc2c30eb52ade3b188628d2b1a5419b4ab585f20fa2559c29701a92ac63b18772955f0a4c3a74aad86220f7a555c9490e9d2aa60ba82a6954f1b5c3c94aa58f7617d2551c28d0e9d2a863dd8756953f18140c6865f0c692a761c78792953710b44f74525800e002c2924a998cde1ce254bc65f0c611fce3f98030952b1a843b94a93885a14ba548c6590c612a3e01887f510c2201403c4a8d87de1232545c28b0e9d2a1e3b38a86936b1d9c4da4a898d461dca543c3470eed2a1618180ae92ef18544bb4a8382ea2602540c1750c41283e2a78a0e94ff1b5c3c84a7d8d42187253dc54b0eb929e636c879094ef05d41514a75810e0bec0574a738c1a1a5a538c28b14df18143a74a6d86721dda535c25f038929a612f871294cf16242f94a658a460352531c30105a129860da865694bf06d43294a5d8b2e1e1252dc2f714b30a2c1594a57885a190252ac2f107d1294e206861c94a3144c3e74a4f8f7e1e0204ac13100ba02523e9c8690fa525364a68030949b01741524a4b85ba0a0c19d82a28fc706bc16a47d18fc600823e7c7d10f9d2926216852a90c70d443bb46e780621b9c3fb885710c5210e433884287030fdc25e842086ff0e04011837e93f314244fc4a47835e07924ccc3771331291637b81b30ca1290e17c82cc948329042cf86d10f0129064d88a3c947f05142d085f0947b1e043c185a11331285e2248a169477132420d4a398a3a111c32785430dee1bd451bc08d007128d62648420945f1bdc39b4a2d945a1b443698a2e9467181431a4a31945a1b3c3668a2f92b200a41bb8784945b1e043c1837512b128ae007809a88d714f4235854292b316744ac4a29874e1e9a513c311028e02ba512c5530be9288e1b982b4944310fc3274a1f8b7e17b24e9c0f7099a274a50ec1a705a1286e14582b6943316fc21e8540942f1bd43274a15851a257a509c1b505a128462f080ae941f0c3c3ad4a0d8a9e1d724bfc30312fd20d601883990fea218441a4a0b885a18f2504c6070e9d276630386b50c65268626a89d890b30c144d047f990b21f7601887dd0ff1281e1a38322940b1d2c34c49d58a362752501c3f50899280617b875c93ff0da43c449fd8d9200a24fdc6e30f2127e6364873893ef1b344e949f5874e26924f9c42d13e31b644f7c5fb0c7927b62fd864093d717ec36c863e93730e6c4dc49e9835e19424b3c29312cd279e12f81c693cb174c38387a293c711043274997835e265a4f0c5470eb5277e125803893bb151c4edc2f70eb5276626b879093af0c243ad49d58b6e14f24e9c6cf0051274636c8792939f19e43ab49cd88821502403c867100d272e33f899493931e5426e8792938f0ce43c249c5851a0cc2404c8691011270e3518980938314ac26d8790937f1b7c3c849bd84f20f9a4ddc369066126e614982ce936f1b843c949b586821dda4d9c36312c126c63698028935f0c4c3ac49ad8de61e924d5c4470a8526a61848758934f0e8449f49a585160bc416749a3831a0aca4d0c27907d1267e2528586933b1684014499b8a8e261a4ccc3750051265e14582f305a12656186875c8b97172c2a147db8fb603024c9c42b0c7926462fd86209033219440c498f85fa1d624c6c2fd0eb5210635e87829047110432947f190ca21023eac0310faa1fc22d3c5110b4e10c429547d58faa207c0f547db90161f6c41181ea93170a2c17b82d0931319844c3c7c50ead261614183470545260e2648028930317ec30f497f8aaa1d6a4b6c4bf12d925f631a863309961b2c014497b8c6a18cc265841a92f313c44ba497783fe1a7a4bac24f007125ce252897183fe00324b7c19902d125b6260878086531d3419485808f571be43d587a292d705ac31b496981a616024b3c3b106612596266869692c70ec43d4496185260cc24afc60d0e9d257631b86310cea06424adc5230a4200324acc59b0051255e1b6894292ab1a6434f8227098200a24a9c3b1065d2546149832e929f1c143818038929b1fc43f2c0210faa1f923e7c7cf0009252e30984a50d39252630989478c2a00324a2c00500421f3c43387e292871b1436180289283128c2e7857e927f0a341ae8330927b1d2c494493b8d4624e61a88774926f110429d4935800a00c43e988690fe124ce3f8803092630fec1fb8696925f147428f800c925b06a4329492b810e14fa494c1af0ca5) (q (ReplayFast.packedGroup 6 0x307e30686bd0cba307c34c4c4187ee12f420e4ae3907a1f940b98ae2987f2f4c3a74b0b8c0e2c2c30386370c661c743378c3d9262106a61dc55d064530e62ab886497d31fac412834705062fa25f6c6330c6e19cc20d4be9930a2fa45f641eb8dc207ac3f58824986f1fac0ba8c3590ba1ac2619c425008930c632d875c93c3155c4f04a85810e153c5424c2f86061d72616c295001930ae2a5893698530b7c52683430fc9309e1c78b9786762e5a5aecb5d0b09305660a857e984b1ad43184c238c6e308642d869c983f216c3194c1d8a46306e14b874e98330a5460bc6150e9d3056091858489b7003c26d4c13852e0a54608c4a50019303e0db8656981b01d43e985130e8e0fc61f8852a8917122c34b4c0b83620b32602c28318092fb65f68324981319744f14c078d7a1e22602c3451609300e25b87e498031af431b4a4d85060d145264bff86921dd4103832097fb0e5c1ca893289b7268426d846090af1abc42b4bfb864615743ca4bf991de1b6447840438212010c0604bf7846207125fac10f020a02625f4c10b17d12fce11a81ea970b0a0c1a38a870eea12dc1a18b0710a3163c3ec885090a712dc2c7885317620082102cb8500bd01e60a7820503d50116298852b008a01e25f8c66d131d2fbe303863697db05b40f54beb957e0d0c4a2c16d12892fa61418343054a1f6401f880b01811d7e33c875e938316c44e04be78b6227ea5f2c1eb06492f8e306865697c322ac36c88a897bf198c4f14bdd8bfe17f43e94bdb808601ea5ecc25307cd2f5e303863297ab057c1004bd3852a0a5c0064bd1810e1534220853e979f112401c4bcd816616025e5c233047207025e4c6d911a52f1e28d8adc978b18540fa86989787003c0e24bc18ffa24ca5ddc6050d6a2eea5dfc6070d8218da231c00f08c52ef63028bbb8cb218ca5dcc175157d2ede0ba8622976b247c36c891895bb1e143c08add0b0128f65bf859b0b3a28f25d9c6eb0c9d2ec6170834385060d0a5c0c54f17012ebe468865b11a5146628c87d6975b0e3c3ca4bab810e14f25d4c5170e8d2e9e0ce819b12692e9631a8631044a06425d1c25f078d2e8604382ce86870d0c5cfc17105452e760e381c5029a068a5cdc25f0e292e66204816b14652e5e12f82d9078d2e5618a8760972713c42254b918c0a196c3274b8f872e0e544a64b8d8e960b3a5c5c6610eb12e263ad82fd060621c25c3c0bd12892e163ff87e6947b250c51e4b8385061d1a5c0c3150eb52de65bc80be96ff1e043c28b7d86ee250a5bdc29503712de6404893296ef2ddc17382dd11092dde44482e1113d21a619d886891771dac3b488ba96eb07c434d4b738ba62dc62ea803896df1394277848696db07fc4fe4b6b85d6003c0e34b69849209340b44b678366195a5b2c1ff16261a625b1cb130d2d2d8601b84eb0d3e21841004b5f8cc6193a5aec12301a92d6e30a8b59851e1d3a5abc71d0e4e1a5a5aac7670ec6231a5a9c127011d2d46307864e969f022c1674b4d8eca1d9c45d4b4b84fa088410a869896931d9c54387730d46229a5a3c6510cae11c43454b458d2e218436a4a77801a057c1664a418d3218dc42dc15b10b528e60ba898494630adc15a822303252786333875c90d30a0c16c8a7690cf129420348658ce61d72430c69704361a7a42dc2170321215e0b98980909f183c51c48458f86290241cc7b113c1008641c80208063215c01847e990c21fa23ecc8610fb1001643080048faf21943eb481590ca2052401c86510051ffe43287fe8fc321943f0483190d2216a40fc869109d207643488448ffb21a440f47f790d21ff23fac86710611fb6433881c80631fdc01847e98fea00c2010c7ed00411f9e3f380208fb31fa401040058fb200123ebc7d700091f063e08a309633181c58c409585b602524d7c675135d2b7e14a8ade959f0bec56749bb851a26ea522c611148928fe3e18a3e96871d8c49c4b418ec61e4a53dc67314f52cfe33a875c967b0a4c5704b3b804e0e1a59cc015015d2cde251857e8a0314042404b358892195a599c5f30bda051c2ac4b3189461a5a597c4f309ca1cda596c73109ce1ce2595c4a30c1a1bfc34b47b587361ed2594c015090d2c9e25184f4964b00540584b23833210943294b218d1e18ca58fc5a911d52c7607583e29637106431c4b198d7e1a5c25e8630962f048c1984b158a2223a24e9c78313a61e12589c6b90d7600a2588c9430f052c3e0fb832e961b039c3bb47ef8fde00c2576c42d15d92c2e26486368823118423183ed08212c261ac8776960f01741ac82a4960b039c15247eb8042215c3f54b038b5214442954b018e9a0cc22f5c5eb0e712bfe3b1877495fb17ec47647d38fa60012502ca05065d2be60b58af8907b21a441e416182c2057c1974afb8dfa1ea257cc6a10c712bde0ff832e95eb0a341974af3882a18c2578c51b0e9d2bb6576863c95cf19ec3ac4ae58cea1d62555c3390ee926ce3518712929319fc3ae47b58f6a23a417c8293059a26e404581a7125e2aaa3dacae711ee0be414982cd035e23bc0cc89b900e61ed446e842d15b616943d486d70c851ed657388f705f20a4c16681a7035626e40398af1023e049c044896713661ea43d3800d06720d841af88f50f6a2b9401488f10d421a8c209894911da19dc3184af180722bc44a787a895e3) (ReplayFast.packedGroup 6 0x2eca619c3570d5e1dd25f8c5ff050a1d1a22bc5fb0db2115c31e49eb85ee0b3222bc7630db21e4426c84570f2627ac08985fb0d461c443f788490c3a136425684fc97731f945d844578db217ec351871108ae18724f5c23713d52ec626c8b85822624ca526c1af0602078a467c05b050e0a92429c7c717e1136e1a28b890e1a29345dc84db11e62e1442944db86361dbc1bf87cb11e61c3426d885385c22a1c60283470ed61dd45d88c2910e6152447488dd10a630d44674c298aa621ca26dc76b068e1dd43508bb109b6142c337872f0dae30d43c84bb998522e2418d83450ede29341bf87cb068e0e2461e8c33177130f66278c29987a2e2418d83450ede29341bf87cb071230a400d8c5098ab051c0584c5186fe21cc17d814707ce02c410f80f9070930a618d876f18520dfa61ecc3d11e531162d689fa987b0c6c1a2876f149a0dfc61e84db9762136a61ec091002e0d1c5c4876b150e1dd42c486a1187930a65c487cb0a160d1c3b58a870eea162435085f7028e005c61e4bb990fe21e41708bb894eb1bac3284a4d868a0d1c1c78b890e1a1dac5268c531852235a526cb890f960d141a3838f071229d46278a4d188a2ee2627c345170b0d1c16f8bb911d929d65c487cb07122e1453a4c4585ae0b841f1814710fd287e2828a1e987b1f2c285866f090e17dc39c872f09e204fc61dc27100712e165c482df068a26141a1816b13b2136e16f876b11e6237461a8791150e2e1426d8a3e93b319bc4ec4c33828e0bec1f3821f070a03f407c85f70162142c00d4c278a1217da526c8d1149a21e21a2cb8911ea1efc1c7834511952f6613b87349713004c44647ed8ed61e520f5c15302f5004e00981eb171223c45ec83470ed60a0c543877518961fb419186a91827037c4284bd997122f642aa8547175e1dac43988e90b522e125f4c74f182615fa5f2c6a30ee92f661c789c711952e263b58b890aaa23c43ca8be5175f0b7c4394b898ed61e545ec876b068e1dd43518be5184e1dac53c82df05ae2e243ae87c9175d2f963b583470eea1aa45438c4b180a26fc5c74bd98ed61e541c789c711a907ae00981eb17b11fb61a3876b050630ec54341eb986623cc1a3876b05060b84543877518960a8c5a58c050d5205b43f6832103d61e4a3f6cc0505060d1c3b587d117d21fb42ae8be4986b2a1c3b583470eea12dc1708c05171e16b44294bd9802630cc479876b05c21e545ec879098670d1c3b5891d05c230a65dc8bb1150e1dd46028c1f896e30363f58c3497b31b7c1a183470ed62a1c3ba8c050d522e3a51fc58b0b1a2e3a05ec0bd016e017a467c5110ed614ac3c8842d08523112009c0131119211612b83c68027004c51f884517b2169418d87bb11e230342a38551183e233c61388cc983f165c3c0878515aa089c1be80ef01ea13862c185f309c21432606c8f10f7630a416c82df1711233e2d48c27119d2dfe07a822706f91fe63fc85b4947f28fc5bf4bd9923e309c46c4bc787fa13a42254b7f98aa309c4654a3f8026211642288f4938f1f244c648458f920d123f0c65b131d1f563e485511319004e3b582830026226444b88950fc222241c7833b0f2a2d2c3c989c90dae1b64449860d0faa224435e869903d20c823eac33b0506292c190832302de05dc3ea47e180260ddc44c4787909213f21bbc7c3068b2dfc2d08376863b170c2df8038802731440098c0d11e223d418e88f3003628fc422876b11ba0d143c989c70b5a0b843b5879311da271c4758bb91342165c19c87870e210d165a584dd0fc216bc1708bb111da2ee449983450fca1a942068bb68fc3169447487e111d52d2e3b58395136d26c636889b0947f16a451f4a7590e629360a382fb07c51e1e3508786947f28f4475431d8ed61e543c886df063a006c42289c791d223b4526826510e50c76422876b0f221b7c36c86d70f2a0e541cb831b11de23b43f98c3d149a200c6194265828e29d2009cc51181a004c2d2826512460c7447e8545147e0dda3f0c597178d0c762d48a3d1209099647a826506390dde5bf8b1106eb0dd44ce431d85c2169418e8bb9067223a42a28a3f16210c7642288ec84cb16a4170826511d623b42cb89c684cb28b447541c3838e070c117826480271154606876b11e20ddc49182e10f2a1e441c48397072a1b5c36c86df0fe624cc48c87e11032183418e88810026051c17d8bd917390dde3b58c4f183e21fc0a387950f220e2436b86d905f60f8c48b860d07ce0ddc4aa823d1695315e27e80211099307e3b587950f220e2436b86d9183d211642083771089307e1708873183e051c47682fb17720ce41f14c4f8ed61e543c886d70db21b7c5268c1f11d9293616f8a4d05060d0c5fe8c4f171d271e4e38bb89813181460447d5821a1f5261ec60d0cae193c0db81b50d161af434c885b040218dc0138c3c98ab1dac5d688d494eb152453a44b5896a118a606cc0d18a33144629c2e105b2235a628c8f1185330a4465833b1745307e60f88ee98530e3c4654c0d8f8623d249bc545126d0c7617082831852313c488865d0ca2193c0cc8425063a302447f431d85c20a0c29585310e8230340b68157063a0a8a627c1750d4a0a9c30f805b17b9313631e87410a55302e14a8c0a98970d24624c6ab0ee9311e1198239038931161ca83970dcd310e301819b0c7d))) (q (q (ReplayFast.packedGroup 6 0x1ce26f0c9990f15377e09280569bbb14342f64ddb842a09ea2efc5df028a2c4c39a4dd98356290a6ebc1a903c537560db86509ba713bc4ef4dd191821a8c45e4dcf809e03526e6c1ab0599372e1808dc9866e057c0dc4dc5876e37126e3c7030f45371638287a49b87121424384c30841370635086969b7f04944bc4dbd802a079a6ddc01503c9349e126803897ff023429e4345853a0d1226dc29d09b5004e0dd8012882f184c20b4b4f852e2d3a26dc1bb09b52fee3b58bfa97130a745c44b0b8ece2ffa249c6b51615105e2498416973f0b645cf4c4b8ece312a5b0c4f316c1344637b8d10988b1da46224b678c222d9a641c6151a4d2f6e17c8c8292a70a4c4a9410982122f6a5eac24517a935f62748d7c99f7056c67d4a21944200e2671c04f19c536e60c8863698730c0c61c436386c61e126dbc3890f2536d6003818715a136ce14c874e9b63016c1534d79936e35e26d7c00f05ca071a6d6c29307620b326d5c28b010e0bd41684da985162b446a680071a55369e00480d4990b1d9c6424da586160ada6d1c2f3056536861498a089b3f056c0c94d9d83fe1a622e5c51b0b95366e0d382cc9b33001c0374d9785ee1d62131c3c9079a08c41314d95800e05645684d93801610820a6c5ff029a187a6c8c6e5168208dc6c34d8f8f7a26326c6c20d04260f326c5c20b04c536260c982b29b0f17ec31f4d858606023a6c1c28b13d536060ac819295e30a4c5784d7f8d4e1f426bec3fd089935ee35b87809af31b8438a496b8d4225aa6bbc0e3079135d62888d738b5229226b8c58d0b161f926b7c00701a935b63ca8d6b821e14b26b4c6d707122d026b3c3530eea08341e64d658ec61e5212ec25704b92dee1678b7b05a5358e32d87589ac314843a74d5f885a190a624c3531891357603b85b30a59356e17c8ae092d3148c4b44d59830e0ae24f3c00f05ca279a6abc7630f2135563b383410ee9354e3a6851f00d60ae226ac4d509ba1c426a8c4a50afd2eb63b58bac9253197c4944d4f84be0f320e8c6570c9e07443454d4d856e01245684d4b880211326a4c20d078d351e350870f0f120ce41e34d4585aa07441674d438d6e293a6a0c12f07912c36069833495af0d641558ad7161934fe3a582f9059d34f61fd84209a77034c2c24d398b4a292269bc4290dbe1cf43c84aa985c22aa269ac0311a67206c0d044178d7e105c34b84f1080d34c61cd8d2f01da24fa697c2f1056934b613c873095eb0da457a4d2b85a232c41674d29801201aa693c1ff0d39347e15b82b301f2347a692c28d0566348e1b2836700513486147860b056e0acc319863501f2132c68fc227005126de11889b69a3b19a44ca4c678ee61ddc354834b0fa114c6626852b0a621b8c3a085130a2a319a68dc6190d61346630586369a2f133407e80288a33145c28c4d159a2a16844ce89f706d61e0a5bcc5690ac6042c06f8b789a2b1e143c0836d13ed344e4a1837b0f09344633281ad0ca1343e3568a529a1b0eac3d34d0b8f26272408382331265342628587cb0bed2d4e0298b529a0f1d3416682d1024a023a036c04d00d9341615b804d15a1097612e894c9a0703f407883329a031da42d4879099ff087c13f4cfd81de035267dc217040133e607983e4970b13545c24cf78b660e4c3cb448f8f5a1e021f9c48f07e533d617c839b167933ce0b78285054d33c617c82d299df19e466d4ced811a0b3a675c30119d319ec3b049878cf6261a673c60d0e023202672c76d0b522eb2653c00f08c6329c22f4ce3823e023a670c11f01ad1c6e38d85f299bf19944f44cdd8f76336e2a8875682e709640b981c099b317942c04cd786aa33562c6877699a716bc3ca4cd1811a0b5202ec35900ba0aaa64dcc9b0371333e11f83e69937093464d4cc98a223322666c3a5011d332e20585fd0c4133262d4852c998f1f7c0084cc58ed216a43ca4cc38f8a1d62660c7bb0f0129363348a4c997f15fc65ec4f30d2d32ee38185cf0f51041e08281070f2932e6120827e996f1ea438e87a6996b0bec04389b89967021c2a489d49963092c0dc4caf8bf218fa656c7670ee932ae3b589d0995305540a682a29803181c6004ca789a613fa652c57b0d352e7e1a68b9e99470d34151820984120f1a650c1fd066d327e40a817a993b136431e4c9b848a1a6264cc1fd07660cda64bc351078d25160b88944885316c4214852a992b19a43ae475f8f8e1d7a27ec9a109f92ede3568bb709661dca649c03f017d31561ab8c48905f155462a435b8fb220bc1ad4c9186ba0cba647c3a70f4932363e18a5c99170f2c07083c699131eb43d149bf8b6226fa643c5bb0f4d32161a38774990706ac1d182d2990307f434c4a9d8ed62a725efc6eb17bd31fe082894c98fb051c1f44c7b82ea187a63cc5c50f5531de2a389d78f92275a63ac5fd0bfe1f3a639c1e303ce08fc13f4c71862e1d6a637c25f0381270e0ba89c298db097c36c871298d7151c3ae47538be61d4c2f74c698bf61872633c64100ee2e9a632c6c10d7e00a2631c42f086224d2630c37906f600a24c1c7830f020de41bd898288a70fd42294c5f81e20cd262ec33104320cda62dc1170bdd31660c6863295c713f4571884a98a31dd43b9835506a612bc62b4c4f8c3e1d0c151411d823a052261ec18d186b1b0435f82b3056e03e40144bb38c1a) (ReplayFast.packedGroup 6 0x4a45b0cb6100713bf609480389df738343138ee107ae354477d800d166f148c59b80389df7048477cc00d0a46160277bcef11dee106a76ec0eb0bdd38361eb83811dba2dd401c895b0afe2d842798d3d004e383277bc0271c292dd61278b751c193bd601c84eb1a753bce1498d609a77148c69d4ef1897a0fdc20d4eef917e1b644604eed918624945c488ac9837306c06a4eeb918a249c5c488ae9dd30a2c6a682d09dcf0a0c19d83229dcb013c0474edb8516288a76cc04b1db13af623a84c308452d76012802707050f5e1eb800b16ba3af4305862d1db63b9401c80d10252160c24e81ff08361a6432e866f0e153b9614c824b03f205a276dc3b31d970ed401c4ebd9d962d7600580071d7a1d243138421070200945ae857e9d7b0f5c76d847508f23b8475e80389dc72d543b588c49dc3093c12386989dbf1f2c39a4edb8016107c20d860b0c5a009425e8edb1dbb04a409085829db7001c01c89df01aa091c2c2874d02d13b6607680d494af240448d8a5711cd281e1418a0687af128c1eb4df785660ae417a8df69daf02b405780f300dd3b3e28d853a87af0f5c2dc8ece9dab26643c44ed39cae3b4617882b29d9f00d400580070b063b0606a802501d6106c23c84750bdd119e2e7858287af0f5c233800b0cde3b02233c5b900160f5c1c084210986107c23c84670e3a17b2766c2b305720bd40354ecb8702320a1ebc5b907623b2c23c847507ae320a765c00b1d83106c25e8c8287af17b42f783d71d813b26308874e9d8f069c0b44ec58b7215fa761c2b305720c2c03544678842107c261846709e93b0624a800b084219cc72087cc9d7f0db40144ebd8b7a046c2f74ebb8986106a75cc4af10a137c66918df09d6f009401383849d6b1f2c6f44eb385360cda6a8c5211aa13ac60c6830505753a960888098984f1f2c6134ea384da39961d183e68d9f0de4367878280b301641524e5d8052395c72e4dd782fe375a512c50b1449390e3388e269c3b1d2c15b4df98c0a197c0c0897a970f062415d4b718c0a197c32840b7816e2e1a4f2c2e717451e7e3028e428f3701fc18c47098772171c3d4464d8c9a174c384879f0f362dc42ea85d313ca06dc6fc874b052a3a8a6fcc1b705aa3a9429c8b6693cb0a5c01c81b71c051c2637e8e1c8c9b193438489e48c9b3a3432683b707722f3a326ce8d052e1ea43268e028e133ac43d48df90e122b7c7538e6500193ac61db83b90f3a39fc5e7800d0c1e110c165865693cb27946f787a69d5f20a41314ead83560b4a755c66b087624f2221c0390886399271ac3b901120b52383c7071c693aa604182d29d4f111c0064709811a1c22752ccd11c061c247398ea39d360032668c3b919a13a861a883c89d3f112474ec3ad075e00e2494c60512513a6e22386569d3317dc2df850c9d2f0be472d4e9587360cc2749cdbf1ab53a4612087349d1f13cc09489749d1b022c28f85429d170e941d180389d131c0437f80389d0f1bd437b80389d0b1cdc397822104f5205640a87e69d07129470a4e8185160bcc5704e7f836a184401c8707166939f607a81489cf706dc5e785429cf31a845eb4e77802e121a13fc1e503c6087413f4e7585160bcc6e64e738c22183c0064e7195a201ac737c023032539b632881b7144139ae271844a9cd3061c15b47098e0e1c2401c4e67831e347c31b4e6596e614742a14e63919622dc4778cf51119381e2de8e069cc31bc413787329cbf0a44147800c82cf1a6c34b81670401397603482b49cb706bc1684e598aa60a2c6d5808717422b3c50c89de9caf0dc41b78028992f16042bf80cb18071274014420d86a21d8c64b83c91686218c1068d0b01c6300a72ac7490d3e21845ea4ac98f8e2b22729c36b161d3946179828b1a3d04762fb811d0bd9393e68381a7001939360bf82b29ae31e143c086cd18c12e4e3288b930ca528fe3b68b4b1ae228fc633c6df0b5a1e4251fc39718961db451f87ef18cd35c65a58c4b0eda1e544e485af0fde24cc6b88c669c9707ec01c4e498cae194432e844a9c8f06d40d386888e5b1cb42f84e4586c20d7c0144e438cba2882720c7891c7f0db41b580289a2b1efc68a4e3d87360b3271dc79313921b9a6a4c2131a91082610782089c731bbc37880389c6f198c37a8e35887e1952719c223032938c619b80ef01ad38be17f8ba09c5b0b6c4674e2b8c12182c0064e298fa61f941428b9e9c4f063462c86351c4b132c68f4e238be217d4262850c9c431f145644e1f844e089415d47f78fee203a70ec7a50f4627940948dec8e37250c34c47198e321c6a6dfc2d10ca636fc3284e1b81e2373a58bc129162d386614b800713160bdc0248a309c2f256c484ce17124e1d944844e178ec61da44834e158d3a1a5c12482009c27093c3818e11877200e2707c3791339383634b869b0c2a382e12382009a27166c2ce8c61162128f668987808f7b1ef451e4ce986261f1c6744e0989d20ff42534e07893a00a42cc80c50b0138163348650904719ac4114e0381160b52700c18116d137fe01980371bfb112c6fdc009011d37e638487a89b9f047c6e74df781e605226fac6590ca137ce32e86509be3032c19a4dbb8cfa36ea696c7cb1a5937be1dc8ded876e00e26f5c4fb081a11726f4c1470be9324e2b38563021a324a6f3c5c51bcb1be43d14de38cfa)) (q (ReplayFast.packedGroup 6 0x19b43138ab314761072643c7550606047250dc55513ad057614582f714361d3c0ae8a3095670cb410181228f370ae4159830f00d50a063a68585182a2aca101c7b1190d048e10185970406048c140865d14750a061018123050219bc51d42818502080c091879b14752d565aa87768f3713242c4862d0cee1e6a760cb550eee3c2c463889d156e22ca3cdc8f51c1a22dc4da8ed311950a0610181230c5a189c1968a3b0cee19bc1404475810600e2140c4c90b3200a42dd84750f4e16643db8f45050208a40fa8c9b1d822f4c3cd4ec185162a2c2918ecc88eb16ec3d384c90b3200a410c87b706fe1a742b88a8a84073d5c091820308ea1e247a88ec09eaf048c10184750f123d443138f570ce210727afc6d915393d7645a88bf118222e401c86d9085a08ac62685b10b663d6e50586431a6700c43018d32954f07a455386989eb31dac5d68bc90f213d5e3c087891ea21efc3444f518cee10643378c611c19027e166809f05a93cfe07183cc9e6f146c2db857e9e5323045c488aa809f013c0064f0d917e0e3c4694ef7824e047c2c14df78b7a160a23ac12308ea19bc313832d1de23bdc34b869d02be1bbc72581651e6e37dc16a4ec58b7a160c08b85f2997f128c65f426983e209a411444758406048c3138475083a11d40918ec18c4e0cb45958ef11dee3cfc34e829515be3cdc6fbc1270b0532f62518cbc97932f2446a4da385ba08325bac28b1b4511d65ba8203024618b423c84750cee37dc33b84190c5a3b4c7064df78f9a17dc2f685bd1c1a0a2c6fb4d4f843e0e1265bcc0510a11076778841b1dee1a5c34e8f4f004a001c20e80350e152dd60918627065a2dd465b865d1d82395c14582f1097a0b343248696996f2dd40918627065a32dc3448d4f1d833adc20d4d4f9cae0dbc14584bd0d3a38540af8a42996f080c5ba81230cee106472b8e0c98b7128c7624c1b8d32349c7864b7596ba080c3e6812308360dfc3168627065a11e423a8f290bee16f42dc80f50706047410c8b7505ea1a6404e8d2705a5304e190810b01812f0601c8f530019080e24781230c5a189c196855b183600cc08085d1196e2bec760874d0a36148c3d387a9001a1b5c0a587b718b611e423a8677083217bc1408f51025a04e408c8169005206641018229059e0ce416b8bc1123e22646a788d897833d5c5e088871182353c4594bc18ece1dd43bb84b711e2304c7ac863f0c861d0c218832506462fcc11a8bc09eb3234c6a7889297e70c945f983229eaf223c47d8d4f11993d5639d8a0a9ea31a4c0fa8583018a00a262dc1230c4e0cb47788c5b0d393cee3b38f3a9d83048c3138c3e996f17441968cb6963b03bc58e4c1b824618b4313832d0b76306c29187a91ea23b042c184ed0071306e2dd81230c4e15fc2c08ef108f211d42f780eb18353d4e3a681b105a93d463a68b6912b533e607c8cf89e7f3bc4796cf4f007105e640a81789e4f0124006412382461d242918a350842107c75e8381004a009c23c86970d3a385420e85bd1e59316e79b8582883b035472584f30b05048e51a81230b7a10742c0847908ea316a091c123146a0cb479385b90b6e3cfc34180391ea21d2c1c08ee50b093d4601c83811e9f1a5c124869c9e9b06940b44f4b82fa05a27a4c0330e153d1e4608a8711553d1638281f10d313d0e067800c9e831a8c6424f3f8c1a2cac51a84210702009c34e8c151c963852772c1ab059a0b5417f8ee49e7b06241594f3588ae2352091c1230e9228d4210841f0702009c34b869d16ae38543778f351c953cee1a383249e7318547258698824728d40914f37823e033c16a815f00191e6e16a82cd0f360032091c32d02453cd62de8f289883310434386eb14e5048e2108381004a009c2bf858502462acc6e78e390d362f5416a4f339db20ae2798c74d05aa0b3417a8b529e5f0b3400681b100713cb62c18c5b01a93cae0918ed88def1bdc1388ede9e5311e423a85ec9e4f28d41c0857e9e4b22f41c788d0883b310420e84c90afd3c8e462838f11b13c860ba88ae9e3f16e427a43d783ee1a72196c3d7065a0fec77947a18c4e1d3a2e7c5cf0e062c9a196c32d07ae132451a8a3b0c4e197433787a10b3200a478ecee103ee3c6e34c869d1dff128c3854b61824a00e23d0c3b107af0cb45b086271dc21e840058eff07ad1e865b08627065a13243d085710d3a256c0fa8f168f430cb43d08b610c4e28ec33b866f151638323d0cb610c4e0cb478d856d0f421a5a78dcb610c4e0cb426483d70b3200a461f85230ae21a740fa800c9e3326d446543d78a420f5a78ac74f16b63c521ebc009094a0f5a78bc59900513c56148800c9e271ddc47a4f1181f603f415c4f0f85e6286a769c28b1da53c360b4800c9c1b22dc47b8b8911451ebe3d78a2c9bd31edc6f44b7585ea286a5b0c32d1c1a15b45ba8129099228d469e800b16c104860928121001a0a5c02b4f0b868e0d0444f4f09917a26d44684f079cae0ad2748c24f1d213c0672b8d2e9c1b0cb451a8521070200241ebc58701e2048406a432d9e02189c7708e0d07ae3c1c0948ef5065a1054006432d9e0e3834778832c9e0f38341eb8f059aa225a40064f038dae2d02780ce0d07023c04196ce8f0d2e1a6c3a4832d0b093c062bf85830e920cb434e4efb8a1a17ca706ce0d0c4e3b841eb8efb1dff) (ReplayFast.packedGroup 6 0x2d5c5058643072a0e5c69944618c0e1dec2304aed82be326a4d0c34705060c82230cb5707120e5c1c784db1142227c452842d14162f9c57686430c0201cc0cc8ba705a601d417d886c8223181c46288b5117e221c44e88b90ef60b845f3842d14162bb45a087910c861d0c3008111033a2e9c018803d106e0a941a88398868b3b8c2ad852708c22464462889911ca22bc1a282e11966220400787930f2a272437287f9020e3a92230c55b08c2224c45488bf06870b845438c85068612dc65b44618a36149c77186070ab626842db8cb3111a118436b8697094a35f47468543011a3ce400644618f26136c23088a094830b84175886c88c30e541cb84db10da003c23087909343181c3bd889d110e0b8445a8ee30f221e4c08985270ab632cc437800f12de11863fc89a1085611824b7c19d17ed1dee36b8a408e7b117c23084ad09fd1a46098894c8c5318a40f9462586521a84312862b1a061afc63286c101b2032c69d8293197a1cf433b87210d220ce43bd8917123a249444b8c6d11ad1dee5bb896f1236249c44d88db116224843bd8775157a097c4f284af0e7e1c4c1e68b9f04761b6c63f496f95fe246444c88d918da247a39ec0cb197a2bc414987211a76032c3508e951236249c47388db116224041a887750e7a34e44b74e958f9a3bec48c88e5123e23fc36c842d189a169474a4efb81961a843b18aab0d213a56065858314ae128c07a8efa9a77032c1468d231e221a4619a86911a7616143a6852112e325c419a4a57992e160c3a68691066925be39d8c970b061d3428d8e170d2225bc52b421b86be086c1974d038d6a0ca265ece4519030a4c74a4bef81ea17ca586c5970f11251e14d8b0c8af70a4c19a456d8a423dea194c60706522fbc65e856d1dc23bf22b6ccbd1e8a12942bd85770ada127460d89471ee92fbe303832917de14842918f51094615f44ad81ff18361a64770870a97df048c1948bef0c0e3dec6408f511f02127425181ff030a1a6464b80290e163b846814c818536034c78b89690b0e3c74770849d094600a464080389f03048c7bd800c9efb1c8464b4f7b894a101c34b84f11e893de629085810afe032c24c80289e2f034c4b48c5d0e4134f6390847d8be611f42f84329824619c43038d3d0c0e15ac498803901a20ebc60d863710b60ca40c84ef3860e3972640c125190134f631b8187051a256c5044c8181f6015a620c3890dae2d5e3c98b410e763dea498c6f119011c862ca8f168c4f152475a456b89461bbc34b419b9d1a38aa0abc16d050a066c0ab449397b200a223cc6370a4210860c3800c865b38ac3a7432984460cca091c1f302460ca42648f78824707cc2b5832d15f6048a1c0c521007203442c341238652165c0f9856b0652132419683810842048c004852107ee161c0788dcf01aa045c6208ebd084611e433585f51c1a26943e6442187020ca42648492870307cc32c865f0cba189c19484c9083614847798a711c1907ce194859703e60ca426484210a42002421184791d7a0e042b585890b0e1664498872101aa045c2fa87b71f0124c619484c903e61084290856b0b320e042c38009084611e475e8d3d0e42035401a81170bea2d5c7a24721865213240f984939a7a0e042cc8f7c883b03c42c341f38652165c0f9841d07ee1484004856b065213242c4832d0b0e03c406a8029022e124c4a58219042a3e043db83e4892707cc20e83f70a4215ac2c38009065203c406a80350c4e3d140f9841d07ee14842b5858700120ca407880d5022e1324014862d0b120cb4249893112961c8410c83e51f0323d47bfcf19116d30463a6857318b907ce2b5832909920cb40f98029019603f4198874d05320a6c608858683e7189c194832d1efe10540f94f7f8c4e3bc41eb4f7d87ae00a278fc5051e3d3dee47f88e5141624620f9c3d70aea07cc7b88c5c9ef3196c33384229eef19b433c84229ee7086434e4ecd85be261251ace4506651e861458ecc8ad715ac1fd83290ada3d3c67e41f3853207cc19b456b8652048c149856b0f4228d2799c5c90b9a00e267ec5b90b7a00e265fccfd1e651cb639685ee86530ca41fb83fb197d3da64518f6582ea2232796c175112d3bd627284f30e6932fe2908c15197e3cb2195cf710e9d0ca677a832d02460ca47b98f691eca0caa7b9cc830af6306a195c32b1ec61a563a5857b0d290cae1c0832a9deb048c1968ef515ef0a6457b4ef58652048c1968f731ec5251e195857b18363dc419b81f703fa00a407c800d128e3bd27bacf451ee715ec1988f71853600327b1cd3b00190cae195858498370a647b14947824e015a194cf6502460cb44b4857f0b02325c25181f706520cbc14c800c865307dc06889690652088c4a38c1a9edf069c16681db02d13d5e14c8f569883198c3328c409edb18345574a618c2229827b5c4ef09e6195a7b4c1231eca189c5574f219e422262599c7cb16653d96291800d02460cb47b24f6783e600a27b2cc830e9a15f47b1c1ff066d3d866c8894c9bef03446fb4f57807207e40d881689ea3320c0064f458d2e3d3c385432b86561a72643cef7011d2ace22b88bc938706dc166441f9136270c45841238246107420f8479138e048c20e841f08f2108401283811d7a28d41968c8705020b3c77b8dcf0b0616142dc85231e5d107609186730cb6)))) (q (q (ReplayFast.packedGroup 6 0x6f60de88f2986b0e741cf8038985306e416941bd91de2c340de4aed89a618f253fcbf71ca63afa3c7cc610f1106f602188ed037a2232249c04b057106f602186870a162bb40de878f0b6e16f42dc8a7f18521e444fd87950dae23d44658bb910ae1f2c24980d9171e22dc0658cbc89272c4c2494c299dc61d8c46c80390f9639145e5c6f104e20e742ef83e494ff2eb441e88f511d222dc3b18bb910ae2f9c3c887950dae0e241c9893305261f9406c8b13005207dc6528c5c8f1f010c343850b15da06f45e588f511961d8c53f878e9807348c1468bf786620cbc06586aa97972eb441e850b15da23d445b87631772215c3c889fb0f2a1b5c1c4839312660a4c3f280d9162600a45e28c5d03ee034c4a5800c837b2c340de88ee97632f2c5a08231046e0702576c6b9024606fa0dec1bd11192726357835315fd2646178828b087a10e47458b4f1e5d219e3098866837b010c3438bf70bf607cc0de88f4907b06743728d86906f12dc30e478f8a161f2c3c786bb17b11e3e01481451a791aae0fb8028837f1ae424e8595099d06f65dc8d9110ae142c2d284550ab606f40df82e705d6232c4398c291d6906fe3b187930dae272428581bf11d216cc49987e501b22c4c26c88cb0f962f643908aec89b30d546bb8776837f1d8c3c986d7139216942ad85270a8a1aac3fc88cb0202041c1e48ecf06720d044ea843d087222dc045800d00720eb457b41bd8ec617ec3c781131b0e310c31e84d917621fe4018883d085e318c2948837081e1d1c4c88289037e06f41cc4bb98d5a31a42598ab0837b215c5dc840f06aa264478981bd1e7d2fde02188ec961b165c6a14aed805229f624e84ce8d571f2c28585450d5617b435d872083e7102453e81f294ef085c6cf4a4f8f96051c5124a2d822e03ac0a449258a1615142f646ab8f96142c2a285b717b21c842f6456d811610e400644fd9d160b3a230c0271ccd10767288b5d16e90ca617382e910d5010e02184fd083a2494021862911b6181c35e83290c6e231c0b58461149622c2230c6ab149d1076021841d08c215b448b891d0db20ddc53b88c28adb18a402186bd0c0e18dc0b5841d0ada118451681bb0cee06340c0818b03b638544ac849d180e3b5401480ef1c2a128c5868aed176b1dac45b4b0d8dae2f845e486991c1608040068033169e292c7ae4aed8f22169477c4a2d8c52010c35e86070c6e10742308a2c949f063c4ac8c06945b1af45868e0d0d57088c35e8607030e318424e8e148c4b22dc54e88ca89fb1f0c516446180861af4194441d80861b1c2cb8a4e808723dc314846100860a2c5764043883a118448b86290086248c31288c3123a1b644568bb509fa23f4771879317ce2ff4355834715fd1aae30386a10d561aa431b87e50302062c06c8c031c292ed617c8a77953a235a27ec51b08c2181c20e89170086247436c86251dc618a43c98791071216945a784fd17a629dc7b7800c89fb181c2528f7b1aa2161c0788c6488c3181c20e80430c4a230c5c488ad0516245c48e86d91dc61e4c54e838911ae0bc452184fc883b1074145862908c22bb617984d5831a181c61e863688c3118420e8625008613543444a959dfe1a6239ec07f0019135622a828b1dc6135448c891f0db21e4c1c48aed1e451356303828b0c52135436b8a950ada18dc34b818f030e1274014873d001a3d640338f008e7b1b5c2d2873c96af0d0c0064a958d4218ac35f8d551da62f2239ec6070ada18dc34b818f030e2a5226ac6070c521e4c54e879107120e541cb8b5709aa1a842b68637030e1cf25abc28b11aa2bb61788a430c0e0a2c27ec77b05991356558871109aa12bc27e87ef10911186312804308c219dc63644618c4a231420e8ee300861a2422a88bf11821b6431487910b4a181c23088b917ce2bb4350862b0d7e1c447698c5111652bb6303856d0c6e063c0c38e15152b1c84006849d0a460d0c0144a438c5630d24b5c6010c7910763128043083a19dc706477b99362bb40d88f1a883b1894021868918da06ec3038ee30c52107454a8389071e1dec4b5874d0a42148c00681811c8e18dc52186a1190a227a3bdc91911ca247c47f86d917ce1dea54ac79316ae0a0c5f0496b8c521894021868918da10743038ee307122a543c88f5917c20be4642896b0d420b8c2b686370302073400682d300fe21ca54ac1bb0c0e16943c78a9517ee321454386a10b1218dc2bf85810302062c24e8bb500192fde45488a117ee229220ec6070a361d3c5e984a51ef6101c6328c7f083a15fa63fc5390b4a3ccc5ed8f5892d732144b5898498db06ec3038ee30c52231445a88c1117e1b643c987910226169463688b9085a282c2d886430c0608dc69a4c6d8a361d3c14a8297001a2a566a88f7b0b122a525fbc5b10ef52ed6064802896af1e4c5f08bb5154f0d1c64286a10221010e47b862900861ad43038aa70c6d2bc63038a8a954f181c0c3895b15151cf600685231515118628d8a8a868703242c040438c4a3b8c35a867100860d0c49143458fba213439e4343915a230c1418347112e181c26d8111954e0c82021c6250d6a181c2b5866f0ce218a4771855b068a0444021891911260d0c45440438c0e156c2308899111622144478347150e0a0c5f3877b0dae1a640f489a1064a1e3c5fe80df15b62024021477b885a) (q (ReplayFast.packedGroup 6 0x32b602185cf191932ae08d8125015d32363d48bf78e1237b25f7cf090ee61ddc6e886a3068223525a4c30502fe0aea4b2c3051e0d13d624e896487530ea41d5803888e309cc1ef44678a0600d427a846714ca11c476e4ab59182355446a45cf8086128c3818059006a2d245be8b450d02140c2e7843715692df601284cd14c92ad601a8bd309461d244a085870b121c8476c8227044a2ad25a4c0590946010c3818037006a1a5c34d87490e96185467d8201043225042c385891db22ad615c88f51e8e2d2445b4a7f876a29f661e800c8ad7181c2b54a578b0217cc08bc117007126863b389a09473181c77089718d3233ec31b48bd85c228e2433c30b05751cee0a285f287670ecc5b6800c8b3b3c2c65643bf8b2e35ea117c6990e960cda088c52110cd0206040800c80b3010c3d986ed0b761e8a02ac6dd1b0e08bc389404391ee044402180550d061a045f7890f1216243436c859d114e25c402c88d10f860efc350894316fa1c4c0a2825315690efe3e18597024629f46f0405990f20b8c2cb890b121a1b6454e88bd0e761a844a186c512ae12b438980cb14ae16942f087910f2e03fc39f83bf00b125c6486890b0b2e1b6464688d1153a22f439d86c312861b144ab8bf68e77165c0918a7d1c8116766bb837712e2134e45e8f25195512b64a1859d12ae1e12088c8ef00aa010c3408bef0e760444350894301b2228c22a88f10db22604634871113e205dc25684d318ad04464778123008601543408a7f14fa010c02a868117de1cec0918a7f1daa29f43c48e3f02221b643124111822222aa4a3c1f7128d166e2cd8e3f0f05367e069800c9b371dac5c14c8d8622165c3e1814708fa16e42de8ea300712f36111821f03bd044646a833914fa38fc460876b02220e3c1418f5906461d242d28bcc97ef032c52b85b90b7a00e414983ad17ed2d5e4a1878894ff165c5f741118ed60e3c19d828302211cee5f7873b06e6323239dc04300aa1a0c3408bef0b2e35dc012878f0d4225c453f816b02fe187c4c0873b1e1a256c3ca85a51aa22d5a064c0c9001929fe1bd8b7492e3165c012878f06f6008c14680cb14fe25c452b824719f935de2cb894302461e242cb8a3d18c21dfc53ec50714f9344e6898a3c996718540ff8cb297df2fbc47b4d4387463b9269dc5210a46393a69cc1ff02d12f165e288ec98ff0b744364bef97de23ba601c91f11b23d7c4624bef808623b402a8bc591e2115c47a4b0d8082017a57fc7bf14b9015602a88f693ef0a6419a47298e522fbc4fb4ac3848e0cc22efc2710de2177a532c57f14ca160a553c00700d50156586805490b30be438ec343169e0032249c33b05ba0f1a131c0e304c50d0e14a8d9a837b22745d6889e80ab23cc02a8043037a0d0c477849311da23bc47a8ee313f622dc4518283068e2ee454381dd0f2a2ff45c787fd01ce037c154816f17e5124e47688f50ec606ec386855b177236444fd87950f6a228c4658c3306a20b74431839310a200c40718eae86870d0c7718055037a06fc3ca8389092622dc5d688ca892709e418287cb1cae0f821a1c8f500aa1d8c3ca8389180606fe35c8123037d08a66c382370f2507c635d8c7e83bb1abc1a48afe80ab015458986bb0e521c9c0de867d0b4a050e39085ed0be6050c0758ac30ab1015602188ed11ea077402a8ee3037a19f40f88228852330cc3e8422984d2048c2d281bf0e4200a411485a5116e003430a82910272031439685810a1e1d3428d855911460a0c3a38aa70bf62b3c78641f180aa07c40de42918c2a15ac0be42698016184c74141f1824616940df8721005207c4114c523068507c62d287211aa2048c0df80290cfa07c400682290e3a1c7c2f685f302861562114c6150ad60a3c0bf867d1e7204e4396855900d236920f8c7211aa2146c79b8c5b1c0e00340bec0390de23ce2067c7cb10b1015602188ed11ea0a440ee81bd04d209d401185a502fa148c2c08c5b1b9e033c02a803903e22f6c1bf8229039a076c168417d8b4a354413a817d0f96003430a8bc50ad61c7c3788d3b0be505f61bf800d02fa07d411442698b4a34e40c482750046009c18287cb1cae124c63e826905762cdc0354d398b4a354469c800d0c2a07d41478bc51e961b5c0cc8b411b0e3c3269cc1890a4616040258f0e852307740de8589052234e447a4d3b827e00e269cc5891d8209d42f482750b123b043e58b5506722ad22f4c13f0bd238e476f4c7d862231f2536c613094a2182148c1bd03ba3b8c47a818904ea29b414882290c2607c42b58d388523062413a8ee30b4a29b411481f503e2003429182910b0e128c69cc0391efe124e3e5813f10b10a46148849283bb16940ee86bb1626032c47a86a115622bfc2c4833914ad34ce065872117de295a681c0fb005132de14d8f171bbe00e2620c0fb057525c61468df10051077609181bf0b4a06f433e81dd12e21c840148d5112d2325c06587490a3600340ff8c1b18821a624b8c5a503ee252c3da897112d2003430a817d19670a6476349718b1225c447a4ca58e9215c41eb49718ec6232c43188a283bb048c0ee81bf8a1206fa0eec97103b207746924c7f86ca09d463f4971851a348c63f80290e42032c6a8896912e131fe0fb818904512db630a829916d931b66418af7093a391261ec29b1e2d10c637184310c79) (ReplayFast.packedGroup 6 0x25967a78cfb0d390df647a805106fa1ca63e4898e8d071f242aa8b9486fb0df42f5c8b711da23c42e788ca86fb0df417e88b711da0bdc180883688cf09e40f281e702b238cc0ca83e9044a17aa1bec0511985083616d820c80d7012c15a82b716ba0df202cc28b0a461484683862b15a1012e02580ed00d50146028805908ce11f63dd85970d7a1e02233c05100b2119c341870d12ca014402c86850f76165c2a88a5d08fa26345bf87808d07014402c872908cf19fc18087bb0b2e119c341472980a21ca433c88f08e53016402886850f722bfc2cb87290f012596028805912b31eec2cb8a5d0f02318426084c71d8a2df2341c97f1a762b7220fc7bb12e1016620f805912b222a43418059123622fc0288965121619d45c4496580b2246445f86831e8224524acc68300b2246445f891500a211e448586a313de25644b28a3892b3016448c8683122a014423c890b0d4622fc34289591473355446949ef80a211e4559405980a20164433c7b119590166341886700a2016433a8e0c89a70f8c1f483a304f9016602c841f9472014218fc895115621a446a41f593e627ba02cc41f09a601640fa872080b3014420f867f09a60c7c211805889a73544028867f0d062f4c5938a57058e23c44f584d31225295e18087c912fe34ec18f858118b6143452b80331a852c9e6a8851b0afe1d3c6be86151d1a003220fc68310ce2d6c775879d164e107c4894b5b9e522482593c4571712229a4f9c91f0db2249a2f3c0351e9101660288b5b0cfe1624433868300b2119c76082c7923e2444472892713e623fa0fac7490e9a148c290800d034e07d47a5405980a22d6c180867f0e42119c2cc87c904e61d6c4bf85e30bce006469d8ea307ce0fa402c83a5179a113c01c8199058e2c9c3a786d7195d2efe26686d496b701445ad86830b12219c17e8b5893032444790898096b71a0c342886700a215443ad87c90b122d667608eea966f182c5ac405982220164228486780a211e44334629851e36d223cc6070c520bdc1458a8b1486148c23c4ab3966e2aca598cf271461219e5988867166f014428d8b5b0cfe0a2c3a78613001a3a340458d7d089a262c2c38035039a3b647874b3190ce2ace28d815d00a1219e0288867122223fc55987b10f461b5c54d897111c92ace4888683123e014449386d91536239433f8683124e01443428959180525c62a889da90cf01444b88a390d062434028891310ce259426948678d06243448986d900a21a14448895911a229a435088670e9205724b8c05112e228e610187b11c261e8a4b8c97113d7115c47b49718d0623c24b2c7c9061a0a2c4bf8d3b16b61d3c309800d063e3b4c4b2818900ce00a218fc025004e12742ca831f14c91e763ce88c692b315444eb486785161dec4c589eb024a3b841dd479d95662302341c8f500a219b447680510d061e7445b867b106f2234451886911951e76028866d0cf2119c3e2867b0d03276c17b815d0aaa148c29086811b511a0e45b80510cf2119c0df867b0cda1a0c3ce87db8cf61ebe44688a31ed23b34439479d85fa19e433d801b028e155405780b10e5a01fc2cc806e8d070c240ae8ed31436148c29086819a0e18ae0ac800c82bb0bdc5ad828b02ba1d3c69586131e4d119e2a3851b13aa14ec6be8466893f087411183e488cf15fc70d8586822f063478740d5876e1ea202cc0350012127c06a858680a3014402c8043022e1a0c35e8597091d0df611180ef0051045e0288043022e18a435e86071aee1ebc31b895904d206340c08c0706fa03bc77c411780a2016402186810f5a165c23e8c890e061c1408b85830d1a123a081c3c7079208b408187da875312cc41b41db89e213b4203800c82871edc686405180860ea438281db0c0e01640288689028618a401c84670a42148c00680c50c6e061c31540c598ca1a342cc80c48c571484291800d0e9a1c14303863719f606140ac869d0e4212742be8029027234f43db879d06fe03fc04f806c88cf181c3a7831f0d822efc10b894b17a50ea602181db0c0e01640288689191a050e38184a31a8a1c8423340b38e062cc2028c1db0cee181c31480431aee1c846a880b3089a01440a1891911ca23fc2168c8d0dae1c14321803903320c7c3a68523001a06040b4868f0c6d0c7e3908e070afd050e02181db0c0e18a46bb87211aa202cc0a18523063e1c1401c800d030218dc632868d018b03142c1431f8086076c3148d770e4202cc1d487a9147218ac51c86bf1ca20c7a0a1c04303b6181c3148d770cee1c846a8805901661134028857f0b0212747038ed90a1a00a40a180eb01de1edc2f7855910ce1c1401c48678f5228e418f862b10cd0c7e51c86a11bbd01463908d510a36150c3a78051185902ce3038629006a00dc3818c5b094625c459b874d0f461a7c2c187a90d4218ac3db81e901660e2465f8ddf118a22bc46c828306760c7a6efc59d116d369610b894a9aef062c5df49718c0e25c21d4c3a90f5135162518860995b35143d141db8086076c6568d458e061e9c1278e108d27128c5a241db91ea010c3db805903b6245448588d3117e173e3518d5483b7010c2e780590d0632b43ce81da83e700e4041828b1a89076e47687050dae17ec6c381f30c7a0664212811100722f4c1668d451c6a076c006861502d21a4c0fa87211ded))) (q (q (ReplayFast.packedGroup 6 0xb1c0dec55700d606f42dc85bd0f82114c44e456f8f92271c1cd82fd0bba0f9c4f5823f00710b1e16385b90d2a15bc39082931d3a3172473c60703ee319434e469585260b1c2dc88a71d3a239c34a86151ec512b63dd84ac91cf0b1c2dc8293155e30744538579190d0b1e4808363185e263c16385950e4239144a38d37073e0e7401c88e70e92185469848e78712239c3494d378e42251c57b8c111a61263e61789010f9225a46a8898f001934ce43d887d08ae21e24c7c39b05fa263c1a18684985f30bc4804c5b9aa225a47a88c5b0b0534c60068613094a35442ca8423168a04440ed845094fb0a4c19b81f902be22bc6c289ea92030a4c1b18a7d058e229c69287490a4600340ff8d3107123a74251869f11cf1b5c5a0891b1202239c54d891297d32fa44694d318a46003460d8af7019615f47a88cad1b060bdc0d380590d0a27ba692c293114e305c00680d3187a161c68bc4a31d3932963a68f2f17820c0c6714a7d8c0e345c2cc872118ca32941eb8f1d19b2129453e4d1792d2354468b8d25019615f46328f509a4b35444b485830946321a690c1070791321e74e8c869a2f35444b48cd900190b1e16389189a270e040688c3d190f306c0064381806600d41c04973862e2cfa2cdc0d100660a4c1d788af066e317461e80830e4225cc64343638f76165c52e859b06c60db471f84c712da17cc2f68df70aaa0522686c02500461b52573c24d0d3d0c4e18987c715cd3226043830319122e82683c26f19f306ac0f24cd98c1636ca561cac30669333e39c872f048609ea60bc299182d28361878a0c9027204c0bd494986022522572c30115c90fee24283fb1b85330e14983ad1b9932de0ff877b19061a644f584a3049e1c2a657c225032d32b61138386943b021c50e4c998996108a256c4ad0b3532264ef82d098db256c2c24c5b81963192617c60707360a4c17e88a7183a0b34006816118da0d8463247db8fb623ba616c6c915d13096303828d030e34e2610c023031e25f2601c30f17892f3e33a830d1c4d2f161468d231a4a0ad40c780690051048e31b81230c6529fe1808b3e93d70a4c166496b885e25aa2cdc59b0f010ece1da89ea85370ecc14d80d3193127ae0688c1b0066174453f8381894a0e021d9c70503fa0ecc30984a50d3d22be14982cf1b960b52453c6131ac11f6e5e288f68f830c243e489c705163a2c16685dd199e00e23decb131dbd114e03585bb0b4a22c43b587bd08a62f843c8445388a606f23dec06b0b7622c445481bd0b7216f445387c11156115c3de88ae8f83229c3e487c1016222bc3ed898e837b06f445b447985ee2f3a0dec1bd08f227aa5ebc67518b111e617b847915e227bc02c4bcf8aa221924f5c1bd13d6234c5e78bd712312f3e485806b0b7a16e401c8d550d421a8c48a87c5179d27ae0de89eb17af1eec6894bcf8de22f3a4f5c06b0b4a2f5c7ac89ea97d33cd446849eb80d616ec493891313d624825ebc7c515961a025e7cbd70d0106f603585bb116216940de4aeb8c0e30923d7c55711e51e663e582710d6a1bc4398476185fe3ab23afc3130cfe1d822abc8ef116e2f3c2dd85a50aae1ef415f88cb11ee23c43b5838f0db21e622abcbcf0b7616e42de85a5053a1ebc3af40b18f921a0c0a383150aaa155c33d801b016202bc03f803900de09c41d18cf88f5f00e447a88f70f921ebc5e289af1c191ebe3d788ed08a719b422947af84e21f2457587af028e0c5473247af8c2e00643d7867b08cf0c4c2338ce895d709c433c86f115d52f5e1378bd68ebf232c5d688f68aaf0c542ab875e97af19ec398498d84e6062c4c64b298aa6142c5944bcf80d623ca0f9ce7503e5016628d8058979b0a5c7014aff86ce2bfa367c7bf0d9e26746b84bc98dfa1ec43d185bb0c1a17143d2812913be195c01c82470d3e3b842608e0888cf1f2c2334b9581a632da5bfc0231a652df62d88d3680270a74009419f8c06067a2efc5e10bbd03162de80c496cb002c6fc4b5b85ea39621d9c7050765050e2e3814282af180c0ab4b5385063cea503c767140d2c9e3028df29637182c7004aff851634c256ec1b7179d2ace30a8b6494a316ec6444a3985e23b6a505c28f1cd114d629a8b529353089c68b498d862236f24b8c6bd17ad067e36e819f0c7d256636d893286fb00fc5f9406b80a201ac1be87bd0f76165c4ac8a5d0f022b544a180ef01ea1d5c2c185f30aa2128c286477f8c0e1af431889710c650efe3bf8b1b18c10df603582bf8f720efa035c06b06fa01442a3875d0a3614f415f832d81160cb243ac7c9135117e60c68b748ad714545284473830e3482035c06b00a21ca2229c6830c0e1ad42fc856b0c62154428584531cee1f1c674827908e61ce2433c7c51b2d01ae03588f48bf3263452b420d8aaa28e2035c051041a0bdc1458d9713de01643ae806b19b1083645b886700a227bc10688751566234c44f88db17922e241808d3b0eba1d642a885e51192282c2fc8be89567219c028837d10ea2acc45488ab1ebe22c2559c607183a27bc47b8b89060234ec3ae87590e9e179414a8d51001927be2aa8c2e90eb0df402887c513de2b2c52b420d917223344528901041a21d252bc6070d6a18c43198ef1184128e618b8760841b0e3c10649ef8f8a336a4c6c6070d6a18c43198ef10316060470a49719de2) (ReplayFast.packedGroup 6 0x10862dd84211b8e10842e84941831e18ca2e8cdc50ba110863db88cb0842291453680b39aaa26d4350858901661d244a04a6d884222dc2f2c4a30e0616ec4bb895b1efa161c5368d9e88431ecc47887b70842232a2e5c5bb01aa275451b85ca884316ec2f289d500a222dc52285bb01aa00e41dc842105ba0ba4451868110e510862ad89b51aaa312c25b86a10d4621444768c050c0e10844514a578c0e1082522c7ad11e9108657885210a46108431949d595f60edc52b45e58b760a6c52245cb8b7627542e585450bca35442264b018cbe31622e8c5d100712b2e44482eb10e12b166288abc8ba317445624aad87fa112a54ac8f511e22a244764a838c0a19643274a7d8182053c1924a579c222bea522c3b11976344c01c49eb80ca045a4e7c61114611a061458680931f06bc5b8468181061a024c0c6051be925a6107861e867b09743f2833d078d251e19e87e492031814724422787c20f9c7228e57044e03d41c248af90d22232453c1a705a91c1e0d78706913b0edc0d8829505a9035638280d48f37062c0f0477b86222ce23a9c1871a311d4633581e087670ecc01c468185ea0b3a13ac27503ce089439945dd87c6353c1f345db8772277a2ecc13b1559166e722832e8af30a54764427f835e09fa2b9cce305a915be16c886a8aaf25ec5d28191004e106a256c1af060236fc570446783de0ff410144519ce228c2211cc950bb61d621c0c7010d3d02c602c860d0161028630287490882152c1fd853f0eba028400b426b948a00e2058c26b01620164557874d0a42146c2bc8381084604a460d4423807207e419b8423049e199c2258b668703256c5574243848608fc3284363848a0924328426b816201647b58aaf036a256a058c0590c1a0164058845109461bfc6a2895b0e4215fa058c05904d602c2195c5e30ead09ae3e286610dd62ecc1638f7d0bba146c13542c783ee1aec34c426b8eae154422540b180b202c474e8d1304d502c64ad8059058e196c1b180b11efa0cac1c08969128e00e44d48ce6870308bc00684a516890b1e1b1805912b602c47be8381084630f4163800d0d82129401c870116890e064ad832b87020caa229c0251675114625186ff12ed113e22284068847080c4ef89790ca10e1e5618b94861313b42748a60858f344c15bcce7007109ae5b6822f8e0200e2101c6531a4e193a0f7c4ed09d2193a0dfc65109e2194a035c4191c7d016602c85bb00d60ec410141bd8072058e1808cc28163009c2ca8c9680b301642db806b0a36349202cc751037a01643ea80b082bb08f4197411d9a66220202cc0b10aa201643e289ce80b306fc08e80b10aa20bdc135886502c63a7428185b905ee0a340ae88a70946148c02c895b1ea207fc11782b3066a0ad40ac8573131602742f741638162154417b875d10ca0a3416682cf03de348c1b285950a0e36046a682b7013a1d4c2dc82c7007104760b180b10aa20ebc1d68949070e047421180390b720ebc1d6803905260e244538d2509460c243a4852312b60b047a881ff195e05a2211c0b10aa225240b183ad075e19cc1498607114e307421186c10e4200e42dc84a318b5108e30386331ea2216c54a4387816215444a48163075a0ebc1c48c3912fe0c0c3dd80390b720c2669284a30e92256c4bb8cb70dae1a841848b411236244c4588a8311350c264c0891882c702c40b182c7806600dc14981fd114e0cdc0698ca5182e003208ec5510f76165c3c2836d1c7e141c08e41638aa2252414982c7095a09ac01c85b90a0630f404788af05aa032c51681b902c20e1c2f7816318222aba163c55112920a4c4bf83030f760b34167826b0372058403f8a7d02c6032c656877a84d716f42cd41bf816215444a440b18ea206f416387c5037e02c4146835d06120ad41cd835d127e0f8c0a3804a816306fc1cd82c7037e09ac01b803301620bf42b789b9187a023a135c2c7037e1f14429820d05260bf44bf89b9059a338c6e4420d8f8a19ec233820d003106fe16387c508a6227434081be845f348c19389a90982160a0f7c28d138a0cbc06580d314ee1e6a0dfc44f058e1f140df8249049e093413541bf889e0eb40f7844f006e114416384530f8a08bc2ec81bf0ead08be227803708a20b1c22987c50aae06fe0fe81bf08463ddc11780d3131d155e39b872f047a108e35c8b130846032c759898e84d70a4c4bf82d519c60cda0f7c44f075a2404227803708a20b1c2298c3d03de3af44c741ef80661f142ab872103de09ac39a89a912a124062278901058d263e5b68111001924060198d150f8a0a4c4bf83ad187a023c16a8245047e0cbc19b8731019632b2227c2c71a2a113c36b8901071223d45a088f6889f0b1c44e8cfd131e1f14149897f0b3600e428289eb0e6a09ec10f8023042a113a4f5c5050f8a27aa227c149066a1d4c2ba85731e3e2abc200844e92030b1c44e8cfd131e1f1461e89010e3e344c2ab872118220a4c4bf8aaf011e0b540b181b892030b1c44e8cfd1201155e2ab85550bd927ae5bf8b12920330f43e2829312fe166c4808039011e141416a85570e6a06e44d48160931f0b1c44e87c50b3600e428286ef1d09240613d8215043e0cba44ec2c70f831f145654695844a06522eec7211ef1155e2f98a2d0292160407a8b0088a70b1c33687c515ca365c52b42c78ea2)) (q (ReplayFast.packedGroup 6 0x181c35e88410f0203f4014822307ee2fb2237c6c30f0225b426487a084eb171c01c426f89de049c01c407f835e19945708e5b024a36fc7438e730c221954045807f04de39ac00c8275032a078a137c1af0cca195471b803904de341c3a8846f0d2a1cca52cc2ff1d5101863508938807b026404d803d00c1192600580070c5619243194a398f7625fa511c92f14dd27de08d811905a91b6e36d8aed0e210cd61468334933f1d2449ec69909da1a72491c6ff166913063a4851d0a361a6434f84c1094d1f0e1d68ca08e7700d401b83ba8bb324f472d44538662086c0788028875700942298ce106610e5617b8473031a0dcc1458d2b1402023c2998a8a86e70a2c17b8d2b006604940dc8d82855f18145198e250c650a06290899e844b07fc4fb41d98dca0e543c941cf8f961cea0e6c601175106fe3d98de6835b0f4473e41a98c1e111c29d85bf031314fc577853a82773a2434b8ce7092e00e2088c225032501f63a68d0480cb2d343ba4049860a06fc0328049001a0a3c7264049809206fc1ff807d055e257a03ec30514b101260df806500fa01241b98c651932183418281110dfe073432b81a9001a12840c482b2822306fc032807d00920dcc6328c990c1a04ec3278657035a06a400681cf007204441cf83ab11ea23dc47888eb039328fc45b413b837e01f4024837318ca326436b868d0dfa1c0401c860d060a04ec159874d03123c5209dc13b0c1a0c140bf82af0e9e385c0e483df071217620e4c1d9124506fe0a3830500920dcc2f284c10576319470f8bbf0c1a0a040ec81c9037e30420e6c64f039a195a140c30507be2d2415a83890c1a0a341408e0b0d3e1b5c37e86d5921217663c988f686e70094011837100d23ac436a40498f8601220e7c1ad039e176401c409d9d4e195c56089de80930c140248a2306e60a2c0d789971d0228e45ba809d1b7e07641f44a238e96183c30881411445012602483730516265c5ba808b02fe0034739851d0e9d01264cb8e81147201246664ac182522b02608ce8b1d0112ee375860d0d721ccc25d869697ef1ae4284872e97cb39141cf83e48ef7051c2a9877a979b06bc3328a74979315544c44b958be617c42858558970f0c742a14b7f887e2d7a257c4af157929d63068a749647085413e4b1185ea2e824abc553002a255a4a3c9470bd908160b7800119e60a8c07282048e0f0edc1dc870700712a964c78ae7035e24a44bc812505a2111c5e94a6b8f2208ec3ca49bd862226f24eac0390b8a371a22fca6b1646117a45dc70f07991c7e2a38aa08de31e142d08b10880b0a7419d82a31ed223b2195c7bb1af61adc2cf85a1133a165c3c1821f0432101437886ef00720cac38f86cf11450cae2cb850f148a151c2e189d506560464552471f8f760dac38f8283116d1c7e3dd8d7b0b2e2dfc1b588f711761d1a195c7bb0e3e0caa202c69b12aa1cd42028505094d2dfe3dd8b679af6267435b87830432165c3768c79091e1a6434d859f0c26129a59dc3691081194e5c983ff0ca52a3600783448f431af43038c2286d71e841b5452b8a2216a45bc8a8d0a55255e285867d090d1e864ab87a0822b02ec097838d0b5601dc08a4b398ed216a453c44818a16120238dc02303ee1c6a58dc7a30f4a17145fb49cd8a8a2732261c4c3099217ca578c28b1c4d2bbe29c812704052b9e4948447035e197c30281bf131e2f34006829515be2c6c51b4a6d8bda17d44a3c0f702911d7e3e485510ebd0fde4d480fd0c2618dc26483f71ee600a219fc33f128d295e518804908a1294647b8051148b2bbc47448678cc2219a513c243145d27562e185470a7904de041813700d2029a461cf3d0051208e3528d7e8f431e14362899c8d23021c76b45d1831e00a2280c1af104510ce213842b12690fb61f68432890b1d3428e862b05650dae3c1878106d626721fdc60d0cd212b212ac3c707920954348427397aa2b9a136c60513d224a41d2897883e700a44d88ae883131d2c3a6840682830194006407d8aa601f400a8a2680fb0c44041827300d2027403e85030a0e00e41d18a4480fb00541888553028201fc1398069013a062433e867700fa1f6c6f483a70b8a07ca0c4c37304da1e84793818903b200a41ef84131d1610dc28042738aa60c440a38b2480870144021426d82fe0a3c1b98ec28283020c2a98311002a09cc0a0826d007210dc03f85d084db0c4400a826c84e7154c188801500ca01a404e83fb1e4e09cc2428437007209b61368cf887f7002c2e842739e4e104c72b802904e6230a03ec553062200543358dd713aa01f401c843f0282121c2428f2709ce10541fd89e880fb19ac18880151bae154c03e812502760034592843b00d2121c24284c3148b395c238802893ab06b413681e49247072432948c383ca0b2c1ef47af806e00cc13681e513be0f7a0a0c311002a2c9424384850282130c2f2ce57170e00a22e8c00d0b9705fc0d381e28b770b8c1438db08843181432e86308767139c27985f485371eec3c18e0f0f0109a63038c650c6e063c0c38e15097e00a2059cda504d101460288bc900b101462dd842100a21c0c2f28a511186248c3d187b70166235a028c5d108421eb414d88c312461edc3d985bb191a275406a85cb00a200e43d788ad0766031452b43b391ae0d043b3891d17ca243a14dc29b0765) (ReplayFast.packedGroup 6 0x1ad42698ae514fe23c447786c311d514e647a876511d5148e3c88f591ddd03ae07a80eb0449134e290827300ca1b0463286bf0d6a1a8447888ef1c1a223436c8a6911960bf43e481451c8a134a290c27311ed105e2ab83f9174909ce3d88273072b37141dc89d480cb0a2c0324169830e05a2139c7b104031e9c3d2870504e9019630380650e9e2f3c36086bf05ee290c68f847306e634ac0298395001a300c2018201076e09cc4aa4201840200e4381869e80cb319435f860700ca0a346918c0305ee296c521841680cb0a2c35e80c518ca1afc35a86a10c0e0bdc52180651a3d105e15a80670729019617b8c6b00ca247c49388ff12322ce4483406585ee1d742aa839500ce0ad419c80648703249c4f9879281a7307460c800c818b1ad447880c511de1af402880d30ab6319406c86a1116e23d447b86d90e222ac46258eb8836711cc56082b482cb06047a640c5882e0314251868d02ca06cc28d8c18836700e40d9852082cb031434684a3082e002c3608e070a3606d448040c5882e001c35a80510d821c8406986071e6e0e04062869f19f62f540b28521006a16e42c18cbf16e23832290c00b1201031637f80c500710e060fd8380882f1ad402886c10e42034c20b800d0a42354467e870114e2263c70644178c0e30721c3c5bd0b7215dc01c8e4b0701034e0698c6501961b0439085bd0b7200e41c384a50a6e1f0a1c3cc6d18363a3c4bb42818a6e2822069cc650196034c60d822501fa345c2c140d398ca032c14085370d823c14069800d135203ec291838681a73c144ad84a30b0e03c40698029082e003229bc2991ee113ce0a385530bdd139e01c86ff144113162a28a1889831f245c042978aaa276a04ec303010e02743a68a13125d0276181854f175624ac2248297025202743a58c88852f2d3c260409d8a9e24ac2248bab025232244bc8295052e0272260cea70a722b7a050c4410142297c4978188832b19a41808194831306244f14195949a291c10e819488a7154400c445185ee0a2c2bc84510e9e191c70c43b3860232521d5c1af0ca90dd62238b50834b03dc497874d0606069450e801a834b153c28f83030d2103de2a389c70a8e0dd428f851d01ee14d42e185bf034a266c3ae83010755069607b85bf0b8600e429a892f0e9a0ecc0d28a62876703dc2df85c30a6a147c28e83b30cda2f0474e84f2876703dc2df85c306ea14d428f851d0757383474e8bc086572fa446c40f786ea24bc3a480f7036a0eac195845312463a72195c661125e06d42a3874d15be0b3429b808d0eaa298419583b309ce251a229c661125e06d42a3874d0e76114c3aa82d10a6e02344ba8a6088a70cac08d8e22875703dc49781b506ea146c3a4871f14be194429b86d715be0e2436a40f78a8e0dd407b87c50f760eac53f87da823b047444143ab86ea383428d892f0a3e14743a6874911e2232c47b88ef111a1b6453486a103fe320c34c899f1afa129c385824f075615020a4c14910e215bc436414982920b7c16d88888293227c172888481ef151c28e875b0602152c2608541011a03dc19581d50a8e1d6c18087570a3a152c2a0808d098203dc195866d0072146c497874d0e920524011819716d20f620a4c1490e5a17d428485a28657388c229814881ef151c1ba874d01ee17b42f88505145a39f41988e0c81ef151c3ab83750a361d3407b81490bea141426286850656168a07bc5890b4203dc07880fd0bea0cc42828b588a971134271803514d90dd61ba87b10a8e17043d18def09e2130655c854088df174c6f243d9925e392c26043758a3e14741ba85d50ba614d45e043758f621e9a195c32b0da626c436881d50f7626743c280f51d3217c2195c7490a3a1eec66087830b3e26741118bec84d30cac13487bb08dd09a638f860704d21d54314892f15150cae33a871e857f18341238c0f155a0e020eac3750f720afc4ee8d1507b219ec0ea84f2857f34542a5832b057e0f6433087b911d623bc4748b671ae623da1bac2fd07b21ee433c878306ea1e0233cc6cd0e5626644e983e88a970f6433c867b03aa1b3c2a5432b8e820caa2f1c88b111e2924449454b91be228445a888b10d22322279c8ed106e22da02bc05700190f6635b83d88113022400643d98f721e043c180fd0eae167c014821f0bc61ce20eac7b90cda1b1c27987590f021e0c07e821f07b200a426484c5158e075466744f38d8e19b43dc87390eae178c3c041898a96199c2208c2b09e60622229ce23004a03dc6ee41db801a00e43cf841503b50f7e0a387cb07d109f63378c2c842b13344d4845282bb0a4c1ef815d042a0cba0aec29302ba09f2277c2711cc9050e514814309dd283e301874702aa19024aaca8b01aa24bc79845c58dae2552277c5c500710a6e51e86f113520a6a237c46f09dd0886302830d031a2c040f38221167517862a78a0f061e19d432d828b150a021c6d58b11148634ac0af8cab13be17844cf853c967706346394b35843a09ea548c60515212bbe4978aae891f16242b2437995de0de41bd89b1091d2bbe3d6884095db01a4576448f933a123a576c2f5056909a659d86bd147a21044c180fd04d12b06033800c88cb119475d42758b8a09d24b6c52519b11e8602582b48ea30c3c2aa8c308d871ec42a388f7167223a234ac5d10565171e4978aa289df))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc3b3828308ae17ec3a388cb11d623c454387c7148a1d9c1a3876f05060a7418d855f0a8e0c8c67483891ed2223407e8baf157d06de3b3828316860e3c55b86a11342281c0f481b705b2110c47780590bf615f447544438c1a110a16ccab7168606dc386838f140e037c25b8283161630320dbcab7071e281c06f8b43096e26841418b0b0ece0d1c0db803f0fd61f9c40b87ff11e224ec16c8abf05b6017a16cc14f02f60e3c14e831b03762e5c79441b7854a0aa416c814f11e21fac49d81b68b3f20845f9457d8abe1d1a0cac60d032907ae30c81ea8ae309c43e5814707be0f9c4d48e9089a724bc5e84479851636ac6588ba0801301c4004873d17a60b3a23ac65900850dfe3328042863f0a2c76841b7902e05ea070c08705aa2b7c0db80e1007106264e18475059d03862a4892f0e49026e07080e50135061630685470f761d6c3a78c3f057a04e62238be2818b167c3ed80b380da19cc394406d8ce611e4036860709a606242208a5f125d01b623c8c390f0619cc303831f00b202c406280b306fe048c210806d12b6216c0c2896508321a64014857d0ae21c0407f813909cd0c7e23c8e0d0f06242430384790ce62abc1498525063e2e94350854b18ca1054006816109ce0ebc19883390eea23d218fc607063d1226283841909111e1658f88e889a7181c33984d300b20c7e319863110b6106420a831e8f0719cc66e473983ea1a622e2c3d712b911fe17b828b0baa1ce21b3c13f17c90c561b385c5136503f63418315028e0f9c1f18eb7043e00a407e80f90bee20bc23f801a863f1a6434e84ed094d05262bc8cdb0ce6199c45b831f0aa21e0c0a4431f863e24323c1cf5f11951db674e832e8eab1f244d74707861a2cfa03bc07700ea24d22f0c7071d01172e1c9812f1d4116762128b0289831eec1b5414991a624544a4889304be28e43dd841f02921bc41b583391e1a0f1a221c6eb0d310df63358a4686c7017c000837c862f19ac4f4430f8ed2319a0fac3631bb61cca0e9c0270da236e20dec2750b9506960d28547037a25cc00d85e1141906f60d28a0d061e027434281db0a69069651c81a50f06074c2a38725077216fc0de41d38eaa09cc4f787830cd206940e98911123207d4212864683a722dc4f784c10f0619a418b854718e2069439280870c8e0ee43b68d7d0b7e074c22182d312f237042ce478393de1d5404e86848eab27bc2a38973003606944bf8755010e1db6508853c8ebf16343f3475989c629b236ec6dd12b11d5e1278b608e731d3c518807d009a39bc694472d8c1e01ba2e5cecb0f4d14b628885ab00ee14b2056c0150b96142c2a98b2909120fd40a0873d01591c9e029804d01591c962e18bfe8c83190411c863c8e430e4c690420d8ebe0832388c7cb04f2142c6f147038b1a2c2236dc7b30df609d43d146d5827e1f2c392850917c90eae33283aa8cab3a1c4ef86548da71d24496892e8d9b154c68446c78b6635b2353c7c7171513f614584fc852f1f1414b469194ae34aa08fc7cb1cae0f8c1f0814504ee00a2027c04f023e001a027c04f023e035a33dc9fb0dc6327233ccdbf059904d608381348c8f152449546458dc6264a315c6651a59176e2d783930f2908a63728228895b051c3e589bc821f043c3ca43fb87122b9a059c0c501a602cc31941958cd212b41fd89ef052a0a2c0ca40d38c1a034a2eac2f7051606d4166898b011f049404743fb818e0fea2cfc6670aa2280222fc2e5001e181422f8b9913cd15e63e28cee8aef2f4c50441958032065229ac92f1b560ee40d5831c8317062c4ce446f8dca11ba299cbb91ec10d36353834d02ee313a28fc39315b11216370846f87221e4a1cac65f04da356a100c7ad072a0802221c6451a950ee62a48baa84ab0b9412a43a78bf61b6a1bcc92f170d078672f8b3083b31dac0ec41db852a28720b4c28f02d106a61458aec833714740d4416185261f0a0a5c28b1621033637e8a72818f3aac5e9400d818e0032045c0cd001901be045800c80c7018c006404d809a0032029c053001900ee01d800c8013002403740d78012035a003c00701ad023e003808e80cf052c03385d50ba6277c0b040678296019c2ed8161969e0782033c1610c520a2c0a58035006e019c21e819b1d1a076c568818d0371019e0a58067011607867158a8a80cf058401b80350c520a2c0a582cf088627d42a18e7b076235f44bc8d2b051606341598629001a045c03383790706107410c869a82c30a2c0a58b11010e36ac1dc83b708862dcc73d8b37037227ac006414b8e921d3428f892f0a3a052c16882cf113a18ac1d383b11bde2dcc0b0807d090a11cc0df883908de391c3d58b5c837f10f42a6854082c31d340a582d1059e37bc0b0851f0a3a18ac4978749037e0782237c97b0836391c31b872708dd07862628e4712f5058653d81a4829724bc28f874d00a202340a583b11b5a057c71881608297078449780870c52185c45b808d0a3e021c29a851d0e9a052c3d487031e5d052e497814b07120e9c1db8def1cfe21cc2878051114623ac465876d037e0cec14182dd11de23c45c182a50c02016c3e78abf13ca328c40941e18a6624bc043862911e621940d241818302077c0f0867700310f662a0853f0baa174c1ec456f89ee155e09685ee8a9f1af447a41438f6e37140a1454b818a) (q (ReplayFast.packedGroup 6 0x621a3c60915150c960c689830c710bbe3318a2f048226b216cc2f70e9a1d2423f8690857f1cec1dd824f057d030e0ff81f70116030c24d8028855300d43b642918c1a193c3498aad1689098631a83f512f508d62a383b2845b1d2449781590c65089e3a48652837b1ecc36d86fb0df206f2103c279062236ea006c00d005107ae0a382f90aa619dc3bd8015164a26340418489005203e407d87af0072140c5b784f2838b031c1ca41778cee2bc20b6c2931c79054e58e804e829f1ad4221412384322672060c08d1d1102f63068e890cad02ee4db8260816f181c4a04079851634ba023c60d17bd010e18383de8027006413f40058032291a000c0bd11ee00040218767068e004c3bb829d16ee05dc116400180861d9c1a380130eee06ec0008729180900066428767068e1ddc25b800504220a0c3ec820d10161d1c03c839702da011c0008a7c80f31d9c1a38777000a2684503814f00f1010e0db8013190a1d9c1a38777096e001410881eb0506235c1c789a1140e053c06f87eb10ba010c3a380798abe011a021c2111a35004e0f58043002600143b38347190a1ddc10884b700f202dc4d0814f186e32143b383470eee12dc00282110fce0a0c1068153008e1d1a05bc005190a1d9c1a38777096e0844009804300f21f644168801036e02441de828309b6083417782a5161a1d1a03cc1b703d624743b383470ede0a0c14e831b01b2037c602832305ae1f2c0a383890bb9010e0098767068e0a0c3bb82350086037c0bb8323111a0e242564047800a32141088767068e1ddc25b87eb104a1f64405828317e6011c060802b021601e2021c1770389004e0f581b70086247443e80130175010e00281eb036e1d9c1a38283016e089c021887f02d605d448782df119e2c1c1038e790ef2162c48286b50245081e0ba890f02e205ac4a2820710a230343bc4207839a2eec48b4043836e089c05b80430ede0a7418d88970f960be41034227816e010c3b383470ede0c6c3bb8177044e08b660281c4844f1f2c14e82d7040e22320e2c767000a0d1c3bb8c85096e08440b6885082ef001464282110ece0d1c3bb84b703d6071205bc00503d61d9c1a380b7190a1ddc25b821102ee071645e82e1180a30320bbc1b7017621ac0b6837f10ed05b60028c8504221d9c1a38777096e054c3af40bb800a32141088767068e1ddc25b828305c62c1c42881530fcd02de00281b70ece0d1c141887f0522241405d88970ce219f4332890f11c6245c0bb816f039a17ec3a38d0f0a3202dc2cf40bb836e001414889050ece0d1c141817505be243c58388cf0cde196411388e3122e162c3bc84b1095602ec21585ad0dc6137a05dc1b7000a0a44141834702ea243c3b3890505be233c0b8816d0cb2245c0e687d710422fcc05d87d30cde238c0078bfd174e24d44d0822d03890a4623a837f1e5a243a113c175128a243c32c81cd122d010e3e58505044e0a440db8035000a07ac3b38347190a1ddc35084b70422010c482858d181a38e40ba873504f2225a148c4d1036e32140218005190a08443b383470eee12dc141887305c62c1c4758b8f17f5010e3508b2b0085089e28287cb190a1a84377872e814f029c05585530035081e13c8e8b07ce089c09f87110072006468340e78a0a2cb439b8b2f13521c62002c283068e0aa40f58767190a1ddc25b80e7000a185c6068283068e2c2c1c48235157e1bb41708a4b05c6223443984ad11950016141834705521d9c3bb80e7157e06dc0028041040e017c17188f2840f1d9c1a38777190a12dc05e82830ff6200440387d91866081c5858913064a0e5c2af80c0800b0a0c1a382a90ece1ddc0738c85096e2afc0db8747000a0b8c02d890f18ea0a42002c76705061d1c642834705521ddc07384b7046a2afc0f581b705b2243c60682e1040e22345e68325121600fc3018601000a200402f42d98ece0d1c3bb80e7190a12dc1418c3305b108d60f588f08247181c09141eb836e23cc0f580bd0e1a3214351876718aa0d1c3bb836311ee004c1f880df16a608d40a78c9f10410fc664286a30ece0d1c3bb84b718aa0a0c3ec87eb041a202c40b88250e8e05ec11a8047029e304a1b1c767068e1ddc64284b718aa0a0c55f82a905c6039c16cc7d90fd62004412836283d71d9c1a381b7017a1c343bb8c85096e3154141858d11e623dc3ec87eb0fce2004412801302a62afc15482e306c5054e3b383470eee163464284b705060b6434140bd8ece0d1c1418143190a1ddc25b86ed0e5226141528c0504221f643f5880b1002205c41288cb046a00fc1f880c10abe02f43a3815303d623a45f586010c9a23ba1f8c02b071a01e603c89a0846b1d9c1a3828306462d4c11a807882a70d1c0a186ed0e52233c3b38777180a321425b8283130a08443f58825102e14443a381eb02a62fcc2ae83f117d51ca616e88ca8ddb06dc4794683841a1d1a30cc7b70dfa323a2bec8f10d4623b2290c7b30dda2c6a113c3e11d6e089a16cc55f0a32053c5a9420d842220540f541b78a4203f60db80fd00b21f2410687e111d908360db80fd00b20a7430b8f4111e21984341820d03d321cc0f482df111906de0db88ca81fb06dc46582fd01f907a67b2898481fb03f43e48d6311da3d045c588f081fb03f40db829d0636232c47688530f1a1d5470640fd91de) (ReplayFast.packedGroup 6 0x1963b780d280271f0400987b502c60c0413987db076619a413f89ef08a5004e3da816314fe2b9447a85510f8a004c03288a2802719d453f8ae5060227bc2a887c5002602ca050c667046a0282276c69d0d3213b43b640e582ea31ec55482a301ca208a3adc28b05a2365469546cd8c2a3672162cc63050e1d6a04ac34f012a38b403d40a5810e02944978adf1d3e2982052c08705262eac2a184471d3e2e8416a8adf014a0b140458adc8d2b0a2c63081a91185174e17a828b18c206a434a455d8c1618142ae873d05ea1b320dfc14b1bde021c2e981be8f7310d422e404f851a0bd41d881a912ce013c16747b7850e1f5a3d8c6970d3207fc0068c808f5f18340d789231d16356c6788bd3011a3a2474d47ad86ba0a3415c82b5060a064a3d5c2f105160b323d3c92f03fe267a3d2c95312c607f45b947a383fe2bd2219c6d90e7e1d0c1428287090a10cc31e479f836a288a3c3c3690f070a2c3068a15125e06d40ff89230ed91dee0fb899c899706343028a9f1602132c72847678db23d543b344c189820ee23bcccfb17791d9e36c89bf085a3d6a208c42d0fde331c1a240938126104225ac4b1096911b623685ee85df142c3d982ee8ebf07f430389fc8eb714543a344a185f60a4c0c440c38a1619bc397400d83fa07dc0618039092e1284006475184f20c141f0420b841e082c5b547498d5a1f92396c04b19011c9e4d28aff009e24fa38fc01b04c91c6636387ee8e2317ec33d85328543187c15087748e1f08dc32146fb8cee06342b18af08dbb007409946038c061f5a361c05111d51a1648d805112050a6614c8d388cff24bc2a1467391ea218c46542cb859636fa233c65d0c0a1104497808d00de105423384068c8317ec4f686411a6919b6145895e86530ca456541058e1e1b741e38105079907d6302814f0dd607d2317c3551e7d1756451814b11d112be35484ae8b8b04cc1e6457985d62f0a2b2c14705ea0d741cd83e30f9605722b1c55d1c3914c605980d289eb1c145b944e19c7e301c0c589708983076c497447d85e214242828e8b023d10be13c8c7c880b29ac41a41b7836e22da059c05911de1014465842f111a09cc47b88eb053a11f4336867311e2383400d86d914d202cc14986a10aaa06941818a090c0e25b439383f90806171223ec8eb04e623dc4f780b311e2266c2bc845191d235d446e40b384e623dc14e870d016638341498b39141203dc474442f91d61f044788ae50d8629fa202c27311de01643b787db080a1f1413988f719d615442a388dd11d229143c28a48880b09cc476805911d610142c5858d11ee23bc4658763111a20f442b87d1083f176c62287ee880b09cc47b8ab711950e1e13988f70a8e35d447442d98baa0b6422843478b5217ec298883d086235742b1842f0c5d0af60f78aac853718443078141139d0a4668088fa84d3332447b424585160afc55d81b51b0508be3348e0509ea0a42110c0fb0bed075634c8ddb0e6902be09e8083015d02fe2d489c10dda159440480be82a70bf41cd8153059e0b341b0804f183605840dc41958aa209cc4e58e2101890616433822082930d1c34140f5848a06e2069c8f50292107c260819504e623dc45b838f053609a40c288a50da60ef43dd81d50b2e016452e8cc115aa250c07780f501a613844ad860d070d034e2c284a501a506163dd85470eb60c043dd85470eb628e407b871f03aa1a14392895f0c1a061415e822e84d328e414d827308fa23ac13488f7116e0e3c66288a485371eec14d4195898223d40ca827311ee22dc3dd81d515ca2e220cac41f098223d433f88b7080a09cc47b81d511d22e240ca827311ee1be602c88ef167223aa202c7bb0a8e1d6c16b82830602101233fc8f503aa23c2260c4c111e9107e465837711e9052647a85511b1e107c550867f0f7609cc47b84c102910cc604583308ddb176c53589328db7322c62b46d3998a23aa366c1171a551a4e0ac81b88cfb0ec45b6451d8c121474551428f851e3562110c18d0cd226541108a3308f601922e3c161007113d601284f5093a299472a8c1486cf0be406381af1d2508763f5882883cb200c3f941e383c608740f240ad8cfa02b2177c6630de60bbc74242a99dbe141428483670071054e17e89b90736054c64040ed851a0ad41598a77066a0aa402580ed000e035c0a0423f8dbe24ca051c6290b8d0196186818d0e0e08fc00c80a30ea238740328bd6847f063433a830d03c6079c11f8cff14b50a0602982808d230a3464841298252374a047c295011d1a0e5e9806f1a55194e1d68c0a8c5f18bc246464d84ea1ea22b9c3b10ae6259a31ac60d0dfe1a7a317c81d12650b165e982c500ad17462e88ed28bbb1fbc3c345d9942e3a1c6ea80388b5b2f4c168459f93ca22422b8c4cb0c5e3b4a2afc6d9136e1c4a2aec6090c1605022a6cd231585140607488508103020429e44f395fa23ba26fc8931122115c44a408f85a2023c166422f924608ba221c1470a9a110c68444759cbe11d226dcd93032512ae027853e88eb050415a423d847a2c8a221c50b1d6a15c418e442b828e1b320d9ce5f03650fc6220866b05f214042ec8a5f0e590f7e17c8aa4872b3a1c736437f888219ac369893683b70bfc0ed4363831a2dd41828671031a09e40f384731cae0dc4364897d0c72182470e84190282))) (q (q (ReplayFast.packedGroup 6 0x303c0fd823512bd02be350860d0dfa1a64066828b0e1209d4057803912c613a41848e0b19f6195c10c82c10565054e35188d10b3e054a295c3410ee2235454488d089a7110452f84d28a4b19dc31c451d8c6218dc33b885a8a370b8c45b8001110101b6302806c83c3198c14584c105a20b3416186050c1e2f340f044c18c2206d433c44b18e2612c438a424b9b56092c0a5410f8b66043c56d4267863a1302062c607018902ee05d8266870302841c04205850a08120fac65903e905761cd815c8593028454a400d8d9a0032161c2c3059104de17a81368667182419944fd8046239a273c55b0bad138e2ad85a2800f156c00340d78ab6035a266c55b0a49129e2ad84a68977161447544ab8b0223aa252cf4311d5128e6cf88ea8193032447544a18aea23aa065c0cb11d5034606888ea89331264475449d8b9a23aa24ac5bd11d511fe2dc88ea88f316dc475446b8b3223aa232c59711d5117e2ca88ea88a7128c475444d8b9223aa211c49511d5107e25288ea882f1274475440392b623aa200c51b11d50ffe3b780a10eed0ff63b780a115110fe63b780a110c50fd63b4852a83eb1ad40fa43b58ed21bb20aec2fb02b90ece3b4841e87570284339434d852615ca16dc2db0b950b2e16e834c80a3183409d404f80a2013a164c2c905950e8e1758a2a870f0bd423c437d8ed2176a056c2f501590dce30684e686cf184432442958746376207bc29501ed0cde17a86948667397c2ae43319d16128218cc66b0bc10c56335836682ef0bcc0bb431385e213f20edc1db0a6905963058164861b1bd45bf43038c1a248a180c3050bc909b632f826c83c70bfc0f142fd86161bea05bc6c1016d05a63058168835b0fd4232411b823606b2127ce8700fd078e04381db125e093a00ac0150cd6078a17bc57f11d50af62c188ea849f06bc72d82d30e962f4c2238e9b1d1e150a0f2c58711d501162168c4d008a1b8c37281e483c706bc063837d03c632e45704247810e076c49783b90c8e0c740d58761057a091c127874b17a60ff434f407f8cca06bc1d58b7113d210043a5807e85b3150c271846b08990af604382ff05a10ac6304860b00dd00260048b9485370024599429980123bb214bc0091c8d074600481d085030024629427f80122d1a13dc009063109ce00487cc84d3002444b42458012235a11ec009123908be00488fc836f00242ac41a5801223ca0cac00911590616004887e82db002434441638012245a0a9c009121d0466004868a81fb002434340f7811a284a076c2bd0c9d034e30483f90c6d0316149800b076a1474545868107f218dc0c68c9b1b5a0ac42b940b38a6e0cc2006c699001a1a5a058c75f0c9902860508538815f09d457d40a180a223d43b188f6813b0ba444140598de62c6a004c0b1013a002450d8c770f92028404e800913ae02bc02c88ef070e23aa058c0d30ede002404e887504e619a43aa83130fb5027604e88a2815f23743ea800881430bdc6cb8d6305b101b63a5829a8013034c3b7827311ee002445b88cb071e01b404e88a3061a02844338669030a347421185470aa22a746b286d70f0a183411740a184e623dc02c88eb0142151c051ccc511d10286069876f04e6261c38387da813b034c00481b680db002445b827311ee034c03680fd114501b6069888d001222dc465834104e623dc1c7876f013a0654050887305ca01b4069809d0a8e0eca050c29703490276069888d11961dbc13988f711d2027416b82e510e625fc2aa87c511e2031400d80af0df2034c1398009116e232c47b838f0c1a09143c28d64813b034c4468009116e232c1a0827311ee0e3c04e886700d9027646588e904e6002445b88f7071e0164369406d974623c2032c1f7065e0ccc3a5853707ae252c1fe84aa80c3133425f869a8027185414c400980ca0024030801300da228a009c061014202c404e827f00260a4c17b83730eb637ec1408a5680db23d41de80b280c30284139806511ea00241de80b1013a09fc00988eb0eca0a4c4af860d00da219c37582c70cc2228c6ea864f04f612ec70480610d2d01b61de88f50eca23c407682f71146028c49d806d11d903b647a876511e203b4439888d0eba154446e80a308be11fa076c6670cb611fc05140a180ca23d400480b1013a09fc00988eb0eca0a4c18180a112be18344f08bc911e2028c4f7865b11da03b43518aaa8147228c49d88ed0cb6105a050c30304e602c404e827f11d2004c47582931a5601cc13440098162027413f827300ca004c14988cb05fa05b44dc80a10e7a184c004815319361f1c2a587da801302c404e827f00ca232c17e89b901421cf414986130e9e0ffc2018acf07361c9c00986a713c23a2400d8b910d2e3434004882e8143232c17e89b902da0e6c058809d04fe004c1498ce302c20cdc0dc895f0d4e014c11e8dfb02321f241f3409d84e6019400980b10526027446582fd073632d4180872701ee2abc4af8162813b09cc03288f505260ef42a383b3013a0bdc0ca81a501421f6c30380a28143019447a83bd0a8e0ecc149809d032a06944788013111a0bdc12f895f0c1a1e0c618807d11da29dc18a409d877a228c298809d014203dc4af43b38f8a26244ed80b311450c0617e80a114f62b243ed427f8a4a306211ac3ff0c96014c16a4163982e184c34140138026) (ReplayFast.packedGroup 6 0x1a6445f8ef1178e195c600821717a903261c8838f07261a240648d0111d1032634486070d7a0e2436b86d90dbe08fc5b68697001a1c6c40e8ef1137626746008631180e064471f865f0952191c47c803b07e9025604b838f11e20ab445b838907260e3c1c880950191056e0658028812b0a4c729899d03a2228c394815b01c202520adc8ed0596237447784f30c8a361c219864b12661fbc07287e51a6a0d3c65440e18e021bfc158803901c209ec04687e2812b23b41498e53133a074445182cb11ba149c5b6849d125e1da418787910fd21fbc2d288050772056c43985fb012a192c3e842ad91e2025c064838f07121b5c36c815b916e23bc5b6860d15dd03261c7838902b603220e8c29306d20ae40d48b5682631c0437f816b0261032646e88ed11d2189454d8d01019223bc0b987010dfe05ae24a803882b70e2436b86d9019323a445b88ef052618343458b031992109403981d1059d025e478809701922a743c987690d1222da064c6070d7a1b5c36c86970d323bc4600863102d6085c0ad899d180e032457782ad117e05b40c68a4b17c10ab651185bd055a0642064c6bd0c0e1b5c34c86971de2300410b899d180e0ce4318815b0db2279416e8bb50f2a16940648cc511f216f444740c98c0e1af425083230806032425542dd933a1af434489ff198a064432f88f8812f025c16e433798ae1c5216ec8ed05ba18943c987970ed2169433a42dd91ba23a454d86250f2e340447785a502e7119430681310e3606c2098c7010dfe00e406882bd082e1a347204097812e23c2086c7f901b904262d980dd975a22da05ace81132e049415f40978db2237447688ef016a025c45b810901ba0b9c052c2e9014904265d6876b06fa04342008ee70cda228a06ec5270dc21b7c36c823f0fe61fc406e84fb0c9610342fe87b881bb0cfc4f28131014b22341238872812f1b5c36c88ef0c1a1a2c3b4871b133a0c6c29388dd0dc21b7c3b786870f2a08fc3f487f30fde169440e880510321fc4052887305d20b743a085ff0bfa068c21a8deb0262123404b80e901ba159a04bc2e9103e20242c988230fca09746498567059605cc38b81090a1a116c04b42dd85d2192c09882dd01b20d3c4a189ff11450b7641187e50412187a05ac6d911de183446e86df0dae1dbc4748cc508ca1a2c45b876b0a3e08fc34a8323004a036405a82e705d20b744468873066e228a05ac0b50c960cf2191c9430b6d02d640f881d0e8617f45ee8491016a007c27d86a5081a164425c40b5867e0cf405a83228d2b183401386c510c21e3c5e38e0d035e2f8a345c71b052606c424a847f007207f41d689fc893b11e40d8c465093a105c20f8e3f005206c40658224893b25dc24e46898c0e1af42cb84650ce616e420b8e3e8d0f0df433fc4790ceb119420086690956105c0658e3f16ad19ce23287888cd311e4232840105ed17762d784b1173612142ee466782960ae20d8c4030361198614287b687170e2c422462182de188232dc34f1045192e3528a528c93031c4af43ef812209ea162cbf10589000e00183ef16f1191e309849b0d2d17262e480d11c7118d646582e918fd005617f80148c3b2a742f4876711711846466838f1171183e1d7812a8c171794304ccc50ed2274447c45e992420e3c4604131878e0f2409781308bcb248466288fa8bc3129c34f4343861218d20efc28b02fe077a120c8db05ce226a0efc1a706860b440ef812504820eea2edc1131ad5023e0da808e826304c412e45d788a60bda075c505001614dc559897703fe03ac1b084eb18be17ca15ac6070c2a3622110c0291de60ad40db82208b9b05141ea87bc87d3117c2ac8e5704ee1aec2f483e88b97105c34e45c98196128455984a28943107c309869687af07dc1eb8c35094228d22dec605152d130e261841a8b0b07f438286988103152418e892f0b0a0202238c607028e165c61a85bd06be11c22dec1470ab216e420b8e4501fe00a22dccf4f190600e4201849505ed165e22984fd1906165a2dac02f0b6902ce673860d0d9a1a5c229841f082e30d401c8e45016508fe370823e8aff183437f857e8b6f1a5c20b80288a1b187431185ff041e05e207fc0cb044a03fc2018063083e12ea263c4c70a19168e3028a168b3300a406584aa8b2f1564201859588a6161e23f82f68b0b15240cd4583882e0bda2c0c6d702cd15fe22986968aeb0b84446407792d601da24ec465093907e62a281f88a7f2b7c33f42b1938628dc16741f98cee1134497853f05622bcc03741b1894612aa0b2c74d125e07e47a981b11816021c0b245739d0e337c6ea80390a0a2cd4399455d85ea2f12223c0270046138a203c00b0c1e111c497840682cb05a40b2827a8ab7181432c85d88ab3117c23580288aab1f2c2f9829b07b62a620e1c05d043a070a2a8c271049a1cd2124c27104921cd22a5c50508fe17ca2a3c46513fd022e045812a8a7319c43e58279027e27e45f2453588323182298c27d18423972239c2f508e60e1a24ec40305ed11363058acc876f1004537414994e2052215cc36915ea26ec02582b505720bcc53b42df893a113401c42758cc6134a11ac2df0309086617b8f2b097501fe0ca82d7050201fc13441fb811e014c16840cd8c22183c14582f50e7a396c03640af8d42228c145860d0dfa1a640578dd5076e)) (q (ReplayFast.packedGroup 6 0x198c5af8a751baa10ec0da837317a602241678389075e368c459415582aa06920e0c7cb04f20be40ea824e82ab001c05083bd0e1a2f340aa81c111ea228c476888d10e63da446e8c33176e003c0e141c1979a055437587cb0cc6142c53a87370332094c45188ed111a05d40e040a1800e02820f9c509036e1554613813f07b63bd4273400786ee001a0eac13f074a0f9a0e9cc3507c9001617c81e30009074674582b0839b181c1eb845309f906c612586931b55066e0cd81a19d1606220cdc60d14ee24f41a18110831721cc17188a282c7100416f816282e71624255416f8a5a20d20b2c41f03c9058e2eb84ab01a200e20aaca41111904c611b857882471ed444641038ed20ef42d486c7198a29ac1c488351ab62e22070c1af1d2e356c14a80bd1d1609bc2eb40dd897a129a06dc3d909ea150204ac1cd0c061d1a003c201000d013608b818d01a60132033c2f3031a019c6d58ee880d71bac4c040418982100a003c1a511ee001c04a86cf1196228c39488ed00d613cc68a8bb5116e0e3c141833b1496366c5d68ee704120102035c09511da1b3c45188cb00d62f3445788b6812b1adc3df809480830c84152816f0082158406d81028193003c6234097916e339447440958f02119436786b70f7e345430388410f02025c56a80951339025e3df8d7b02461bc204ac223127a1a741fb84a680d7183437586b70f7e339c163899d0f1638fc2848bf70cca0752032c0d1092a12aa003c0dd012e02543b7800700ca153c3038e0d018201ac545892f02ca14d43a940c18a8a19740cd8bd302c501ae2e983870da210643a94065800e037404b80950cee04c435e8607019225c40fc815512ca10e421e8ad5094d001e06e8097012a1af430380c102e601ac2f380071dc22abc3d3870a800f038434486bd0a8a001c6038af7133a16844978064800f181c71f836d0832074c0038c1a830b0a4c71783ad04cd058e32e844114be288a0aac789031618ca0a6cba70c7d04c633b8117031a17e407c83bf13620c9206ec0dd11ed038630386bd0cee2ba427040dd812e02540708bb501ba04c40a686090a4616a4308414d8c0e1af432e842112e2106420a896503de129a098c8d50bd2179206ec0e1176a025c35e809508ca19cc06e8c6111e21af446588b71c1a0e3c33b844d13a2100c32488ee81c3025c30386bd012a1154149868902e61da403586d7052234043c988cd07120384729867703e6009427040e18ed2223c3c8830f04be177206ec50708320552035c6070d7a1c6c34c899d0a3a01ac60340c1812e181c35e8173012a197421089710832105471f84e10a6e216c2764097834a232c07088f1012a037417382e902c6030404b82408183030409886d9029a2a740c1c887048e21ba0a6c67f0ed205320b1c635048e2dda0a6cdb7030504c6098887a81c3232c07088f681cb100423c853a81830394060870106390386070809501ba053431240c181ca03044e6414d8dae03945fc4131848e224a072c60d0261038647b80dd0cfe025447880e111da1da4242830f06fa149c22a8bf90f260e240c187f30fe2206427988ef114618fc4f880e507da2a040a640e181ba19fc3b480950c1a1e1c14981310dae36dc070413188822984607892f063a24da096c3cb1b160f2206ec8f70262037412288b7025a2a72063c60d0cd606bc0638678825b03741178131047a1b640b1860d0dae091445b838f012a3314232812d0342065412b837b062e06a413482e5030904b611e8245116e2eb42d2838f198a1b6436b846502c6183411e8245012a0c5c14c82690cda097c09640dd826218944658bf9026223a40d885a901b906c630686d7012a06c414e83171c1906c604a81d10361095e4a18323004e1e3a0e8c8b711462eb42d281d105ce0ba4446801510e507461c784650c1a1b5c6a383170cda2234201825f157a06d41e584f704fe155a0d8c4650212183431d86d7176a23042f48bad1c761694119849311560a2c18b889512be0b9c096c403079629840da812d0ca209fc23641a389620cda098c13103490686140831704d104c609888ca82ab105c267414d82aa0682098c1a311e2025422a88ed11d206c445187290596340467b813109e623bc31e8d870862074439f80e50722095c38a84b10db503963f780e51a6a053432d8ca883a31e442428529058906c647481a31a0206c20d1c8f1012a1b5c36c86df0dc2074447688e9114623bc394860d02621da42888bf106fa00c440d81a3062e22347b48c6e83a323c436c836b036223a4477860d02e61df4662838903a106c61b484650a8e06c45ab868f01960cd20d8c369051a11942a38b570d8a032c0d88ac3162e11fc01c4217880224da0c1c28d0ccd05ce146836913fe1dec2764095812a06920b2c92f0f1226742d081831aa504c6306846502e604c424a847f0e360c8c01c836d019607f4561869f083e14da04ac09511ed025e1238882812b232c04b838f012a22da064c4010cd2107c2bb40958192025430386bd012e0e241498aaf0f4e24bc0b2803916da1e8c07085e68193025435e809707220e3c1c988f10ede03243bf88b9116a2df43f487f30062204440c885d042e34043398339055a18ec30e81bb02d90ab630b88bf0cbe221c173825f14d22e7425883cd0d66003c36e42178c0e1af436b86d90d2e) (ReplayFast.packedGroup 6 0xffa20ec13f0f96142c2e185450be9103e45f88b91aea22d21a4c349069630321f3c66f07cd10360088659029e1ad43cc87788817004409182930c0e1ad40aa859712623a7401c8c5d18361564201806487af106420a8e45197a0f5c0658f670945101e60d8402803b185c38688cb003a23a2202c1610072125409e80830c1d0fde200847902aa32f422f84aa87eb1f2c338827903aa0f9a1f9c7cb0cde142c30386b507ce18cc09f8495074a127c2ac85f28247048c451417d880211e42ca82f71afa107c2a1808d02fa01ba1f6c001118d0f9e35a82448247048c14443e58e4617ba1ecc06502aa16542e343d787362542050c5af0fd9025605080948007028400142a181420a82003c007088d0f2e05087028793028429543bf800e138a1d9c0070a350d1e05083468757001c1d540bf814202fa1d4c0a10abd0e160038d0c870702846b340bb814202ea1c0c0a115890dee050867a86ef02843634373814211ba1b6c0a109090476003811c86d7001c1c0432b800e0caa1b4c0a1141d0d6e0508a6a8593001c164434f800e1f6a1a2c0a117dd0d0e05084d8867f001c20e433d81422fca19dc00716b90cde0508e3a866b0284649432581422de2191c0a118910c860508a78862f02844e042ff814226da17cc0a11a150b960508c5485bb02844df42cb814224e2162c0a117cd0ae605089d0856f02843c842ad81421e4a139c00704e50aa60508568854b02843ca4299800e2362148c00711010a2600388f48507001c48f4281800e246213fc007124d09be00388e484d3001c47f4267800e0e12132c0070705098e050877284b7001c44c4259800e231212bc6af0e91007605083f9168612dc0008da317ce147c23789330fde207440f8831101a1ac400e8d8d0422163c09985bb07e908763e5825682c7114c0f2412d81421dd2083c16305ee07f41ce841f082e14dc2cd40318142004c5dc85fb04a600c4083839309b208740964031814217ec33d801302ae00c41aa882904c61dda12bcedf055214240fe8e451409094e05086af12d21dd2127c0a1048e0d2c66a4247814207742fd867b177214cc5c78cd2848b1f2c71c872f0e62141461d423d81420ecc66b87d082df05bc662423b81421d1414486c718c61f744998b03108e0fcc3e9422f835e36b417f834c845302846bc422399ea22e210bc0a10d52162c3b9420f814214442d48cc50bb61012103c00d092e32f2102c06503db15fc15b4171814214442d48d0113821b1c53586e680bf00740b88259173e0aac1e6828702661fdc02f41c78f962f2c18e41c3828a070a0bac00f02e903a605083fd0d461dd4074830f147e162c0e3835b0fa212141be87ee838f083c12d86230e2e071c22d8ae283d31bac306850b0cc61ce20c5c0e90c3e0ea4107885082eb1f943f3880f0ffe04d401e4129814214446628d010d8e10a411d86e6802300440d2403f81421c82008c0070142004445188ed11ea23c449d86a3119600fc2798c7b0252223201fc0a1000e23d447688a3002223c449d863b007e0b840008e62807f001c05088f5114624ec46586a307fa00046198775116e0d643da8619111a3da447b8bb718f62ec442887e50fa21d043a185fd18ea0c3c49988431552123401f85af0ad105ce7b6840315ee07fc1a18e9c805f028401789b70345055e0508710826b028409a41298f6a048e00088b682171f2c0a3826509de099c00d40118022069202ec0a10e8d004e05082288023004c47684f3021600440ba403b810e2f6c1334011800e23d44518001116e004439480218f6a15d2008c00701421c3445188f511de237400888e9000222dc6c8867b18662ee402e85330fd620940f681290a1e2abc60b861300760084102815705b6048c465412981421d1c5f882870041017605080d90e060d64589847908021ddc2e48172804300843e8884d0f9e13fc205842708b900460508d910cf630cc216805d0a2614544f68745021e14cc3f78345174e08043ef82e30021043e050810e8217228c00984f3025223b4477810b02eb148447b410b800e028447a845500022ee461988b70216143c3a28201031623a42a28aaf182e184c01d806f02ea145c0f4418b8a2614540ba410b800e028447a867b000222dc02e88e90a8a042c20080e503d2305c2b6410b800e028447a8d9118662ee438187d10a660ecc2d788cb0f2a1f2c02c810b091d04a64518129031508060508359160a1dda0bac0210fa220fc3e7840f0c4101760508d910cf630cc3a38bf10d8e0a1c63185330a5e1904547817505c201720aac0cb16261722094c7290aea293c4ab8207025212b202cc5450a1624942fb85df0639004e0d28521000e23d447b88a311da016400088b702aa004c4744155914605545e680910402237400380a111ea228c619888d1ed22edc56b8bb1040a1f442b584290e310806375860d040216745af420988f210041dc41f98afe12842258bd314c207e2100c6eb0c1a198c5af8a75087606d45e981f98806257a0f4c479080214f20aac729038215d202cc1550f6601620e9c41f080d065e23c821680271bac3068bcd1eda0b1c4978197036a004a0e1c36103a505560aa81a5000e028431a8bcd04f6228c46588ed11ee21cc47a8f6903d20d444e48939038601742dd82a30d5a237414287e719961f5a0e1c6eb0c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a60dd81eb00fe09ba010c0210176008405488a90aea0b8c43d803b11f203fc1de801103d623840008b7d117e083c073407f821e07643b34021914602a4010807f0002056a03fc07f01520b8c1708107021615d400083b303d6103a085c0010305041e3c6800d021501fe05480210d860fb436180a901fe003436c81070216044c19085b30b6215d41de8001076607ac5a088b500fe20d2089c0011171042e000879c820f100423c83b9076502a605488a281730a4c083855908be08540e640a9817202a405dc143123502a608580a9017223e42d482b7017203fc054810b01760c6c36f86e10f1a23e428883bd001a182c1bb8834821702e434280bb0d8602a447c831b002203fc1de800d05260e6c08582b705ba2d042d98835046208ac38986a10c0e165c7a28039082e034465e410b8dae2db43af8607080627f403281f70ab102e605d80ff02160ef400886170636044c0a188f6805b144401685ab0172123415441138796085c17286d905720c3c15b81130fca1f443f587e7106624cc4038843102e0ea40cf82370256146431f817b0e86180415182a7091a1dc419a410b8d8623dc0ac80ff015202ec15c831b077a223436c82b70226042c10088e90e860a1c162896b0299042e36c82b702260b9408587e511d21aa416283a91069042e36c82b7022620cc0858399046e357c01741598f6a02ea054c8ef017632d400881430636185c07f83bd05ca1ed40ac83cb042e23dc36c82b9188a0adc2d78835033e08dc31f86010fa21fd409580a910d5056605d81590021041e23c8401020d05662008da08217044c41988550b6a0e6205dc8a302b202ec07f83bd0286000417288b9118e0b7436c82b9056e16cc41a82ff046e18fc3218743085a08040d140bb81fe02ec00082e5117e221c08583cb042e1f9441983bd02b604ae36c82b9056e16bc1cc8229033a00bc4b784590c85042e008800d08f2100436186070e9e042c5e940bb825603fc0ac821700020f2c05d815b8286231a05dc2e50fca209c00081bb0022185c1de86d9057202ec15b83890e2a060c42c8b8507d6067c054412b8256056600088be825711e420086c3002203fc0068001118e0ae41c4860710b2042e20f82f703ca15642358da70bce2182032c0650b2a00e207fc00d11e1039e188814708e21b04632855906c203fa061c5b3072e1fb2054c7eb0fce205c0bd85bb0fad0216200858280ff10b4387405f82b632f2006c00d010a017c03f800d00be024e39488a280bf021400681c1111a017c52082350329017e042805f002101fe375807e810b0694451800d05c615d4394808510f600342ba872905ae0fd400682e30aea1ca404288790bf60b8c14882d70f9615d413c81d507660a841cd86a11c720872042c7cb04f212b421781471d16039c3388010808b043c0224081848e0d2c2c68b5480e3110c085401d834e0602006c521001a007420588f70c761c34031c17111d1017e0e087cb028e0bec277805f006a0e9404181d507c6029c13b80f90662099a02fc6590c0a3a1c01c8651150614140da84450e5e1cf43658063014d0076008800d0cb2007402f85c3010201c4042884f04f614dc045c3af19d902160388011001a017c1d78ae680e30044006801d00be020432c85c3010a022c427827b012601c43508ddf0511024e04685ac80e3022c13d822d011a06d45e982cf024201c401280230836064431c408b91ee18144f486d707f60ab2042c50b0a8a11041bf8e768103170c01986590c0a09d42a4813d010a02042a08b6504c2006c0ac80a91302366407d83e50be1017e00886590b4618147438039040609ac60483751a22090c00886590c0a017c364841b1749017e00886590e6606b4548401d801a004400e85c3027e19642d1840d186a213c0468adf011500763e586590b46181401c820304d6289c68881ad174900360d2805f001a004445188f705120074477405f91ee228c47780c301260034091840b051204ac02f83ef030904ae0198035002219c44658293011a0ebc16582cf05aa1a840d381cb06f2280c31c40c38022024c0068123081604ac061827b030b00cc04683af16f5030e2a2866f0a16170c09e80850bde150400380c308d22baa095c54505261c9404683af114e24ba061c4891a0602a2049c8f7114623bc04980c3001a102c144870d07963114446805f119623741d5835106e60df4546858b1c5a24cc2138e28812723bc061800d0246102c14480110c2e1c340c28c4510e6232c46e83ab05b60d4416583730b161fbc11e883b10920e0c10884ff01260aaa061c545002219bc285800d0246030c095827b002e121c21e84390072194c341412b8a8a19bc28586070d6a276471c8e610d2e1ccc01c84e903ae121a061c01102460a4c04384c500720eb416a824d0ebd017e465888d06a20ffc2c5837306fa017c11e400d91ee228c20580c3001a1144477400d8186048c20581c3073e170c0958289002214e409f87cb0c2e1c341e586070d6a081c0068a66840f2374446887307fe098c1ab84b51819003628486d5001a32f2095c5c3027e1f2c2a480850c4e17c4095850901e20efa0e1c1230022181c71c81c30d6a081c34b41c39c721f2c01c8c3504e2070c365821c8187004420583e7083a00443e588e90b521ad406184218dae0ada1a4c2630692) (ReplayFast.packedGroup 6 0xc8c6aa89b5042e169c03d858d04ba068a09ac001006604ac2a28067006617044468123026a00cc3618217119623bc45b8d550682097c4da8c4b00f60f342c4856f173504d608988f0821b00040898123025600cc17e810d11e204c6000833305ea22dc000828b0d86232c4468d55068228244f286a1099a0e2464d82cc821b0434019412b822617ac091c1430065044e2908032821b06fc00041079c860002082c8b702073554465403380660a2206fc4c513bd02565fc8624806700cc47b403f871a3502019c8ef006600fc30b88b711960e3c04a403380660a22059c401016500ce47b81030066037c45b402788be00940134103800200fc178810306e211ac0d480790c522b04201841f0431040e000803f0066174422f80278c0e009c20b80e518ca3d12072c03508fe35bc15e40b9800206342924033817222dc01f80e500021f2c14582f108fa03fc0198001004a008c0a28371044100ce000802d01fe11f4178828b0f961b2c2e8803309920a6c2d282b70fda1b5c1c4872f0c5a0acc0f980910baa23bc02288dc806700042e886cb01fe0d8c30b875309521c340198589069100ce000847d05e20a6c267849b09d63a2c2738033011230a207fc00108fa0bc41b1866f01b6005c07f802506e206cc08f84151d1610dc24140ff800219bc2e8841915d5039e20f8e5e81cb000405c803f0f9611f407186cb0ba20fcc22f829b0b4a11fc24a82b71d1600e436b82710aa2092412840e380021f2c1788025028a11ac08f854b1d15036e00082f10cde0a2c1998530817322dc05c80db01bf28fc478403b80022d6c01d871e81b700fc06ac00106c60a2c17880710c521d6c497832c817300fc000840105e2082431480b906e217e40a440b98002024c05c85d0817700041b1847905e2082423e875b1b5218a4341818f0ab2073c2e88dcf09320af205ccc650171009e013860718ca105c70a40b98002009c2008607082e3d3c70a82df00161d4c51d82f68167181c058ca8b000100fe14488f7007e23b204ac2b9136a02c46aa8d49183d00fe01f88ee811b26d405881dd1aaa33143568850807f023404a85fb04a636441bd88b7049e00fc0618157119602c61c78342807f23341a0803f0219023614488ed11de23dc45b8095069e00045dc824f011a0bc405087cb08fa09e4138827707d2093c5dc85fb04a60234350837b1b2223a444680c30a6624cc06c834b0ffa00a41ff841701be133c0b384090dae310c11d833c812b0a2447688f711de025445b824f041217ec1bd82531772115c465887306820e3c018803f04a9025647688ef012a23da050c00108fa1f2c17881d501331a8471c8734812b2ee445b824f011a02141a74093800210042a2872513220392042c00105e21f2c04283e900b102362fd825304c61404096408580021f2c17886a107d205f2039cd9110ae08f2016c29d00010046201806480030694451800105110036149802c80030044006800102460a4c47b802d87621bf4058400181fe00b4039835100021ca41ff858d05ca00fc02fc36d017500b60398351001a0ffc2c482cb0d42048c0f6820501a20ebc203400d834a0a24039808511de003402f86c3114623c43c68a5106a20004394821707fe163447482e505961f943e887e700f6203c421896b0cc201741518095041a38b4016825f0b89021647780ff00be228c039835100021ca400886c3001a085c1ff812305ca0b2c1d882930b821a8403d87a901aa253c668808d0332190c21280db0a860de42a282970459017e0d2805f11ed01ee45d810501c61f9202fc2890002024c45180ff11de0b9403983f9059612dc02f40738002232a02fc351007e0db436c823d00be214412f862e80bf08f442882010e860a1431f837b1a69016e1af8b0e80a3117c30386bf082e165c2dc400180020692010c40108f2156404285988003000430c802080030a244518001004215d467a8099076500be1cb80a0800323dc451800100b601cc01788e9162a0c5c1498102805f016c000805100e6003407f82e51712008400888e9005e223446e805f06b2080456b83ff10e60a7c083405f90e60b74007807b01721f94073402f85ca181432e83d700be1154089802e80bf0d6456b8af9025900be16e805f0dc200ba02fc39b05260ef441a8933055a1f9436b84a90166086c02f4113820216cc2108e6c820f038c1d140e7847e24cc5a082ff026102e62d9811280a300340008147004201cc149815d159e0ce4722812d0d420142039c00d1c19000602d800d077a02e400088ab1162229443682dd01ce33142d48a3f0a5a0d6c41a4001804201cc0008cf5118d01ce05c80210022016c07381af04da33c403980011992088a073c0210022197c30281af038a09b44948b9319e2089c5e38ce31bf612540f240b98042026600881af131e09b452c8e8880b7016c04c85751145026601083df002101ee35484fb04c612cc231405b9146008400880e701fe0f7c293800d077a02e443988f71c1a22341cd8107042e237400782e507961f9c3ec8803102204d41d1809900b601ec2d7811397ea0a9205cc00d004200441ef8e0d073602e2073c3df01ce1c7a083cc09020e1b5c087c5a5056d042e1c482a48207008400685110205041e220865d14be119c29f40e78cba134a05dc30f042e2532010c0210511)) (q (ReplayFast.packedGroup 6 0x1f2c51285a5005e01bc00387cb05ae051c27786a1005212fc2c08d5680530004003828b1cae047c1df82b51d1601a449e8a77057500260008085002e00bc16b847d01c6010c0498029001201b436585d11dbe117c36b810f053501b6000847d0f9603f4050806c805300bc04282d70086024c00b80ff0012023444882eb10f10026000804301c60a2c3e5827104ee02dc2ac8029001201dc1ed803908461e8415e408d81422ac4046812c8087000423e87cb028e13bc05b85f308be156472b8277008502de23f816a810b23dc0008279014211f43e5812d0672033c3a8838916821b5c2e6406d825a0ce405b4017800201b43e5802f05ae11f401d8093010a035400b80fd00de1a84050872f04e21bbc0194017800200ec00b8545083a264424080bb000e132472b83bf09b6310205dc0010a8a10744c8803b002e12043e58925143e0c747458c0b023e104c341409391360bac4414085800202ec042809301fa11e4071847d0f9600bc16b8ab1025a162419c85f3016e09c413b83d5006600a43d5842301ca06e205bc7371ad20f82046c4f3031501b647b800104f20d8c050806d00df2ac42c688b711da091c477406d80020a2c14a803304f202842008ab100d716242ca404183ca0bdc0788b628067000451b8312805700ac11c85790265006600082f3035e265c0f181390032077c037402f851200b40368033011a01ac0338033008200bc035806d04e603b4131812d0b120ce400080b7021a039c2018c65001606d414781a902d203cc0db868f0bee17c4272890081db00cc020802f00d61a84036827301cf0004145810d016607e42018e8906ce002c3a9849513ee130a058c605016102be265800080db00cc30c806b00ce02bc00086a1006600bc302828b05e2132c2b884610ab204b419c806d0c520386201810c816f00042008479076e039c17b40af80d600cc033808880db0004178828b0566061c201818f0c0a06840368ef308ea18b4211844e80d700cc017865901f6053c5ea806a80db0004178828b0982100c03681a103de161a02bc1190982012652b800105e20a2c16889a50a860e9456e402f8066015c0178049015e22dc46585cf11d902be01680af1569012605b802f8a4223dc0248057116e040c38680330c763c6401788cb0ee218941c78bad078e137411986e680af00cc30c8057016f019c024405780ae00cc290870d0092010431d809791ba23dc09488e880af000402b86b91cae2c4c019860d05e21f2c0a2811f14aa0e9439585d880af000401980570dd60a2c17887cb08fa01c45ec87350dee025c1598d4d079e269204bca7703261a6c07b83090071015e375862a80931b0c04b804901c200cc02080970d8601241a28057016a16243618273080211e42ca84ab098e02da02bc0970d86012402b80e1916e038446d89210b9e244a070c103079203844868f250b3e2342070c6a311e1015e3618041009200cc02b80b5816a000202bc57f00ad02de2f985ed0a9228b202bc0010c1a3a044cb8ee1146d012604b80410066015c05b86a1025a098c19c858900920464000860d05160bc4260840302220aec10c868d01d901260008097016e1a841318589025a0ce401983050092048c000828b1d020e94070410580960c0204bc113012e1a84082409780661bac04b804103f1025e000803300821bac3068401012e32640e98f14812f000404b8032824300040a58dab036a277c0a08120822702dc060c0e3162502de044803280af015c01940978c1a128478a408980020bc414580890afe068202bc40102190106019805700820004361865d0c0a1bf405b8b19164e193c5ea843f08761782020c0410226025c01980c100ad044e019805700021974302810d080606d40c38b27164205a202bc02d0066010402b808d815e041202bc11300ae0104082405780ae00cc0958127008237441e4808d0d46054c7928912811b015c0208921121a235447d85e9011904ae00082f3018d049e0cb8032821b19b400040418286015c03380010066043432e828b00020bc40208a70821b000402b810d070a00cc30686a105e20c541318589025a0ce40938197011e044420182bb1a52086479384530625049e00082f10516066c15941238002100c0bf807c821b00cc08680890227015c033408980020bc4145857f1d160c4c3d589c30562338c0da8039080602240938164821b000401983070516068401980570afe019e47881c911ed015e000803300ce015c18c82ee81f700043028c2080af019c019804700ae025e465809711ed015e000866314ea06d43068395176610ec044807b0516100c24a84a503d212ac02b80fb162501ee00081af05e6078203bc7cb027e12540044067806600fe000866305160bc4260860d17660c341ca843b01120c4a019c28900661e3401f8a510262044c091810d0d8623c410b88cb11de22dc46e88e910e6355419189b5068210b454985a700f60e2c1b48076807f000409881130246043401986c311e2085c09588cb11de22dc46e88731aaa0c8c4da834100ce01ec2c6838b007e22345cd87d109f21fba098c0010226048c09a80330d8623c409588cb116e35543038a8b02621a84266804c826b044c086812b022b00040ed816d08e5043609a81130246043401986c311e2115446588ef116e23a44398341022a) (ReplayFast.packedGroup 6 0x35a004c009069d025e044803f11d223bc59c88f681130024478408780a20232030c0090d860d3a01fc0050082021c0308005001200fc04340618f3e018202fc37d00bd00fe01f8114810f15240048005008200640308ba1010e022404583b113be0c742a08449069d025635081ec809b0ebc038402d805a03a2000c04d0001024e016817481231d4c000408f8bf20002046c55d000102261258000810b03340004083818a0002027c04f000102063d6800080ff1a44000407980f2000203ec31f000101ee4d38000807b00b401e407794ae0002039c02d02f101c6340800080df3094000406d94160002035ce810001019e314800080c336ac00040579a460002024c9a300010116178800080870acc0004041851a000201ac365000100be1ae80008053061c000402785e6000200cc2f50001002600281bd11ee001400480150032000432c8605051a0bd42ae82af0d92009c2b94019800200d400c8005051a0024017809105ea0ccc2ae86c900520e1c0d88dab01163d5c0af893c806b0024000800500a21572017c001061601b2011c559006d0066004800500020ccc13e855c80130024144401791de0df401a40098032008c386801711ee0004002802f001218ec1ff83390f06025a004c00105ea0014146804103620022017c001002a0bd4002828d007618ec04b8dab010e092c04581b515ba0de200bc01711ed006600c8023000a00bc01f88f70083005401d83ff0146232c47688ef06a60e4c01a403f80020bd41468dab1742021c04580de8077232c2c5888d11da01cc4774019800a055400c8405080611fc0b14017800a00ec1ff833902aa00640b08403002d00ee0028589006d00be0178000806f006420183d8806b0d540ab402f8cc603341ca8027875e1a02011c027005e23dc00080050122076c0118028805f02b40004027800a000414681f102aa00642ac84030976019420b854c804700041858665167a265c06682c2803300040aa8018803b00040bf8cb2803307fc11286151a461ae42e54017800200140aa89c507120ebc15280390b4a058a00ac001000a1594003c7b5000b000401782d7000e0054194828b000a063408b85f9067e03e4132821f003a01345044015805e00540038068802b00040038005005e0b5c0c6856305fa0a2c2fc833f067618dc20d80d3141100160028289000e17aa002c5210009001e0a18005805e001c0348001000e00bc16b80150516005c08b85f9067603e4694800508361352002c001005e001c00a80170bf2045c07c8265043e0b5c0c6828b1a9a0cfc002827302ee19dc05c8b8d0f36079c23d811b035611dc56985f4802f00040178007002a001400b81af1d02265c39d8757024a0eec01180191bfe02f2011c02f000e0054002801705ae031a00bc04306560ba408e4015800e001400b81e3002a001c05a4017800e001404a88f6800f005c0178007003722341758872802f0a240008017003600941458007000a00bc16b802303422b3c0a3802700ce00ce22f847f08460af2013ced91b9e029a011c017004e006e000828b0ba2008c7794017800e001401782d7002e024c022801b006a00cc04780e0806b00140334033800201bc2df828b032e100402b401791ee0a240028067000200140038017005e0b5c14581a100660464260840300d60b22019c037028e154c28180b70bde162455886a10111006e0228d3305d6137a003c28911ee0004019802f05ae006c00287af1d020e941458e971bf606bc0fd88b70712304415285a511e228fc0034033800200b400d8c1109a206ec1de802f012200ec176882b000a22dc47b88f116961fbc06188e8803700040dd8005005e0b5c1458017031a006c019828104b209fc141826906d601fc054838904de353469f81768067000400b85f91cae009e0028067004d006e00080170bf20dbc72b8371022e0634145802f05ae076c14a8ee9154e34a46a6807d063a00cc5ea871d05b20de41e983d109e201842f94017800a0d3a003c0010b2a114c235845f020a0792002c001005e001416b8007007e01241948017019a09041458071003600d4375804103120afc09e8083026e0b440538b13036a12840a0404180020a2c39d847f08a60b3472a804080e30004066828b05ae198c2a9830d072a13040c4813d01060e24055814108763c0c327404980020a2c332807b035e3a044cb873b1b7e049432a80cd1bf900fe00080050516001c01782d7007e0ca45d0824b1b561cec56981b5125e021c4d58120807f000403d8e81132e006439d8756800b001c01782d7000a00fc03b8035800e18ec3868096800b00041458071000a01bc01a86f5089216fc2ad8a61125e012203bc0c1011101be000828b03a1001633283f104f20012022c25b05d60a42003c007008a00bc034c8cb05ce2232022c007008a00bc43982e91195011600080450376001c386802f05ae0244056806900020a2c036c333020d01a647788f7119623b41b985fb06f62374474810908210116003802f037602944654043813a236a00bc29905ce096a004c2b306720ffa003c2890012021400b802f000e024c0218b1500520bac44785a90bc5010e0178085000e024c00480ff10e60bac44988910102221a003c009002e024400388f7005323bc47488dd0b520112003c009010a23dc21580db028e))) (q (q (ReplayFast.packedGroup 5 0x4e0028011002604b419c81728027001400886a1012a339c06883af12c2306c19c840300420ffa007c0130022001c0078273003900862c48064803b06bc0028009004e01ac1d78cc30072183409580bd1ed606dc3ac4013802233d4002400f802200140208027035e330c04583030071001e003870d002218ec00480130652007443988f711da2234465817113920df4474804711ba003c00b802104c604b42c587e50fce203c3ff803d07820f14156802b066d005e2c6801680431ab400782570fce212c3ff8ca7007a186c6d783c305f1007600880050c1a1bac163802280272f34008400780221c3431d80050c1a1bac16380070046018c47b4007800e00443758009077a00141fb804711ba006c47b8873111a004c3508b13025a098c06c858b0416024a009c60d005e1ec2008c01d00221b0c0098009003e0ca42be8263025a162c2c688cb11e221cc47688ef111a0d4c1d38c69157a01543f287e70702116c49987ff025e00f200fc00500120104017807b0742012c02d8af7010100762908010800714b428880050636182c66485a916060c5c1c88075076a000c192881d091a007c2c580be802300441a7401786aa0ffa008c0130012005c00e8b1511ee004443988ed11de223447483bd177200941a340118012001418d887311ee23b427988ef11d210c4008401d800a00660aa8037003a156200bc01300320084012826307fe084c46588f7002e23b2012c03b11ed008600281550042007601a81f70af50066002802f00260fdc0e387cb00320054004804104c60ffc3508213003a107428585451c7200e404c85f501d613141ee8076803b004c00480fd10e6091400d88f711da23bc44688dd02023114007809b0a65006600283f7077a00242c4858b0b1a21cc00d88f711da23bc44687cb00b2237442b80928027004c29086c303760014478857d11da13cc477821707fa187c2c68055025a094c1d383390fa201cc3f78151020201744a787a51629004e1a7870d000e06ec0048873119623dc476801311dd00561ce81fd00fd004e17480308023004c0b7400985120044002804f11ee0014004804d010a0054046802518ca04ea00ac0110112005400c85a911da00740348029805a223200ec009021601aa00cc03f11d10046002800900820064042804d002202c40468403005201b40da8f570086027c193803280230014004804d012a022400886c3002a232c44688ed11ee098c09689c9095e1402008c009000a01ac1d683af012a098c2c4801d002100260028009009e025a004c005010e00140308009009f010400c83b1059e01c44a7867d0c9a1cf40b0804f01de) (ReplayFast.packedGroup 3 0xcbc06586aa802b001c005c009000a01040058a090d7e24bc02b806700de0b0457b40138022001c00986070d6a002400288ef11ee21cc46588e906e60b1400c8005063634046628cc90a2216a436b807509160c92009c0070d6a0014005c60701662abc49787a70016024406e8c828023001401780090e5a01e2007c0050092001400a802f001201f4022839b19021a4c67182d2800f0a2400780090022001c361878d0c76007c2be88cb10e623c4096835506a60ba410b87e510be004c4468abd14d2135c37480c90701004e0968339000a08bc00286fd0f49003e2908007801e001c0048013003623dc476802911e1)) (q (ReplayFast.packedGroup 2 0x36841d88607008216140008c9b0c9a0b544a7808300a5000e14488f7000e000c008800f0026005447840139196005c0094015815e181432c86eb03ea2bac0d6864e80270c8c02f400f800a02c420181b500dd000e47b8007002a003c00280130012010447888ef10e6232c47482b900060e24028805712c2) (ReplayFast.packedGroup 1 0x34a000c0038005001a000c3618007001200146d0800b099a000435f8057011e0d3407a89528003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440557 : (runProg 6 (evenMask 217) (s2440557,get4 s2440557 0) p2440557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h52 h53 h58 h59 h64 h91 h106 h112 h122 h123 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u117 := (R (R (R Z4118 u42 42) u53 53) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440557 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u65 Z1682 65),(R u57 Z2502 57)⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,(R Z1214 u72 72),Z1847,Z2694⟩,⟨⟨Z686,Z4131,Z686,Z686⟩,(R u91 Z1410 91),Z2038,(R u117 Z2845 117)⟩,⟨Z875,Z1530,(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3521,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1099 70),(R (R Z1744 u66 66) u106 106),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z561,Z4051,Z561,Z561⟩,Z1280,(R u117 Z1890 117),Z2753⟩,⟨⟨(R u71 Z726 71),Z4164,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u157 157),(R u121 Z2107 121),Z2892⟩,⟨(R (R Z919 u3 3) u27 27),Z1564,(R u112 Z2371 112),Z3257⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),Z1780,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1353 91),(R u70 Z1941 70),(R u117 Z2786 117)⟩,⟨Z777,Z1485,(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨(R (R Z973 u52 52) u148 148),Z1590,(R u112 Z2414 112),Z3305⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z3823,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,(R Z1184 u8 8),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2678⟩,⟨⟨(R u6 Z647 6),Z4107,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,(R u71 Z1988 71),Z2815⟩,⟨(R u65 Z832 65),Z1510,Z2289,(R Z3104 u122 122)⟩,⟨Z999,Z1635,(R u112 Z2471 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z1693,(R u121 Z2522 121)⟩,⟨⟨(R u91 Z512 91),Z4035,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1235 57),Z1851,Z2698⟩,⟨⟨(R u7 Z697 7),Z4139,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,(R u112 Z2051 112),Z2850⟩,⟨Z882,Z1534,Z2329,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3550,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,Z1751,Z2579⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),Z1905,Z2767⟩,⟨(R u71 Z732 71),Z1460,Z2181,Z2897⟩,⟨Z928,Z1569,Z2394,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z1789,Z2627⟩,⟨⟨Z613,Z4090,Z613,Z613⟩,(R u91 Z1360 91),(R u70 Z1949 70),Z2791⟩,⟨(R Z786 u72 72),Z1490,(R u112 Z2256 112),(R u121 Z2942 121)⟩,⟨Z978,(R (R Z1610 u64 64) u160 160),Z2419,(R u112 Z3309 112)⟩⟩,⟨⟨⟨Z459,Z3868,Z459,Z459⟩,Z1191,Z1829,Z2682⟩,⟨⟨(R u6 Z653 6),(R (R Z4113 u42 42) u106 106),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,(R u71 Z1997 71),(R Z2832 u53 53)⟩,⟨Z840,Z1514,(R Z2302 u173 173),(R u57 Z3117 57)⟩,⟨Z1004,Z1639,(R u112 Z2476 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3472,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),(R (R Z1718 u2 2) u42 42),(R u121 Z2529 121)⟩,⟨⟨Z527,Z4041,Z527,Z527⟩,(R u121 Z1252 121),(R (R Z1878 u5 5) u53 53),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z704 7),Z4151,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R u57 Z2076 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z892 u66 66),Z1543,(R (R Z2352 u42 42) u48 48),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3606,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),Z1763,(R Z2588 u122 122)⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,Z1306,(R u6 Z1921 6),(R Z2776 u53 53)⟩,⟨Z751,(R Z1477 u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨(R u91 Z935 91),(R u91 Z1573 91),Z2399,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3746,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R Z1797 u67 67),(R Z2642 u123 123)⟩,⟨⟨Z622,Z4095,Z622,Z622⟩,(R (R u91 Z1372 91) u123 123),Z1958,Z2796⟩,⟨(R u1 Z800 1),Z1494,(R u112 Z2266 112),Z3052⟩,⟨Z986,Z1616,Z2424,Z3318⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4019,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1198,Z1833,Z2686⟩,⟨⟨(R u70 Z668 70),(R (R Z4119 u42 42) u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1402 91),(R u71 Z2003 71),(R u117 Z2836 117)⟩,⟨Z856,Z1519,Z2307,Z3178⟩,⟨(R u117 Z1034 117),(R u1 Z1656 1),(R u112 Z2484 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3501,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),Z1731,Z2548⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4046,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1260 121),Z1883,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4156,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1427,(R u57 Z2083 57),Z2887⟩,⟨Z898,(R Z1555 u27 27),(R u112 Z2359 112),(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3613,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),Z1774,(R Z2593 u122 122)⟩,⟨⟨Z593,Z4080,Z593,Z593⟩,(R Z1320 u122 122),(R Z1926 u166 166),(R u117 Z2782 117)⟩,⟨(R u112 Z769 112),Z1481,Z2214,Z2911⟩,⟨(R Z947 u67 67),(R u91 Z1579 91),(R u112 Z2410 112),Z3301⟩⟩,⟨⟨⟨Z421,Z3757,Z421,Z421⟩,Z1174,Z1806,Z2674⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,Z1386,(R u7 Z1976 7),Z2811⟩,⟨(R u65 Z821 65),Z1500,(R Z2273 u106 106),(R (R Z3100 u122 122) u123 123)⟩,⟨Z990,Z1624,(R u112 Z2466 112),Z3323⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4025,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1207,Z1839,Z2690⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1406 91),Z2017,Z2840⟩,⟨(R Z866 u2 2),Z1525,Z2315,(R (R Z3183 u58 58) u190 190)⟩,⟨Z1041,(R u65 Z1675 65),Z2488,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R u65 Z1684 65),(R u57 Z2503 57)⟩,⟨⟨(R u91 Z506 91),Z4031,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1223 57),Z1848,Z2695⟩,⟨⟨(R u7 Z688 7),Z4134,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1411 91),(R u112 Z2042 112),(R u117 Z2846 117)⟩,⟨Z876,Z1531,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R (R Z1745 u66 66) u106 106),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z568,(R (R Z4052 u42 42) u106 106),Z568,Z568⟩,(R (R Z1291 u58 58) u154 154),(R u117 Z1892 117),Z2764⟩,⟨⟨(R u71 Z727 71),Z4165,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u157 157),(R u121 Z2109 121),Z2893⟩,⟨(R (R Z924 u3 3) u27 27),(R u91 Z1565 91),(R Z2380 u106 106),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),Z1783,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,(R u91 Z1354 91),(R u70 Z1944 70),(R u117 Z2787 117)⟩,⟨(R u112 Z778 112),Z1486,(R Z2222 u123 123),(R u57 Z2927 57)⟩,⟨(R (R Z975 u52 52) u148 148),Z1595,(R u112 Z2415 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨Z448,Z3824,Z448,Z448⟩,(R Z1186 u8 8),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2679⟩,⟨⟨(R u6 Z648 6),Z4110,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,(R u71 Z1991 71),Z2823⟩,⟨(R u65 Z834 65),Z1511,(R Z2297 u173 173),(R u57 Z3106 57)⟩,⟨Z1001,Z1636,(R u112 Z2472 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1696,(R u121 Z2523 121)⟩,⟨⟨(R u91 Z516 91),Z4036,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1246 91) 121),Z1852,Z2699⟩,⟨⟨(R u7 Z700 7),Z4147,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R u112 Z2054 112),Z2857⟩,⟨Z884,Z1536,Z2337,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3581,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,Z1752,Z2580⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1915 6),Z2768⟩,⟨Z735,Z1462,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2898⟩,⟨(R u91 Z929 91),Z1570,Z2395,Z3292⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R Z1794 u67 67),Z2630⟩,⟨⟨Z616,(R (R Z4091 u42 42) u106 106),Z616,Z616⟩,(R u91 Z1365 91),(R u70 Z1950 70),Z2792⟩,⟨Z792,Z1491,Z2257,(R u121 Z2943 121)⟩,⟨Z979,(R (R Z1612 u64 64) u160 160),Z2420,(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4015,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1193,Z1830,Z2683⟩,⟨⟨(R u70 Z661 70),(R (R Z4114 u42 42) u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u71 Z1999 71),(R u117 Z2833 117)⟩,⟨Z845,Z1516,Z2303,(R u57 Z3118 57)⟩,⟨(R (R Z1027 u5 5) u53 53),Z1640,(R u112 Z2479 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3488,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1077 6),Z1720,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,(R u121 (R u91 Z1255 91) 121),Z1879,(R u117 Z2742 117)⟩,⟨⟨(R u7 Z706 7),Z4152,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R u57 Z2078 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z894 u66 66),Z1544,(R (R Z2355 u42 42) u48 48),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3608,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R Z1768 u3 3),(R Z2589 u122 122)⟩,⟨⟨Z580,Z4077,Z580,Z580⟩,(R Z1317 u122 122),(R u6 Z1923 6),(R Z2778 u53 53)⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1478 u125 125),Z2200,Z2908⟩,⟨Z937,Z1575,Z2401,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3749,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1163,(R Z1798 u67 67),(R Z2644 u123 123)⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,(R (R u91 Z1373 91) u123 123),(R u7 Z1965 7),Z2797⟩,⟨(R u1 Z802 1),Z1496,(R u112 Z2267 112),Z3095⟩,⟨Z987,Z1617,Z2425,Z3319⟩⟩,⟨⟨⟨Z474,(R (R Z4021 u42 42) u106 106),Z474,Z474⟩,Z1200,Z1836,Z2687⟩,⟨⟨(R u70 Z670 70),(R (R Z4120 u42 42) u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1403 91),(R u71 Z2004 71),Z2837⟩,⟨Z858,Z1520,Z2309,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z1035,(R Z1661 u161 161),(R u112 Z2485 112),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3505,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R (R Z1741 u66 66) u106 106),Z2560⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4047,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u117 Z1884 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4157,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R u121 Z2102 121),Z2888⟩,⟨Z902,(R u91 Z1561 91),Z2363,Z3245⟩⟩,⟨⟨⟨Z368,Z3632,Z368,Z368⟩,(R u7 Z1130 7),Z1775,Z2594⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,(R Z1321 u122 122),(R u70 Z1935 70),(R u117 Z2783 117)⟩,⟨Z771,Z1482,(R Z2217 u123 123),(R u57 Z2923 57)⟩,⟨Z951,Z1584,(R u112 Z2411 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨Z424,Z3811,Z424,Z424⟩,Z1176,Z1812,Z2675⟩,⟨⟨(R u6 Z638 6),Z4101,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u7 Z1977 7),Z2812⟩,⟨(R u65 Z824 65),Z1502,Z2276,(R (R Z3101 u122 122) u123 123)⟩,⟨Z992,Z1627,(R u112 Z2467 112),Z3324⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4026,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1210 u72 72),Z1840,Z2691⟩,⟨⟨(R u70 Z677 70),Z4128,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1407 91),Z2023,Z2841⟩,⟨(R Z868 u2 2),Z1526,Z2317,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u117 Z1043 117),(R u65 Z1676 65),(R u57 Z2490 57),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3427,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),(R u65 Z1685 65),(R u121 Z2516 121)⟩,⟨⟨Z507,Z4032,Z507,Z507⟩,(R u57 Z1225 57),Z1849,Z2696⟩,⟨⟨(R u7 Z694 7),Z4137,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,(R u112 Z2045 112),(R u117 Z2847 117)⟩,⟨Z878,Z1532,(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1746,Z2568⟩,⟨⟨Z569,Z4053,Z569,Z569⟩,(R (R Z1292 u58 58) u154 154),(R u117 Z1895 117),Z2765⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u157 157),(R Z2112 u106 106),Z2895⟩,⟨Z925,(R u91 Z1566 91),Z2382,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3663,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z1784,Z2623⟩,⟨⟨Z610,Z4088,Z610,Z610⟩,(R u91 Z1356 91),(R u70 Z1946 70),(R u117 Z2788 117)⟩,⟨(R u112 Z781 112),Z1487,(R u112 Z2254 112),(R u57 Z2928 57)⟩,⟨(R (R Z976 u52 52) u148 148),Z1601,(R u112 Z2416 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨Z450,Z3854,Z450,Z450⟩,(R Z1187 u8 8),Z1826,Z2680⟩,⟨⟨(R u6 Z650 6),Z4111,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,(R u71 Z1993 71),Z2824⟩,⟨(R u65 Z835 65),Z1512,(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨Z1002,Z1637,(R u112 Z2473 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3469,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1073 6),Z1705,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u91 Z519 91),(R (R Z4037 u42 42) u106 106),(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1249 121),(R (R Z1875 u5 5) u53 53),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z701 7),Z4149,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R Z2060 u72 72),Z2859⟩,⟨Z886,Z1537,Z2339,Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3585,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),Z1754,Z2583⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,Z1300,(R u6 Z1918 6),Z2770⟩,⟨Z739,Z1468,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2902⟩,⟨Z931,(R u91 Z1571 91),Z2396,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3696,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1155 71),(R Z1795 u67 67),Z2639⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,(R (R u91 Z1370 91) u123 123),(R u70 Z1951 70),Z2793⟩,⟨(R u1 Z795 1),Z1492,Z2258,(R u121 Z2944 121)⟩,⟨Z981,(R (R Z1613 u64 64) u160 160),Z2421,Z3312⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z4016,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1194,Z1831,Z2684⟩,⟨⟨(R u70 Z664 70),(R (R Z4116 u42 42) u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1396 u27 27),(R u71 Z2000 71),(R u117 Z2834 117)⟩,⟨Z847,Z1517,Z2304,(R u57 Z3124 57)⟩,⟨(R (R Z1028 u5 5) u53 53),(R u1 Z1644 1),(R u112 Z2482 112),Z3380⟩⟩⟩,⟨⟨⟨⟨Z187,Z3491,Z187,Z187⟩,(R u70 Z1086 70),Z1722,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4044,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),Z1880,(R u117 Z2745 117)⟩,⟨⟨(R Z709 u143 143),Z4154,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1420,(R u57 Z2080 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z896 u66 66),Z1549,(R u112 Z2357 112),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R Z1772 u3 3),(R Z2591 u122 122)⟩,⟨⟨Z586,Z4078,Z586,Z586⟩,(R Z1318 u122 122),(R u6 Z1924 6),(R u117 Z2780 117)⟩,⟨(R (R Z763 u8 8) u48 48),(R Z1479 u125 125),Z2209,Z2909⟩,⟨(R u91 Z939 91),Z1576,(R Z2404 u48 48),Z3299⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3752,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1168,Z1799,(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),Z4098,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u7 Z1967 7),Z2805⟩,⟨(R u1 Z806 1),Z1497,(R u112 Z2268 112),Z3096⟩,⟨Z988,Z1621,Z2427,Z3320⟩⟩,⟨⟨⟨Z478,Z4022,Z478,Z478⟩,Z1202,Z1837,Z2688⟩,⟨⟨(R u70 Z673 70),(R (R Z4121 u42 42) u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1404 91),Z2005,Z2838⟩,⟨Z860,Z1522,Z2311,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u117 Z1037 117),(R u65 Z1670 65),(R u112 Z2486 112),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3517,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R Z1742 u66 66),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1269,(R u117 Z1886 117),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4162,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R u121 Z2104 121),Z2890⟩,⟨Z905,Z1562,Z2365,Z3246⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1777,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R u91 Z1350 91),(R u70 Z1938 70),(R u117 Z2784 117)⟩,⟨(R u112 Z772 112),Z1483,(R Z2219 u123 123),(R u57 Z2924 57)⟩,⟨Z952,Z1587,(R u112 Z2412 112),Z3303⟩⟩,⟨⟨⟨Z433,Z3816,Z433,Z433⟩,Z1178,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨(R u6 Z641 6),(R (R Z4102 u42 42) u106 106),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1388,(R u7 Z1978 7),Z2813⟩,⟨(R u65 Z828 65),Z1508,Z2280,(R (R Z3102 u122 122) u123 123)⟩,⟨Z995,Z1630,(R u112 Z2468 112),Z3328⟩⟩,⟨⟨⟨Z501,Z4028,Z501,Z501⟩,(R Z1212 u72 72),Z1842,Z2692⟩,⟨⟨(R u70 Z679 70),Z4129,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1408 91),(R (R Z2033 u8 8) u48 48),(R u117 Z2843 117)⟩,⟨Z872,Z1528,Z2320,Z3198⟩,⟨(R u117 Z1045 117),(R u65 Z1679 65),(R u57 Z2496 57),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),Z1687,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u91 Z510 91),Z4034,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1226 57),Z1850,Z2697⟩,⟨⟨(R u7 Z695 7),Z4138,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,(R u112 Z2048 112),Z2849⟩,⟨Z880,Z1533,(R Z2328 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),Z1749,Z2570⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),Z2766⟩,⟨⟨(R u71 Z730 71),Z4167,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2170,Z2896⟩,⟨(R u91 Z926 91),(R u91 Z1567 91),Z2393,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3670,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z1786,Z2624⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,(R u91 Z1359 91),(R u70 Z1947 70),Z2790⟩,⟨(R u112 Z784 112),Z1488,(R u112 Z2255 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z977 u52 52) u148 148),(R (R Z1609 u64 64) u160 160),(R u112 Z2418 112),Z3308⟩⟩,⟨⟨⟨Z453,Z3866,Z453,Z453⟩,(R Z1189 u8 8),Z1828,Z2681⟩,⟨⟨(R u6 Z651 6),Z4112,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R u71 Z1994 71),(R Z2829 u53 53)⟩,⟨(R u65 Z837 65),Z1513,(R Z2301 u173 173),(R u57 Z3112 57)⟩,⟨Z1003,Z1638,(R u112 Z2474 112),Z3375⟩⟩⟩,⟨⟨⟨⟨Z161,Z3470,Z161,Z161⟩,(R u6 Z1074 6),(R (R Z1715 u2 2) u42 42),(R u121 Z2528 121)⟩,⟨⟨(R Z522 u67 67),Z4038,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1251 121),(R (R Z1876 u5 5) u53 53),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z703 7),Z4150,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,Z2064,Z2863⟩,⟨Z889,Z1538,(R (R Z2351 u42 42) u48 48),Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),Z1760,Z2586⟩,⟨⟨Z578,Z4061,Z578,Z578⟩,Z1303,(R u6 Z1920 6),Z2771⟩,⟨Z745,(R Z1476 u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨(R u91 Z933 91),(R u91 Z1572 91),Z2398,Z3294⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3743,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R Z1796 u67 67),(R Z2641 u123 123)⟩,⟨⟨Z619,Z4093,Z619,Z619⟩,(R (R u91 Z1371 91) u123 123),Z1952,Z2794⟩,⟨(R u1 Z798 1),Z1493,Z2259,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z984,Z1615,Z2422,Z3317⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4018,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1196,Z1832,Z2685⟩,⟨⟨(R u70 Z667 70),(R (R Z4117 u42 42) u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1400 u27 27),(R u71 Z2002 71),(R u117 Z2835 117)⟩,⟨Z854,Z1518,Z2306,Z3158⟩,⟨Z1032,(R u1 Z1653 1),(R u112 Z2483 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3495,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),Z1725,Z2541⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4045,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u117 Z1881 117),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4155,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u57 Z2081 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z897 u66 66),Z1550,(R u112 Z2358 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z1773,(R Z2592 u122 122)⟩,⟨⟨Z590,(R (R Z4079 u42 42) u106 106),Z590,Z590⟩,(R Z1319 u122 122),(R u6 Z1925 6),(R u117 Z2781 117)⟩,⟨Z766,(R Z1480 u125 125),Z2211,Z2910⟩,⟨(R u91 Z942 91),(R u91 Z1578 91),(R u112 Z2409 112),(R u112 Z3300 112)⟩⟩,⟨⟨⟨Z417,Z3756,Z417,Z417⟩,Z1172,Z1800,(R Z2646 u123 123)⟩,⟨⟨(R Z628 u69 69),Z4099,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1968 7),Z2806⟩,⟨(R Z814 u145 145),Z1499,Z2269,(R (R Z3099 u122 122) u123 123)⟩,⟨Z989,Z1623,Z2434,Z3321⟩⟩,⟨⟨⟨Z481,Z4023,Z481,Z481⟩,Z1204,Z1838,Z2689⟩,⟨⟨(R u70 Z674 70),(R (R Z4122 u42 42) u106 106),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1405 91),Z2011,Z2839⟩,⟨Z863,Z1523,Z2313,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u117 Z1039 117),(R u65 Z1673 65),(R u112 Z2487 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3519,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R (R Z1743 u66 66) u106 106),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,Z1277,Z1889,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4163,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1449 u157 157),(R u121 Z2106 121),Z2891⟩,⟨Z911,Z1563,(R u112 Z2369 112),Z3247⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1778,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z4084,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1351 91),(R u70 Z1940 70),(R u117 Z2785 117)⟩,⟨(R u112 Z775 112),Z1484,(R Z2220 u123 123),(R u57 Z2925 57)⟩,⟨Z953,Z1589,(R u112 Z2413 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3820,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1181,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨(R u6 Z642 6),Z4106,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R Z1979 u167 167),Z2814⟩,⟨(R u65 Z830 65),Z1509,Z2283,(R Z3103 u123 123)⟩,⟨Z998,Z1634,(R u112 Z2470 112),Z3351⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4029,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1213 u72 72),Z1844,Z2693⟩,⟨⟨Z682,Z4130,Z682,Z682⟩,(R u91 Z1409 91),(R (R Z2035 u8 8) u48 48),(R u117 Z2844 117)⟩,⟨Z873,Z1529,(R Z2323 u125 125),Z3199⟩,⟨(R u117 Z1048 117),(R u65 Z1681 65),(R u57 Z2497 57),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440557 ok2440557)
