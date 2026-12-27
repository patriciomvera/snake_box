import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2472534 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754200363224) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 3506553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105565935485086) (lf 136354006221000)) (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 12886007872) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 15301640216) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 4228112407) (lf 3178845) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 136352864600136) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 7584210991))) (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 1187845) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 15704580202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687899719) (lf 1892455)) (node (node (lf 13745439023113) (lf 3408193) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 128654135607336) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 3228003) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371210584090) (lf 131955757547606) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 5839167571) (lf 1080995317913600174))) (node (node (node (lf 319495) (lf 7382745150) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 14228168788) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 6510338079)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 1071984270166769830)) (node (node (lf 86871888846994) (lf 3375433) (lf 86871888846994) (lf 86871888846994)) (node (lf 103366442524836) (lf 138550545711156) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 110016824868412175078228012)) (node (node (lf 2886000675) (lf 3441003) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810925) (lf 126459138850916) (lf 68723570810925) (lf 68723570810925)) (lf 119311307415701) (lf 132507192107217))) (node (node (node (lf 368645) (lf 3260675) (lf 368645) (lf 368645)) (node (lf 101716705222821) (lf 16644087928) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 12986944728738600452128)) (node (node (lf 46731190542357) (lf 3424553) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3195219) (lf 14832345243) (lf 14832345243)) (node (lf 101717107859607) (lf 14631305280) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (lf 532543) (lf 1540282755446259734) (lf 9445818464106941382832)))) (node (node (node (node (lf 286727) (lf 1153058409375531192) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 14832853195)) (node (node (lf 385031) (lf 3162383) (lf 385031) (lf 385031)) (node (lf 128654538793122) (lf 14228185172) (lf 128654538793122) (lf 128654538793122)) (lf 125908377247941) (lf 1603336999258325028)) (node (node (lf 84022336846697872777953286) (lf 3408183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 16643981336) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120764072) (lf 14227865684) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 62128917192777) (lf 7449960527))) (node (node (node (lf 1089541) (lf 17249050813) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 1089560) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 1612349146651181126)) (node (node (lf 10330320810210796666888) (lf 3522881) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661834789) (lf 100067638165556) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 3424613) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575901) (lf 15302606948) (lf 4362575901) (lf 4362575901)) (lf 5839151123) (lf 62129856946257))) (node (node (node (lf 1368199) (lf 141304224686273) (lf 1368199) (lf 1368199)) (node (lf 10920688686960707141640) (lf 1785989) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 82814444134824463330082835) (lf 3424547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 14228267092) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 132506789404901)) (node (node (lf 4093878299) (lf 3490121) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 117659958689846) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 87650737709102135901454371) (lf 3195245) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139101174472885) (lf 138553766936676) (lf 139101174472885) (lf 139101174472885)) (lf 120960776315028) (lf 141303419347177))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 7181475939)) (node (node (lf 83418980840616371454885892) (lf 3162411) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 16644186232) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 136905372803273)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (node (lf 101167352037526) (lf 128655746220096) (lf 101167352037526) (lf 101167352037526)) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 122609976533143) (lf 679987)))) (node (node (node (node (lf 548899) (lf 1925339) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 3473789) (lf 56628003266595) (lf 56628003266595)) (lf 1441187619047702560) (lf 999920078253801626)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 1785991) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 130307766132901)) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827497287824) (lf 105564391079976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 113813212455107) (lf 16040960235)) (node (node (lf 12819095707) (lf 3375457) (lf 12819095707) (lf 12819095707)) (node (lf 4094058539) (lf 131955623329876) (lf 4094058539) (lf 4094058539)) (lf 114912858317001) (lf 110620845065368920025317422))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 12080685108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197695665) (lf 139103053717661)) (node (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 1187864) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 1612349146650951718)) (node (node (lf 1261025489527668744) (lf 3195205) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387141674136125476) (lf 117659824472116) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6241787981) (lf 62129722662989)) (node (node (lf 87046201075363972919820304) (lf 3359079) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8389107765) (lf 16644784248) (lf 8389107765) (lf 8389107765)) (lf 51132995624981) (lf 1657386792662171728))) (node (node (node (lf 79791760533807327459983364) (lf 141304157569216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 122610177917086)) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702695) (lf 1786001) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 136905372803303)) (node (node (lf 6241394717) (lf 3260747) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 126456051843126) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 93469629776035) (lf 3162479) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100905971869) (lf 138553901154406) (lf 139100905971869) (lf 139100905971869)) (lf 1761367) (lf 132507057660081))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 1105944) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 6913024067)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 12080021528) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 116561655005256) (lf 101717107974313) (lf 101717107974313)) (lf 16040714443) (lf 1957999)) (node (node (lf 99517413531813) (lf 3506547) (lf 99517413531813) (lf 99517413531813)) (lf 516143) (lf 999917878962077846) (lf 3080313)))) (node (node (node (node (lf 1597573) (lf 208915598770268) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 57349) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421881) (lf 53332555767837)) (node (node (lf 1433735) (lf 3522835) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 129757943210148)) (node (node (lf 963857191810515078) (lf 3506491) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 14631108648) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881738282) (lf 14362083414) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 941365585509941392) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 901214) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 12885991488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 128108608413863)) (node (node (lf 87421711769747) (lf 3211591) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387141674136010772) (lf 126455917625396) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7315628109) (lf 68726792429645)) (node (node (lf 1335331) (lf 3506535) (lf 1335331) (lf 1335331)) (node (lf 35738221977629) (lf 15704342624) (lf 35738221977629) (lf 35738221977629)) (lf 1531270608053633044) (lf 1657386792661942320))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 15704563818) (lf 101716705222823) (lf 101716705222823)) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396146124410372118) (lf 138550679928886) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022027194524) (lf 136355548954736) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 52232641372183) (lf 9445818464107210014928))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 7181017131) (lf 12080701492) (lf 7181017131) (lf 7181017131)) (lf 117111478853827) (lf 106993846205060452603936802)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 14227767320) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013001) (lf 9150666052579047833768)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 125357748158536) (lf 136901614297257) (lf 136901614297257)) (lf 8781650092566125297862) (lf 7584211047)) (node (node (lf 6641602578041397330052) (lf 3408249) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 136903762043081) (lf 141303956185305))))) (node (node (node (node (node (lf 286725) (lf 140754200363192) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (lf 105015575691422) (lf 136354006204616)) (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 95669055742114) (lf 13422362631) (lf 95669055742114) (lf 95669055742114)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 15435874328) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 864792845495992488) (lf 138551887888456) (lf 864792845495992488) (lf 864792845495992488)) (lf 53331750395977) (lf 7449960551))) (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1089553) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 12839366271999003951132)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 61029808365639)) (node (node (lf 18143619768329) (lf 3440961) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 3309923) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (lf 5704933443) (lf 1080995317645164718))) (node (node (node (lf 581639) (lf 7382745150) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 14362001413) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 6376054863)) (node (node (lf 3422740499) (lf 3211553) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 13422362641) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 127558852591782)) (node (node (lf 1286173) (lf 3408201) (lf 1286173) (lf 1286173)) (node (lf 103366442524820) (lf 105565330604086) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 110016824881924623227781164)) (node (node (lf 3422871587) (lf 3457387) (lf 3422871587) (lf 3422871587)) (node (lf 68723570810909) (lf 128658162139236) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253) (lf 132507192107185))) (node (node (node (lf 630789) (lf 3285391) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 16912449541) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 1585320401457250336)) (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 16107044881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 10805813397) (lf 3227987) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 12885688384) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 139104127590573)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211759) (lf 122610110881991) (lf 9445818463007429755056)))) (node (node (node (node (lf 548871) (lf 1153058409375531192) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (lf 35738356162593) (lf 14832853147)) (node (node (lf 647175) (lf 3211535) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 14362001415) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 13134568224772871192612)) (node (node (lf 84023517438318590189256710) (lf 3424567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 16912449560) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486246156383649867) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 3277151) (lf 12819112095) (lf 12819112095)) (node (lf 4228358195) (lf 125358553464916) (lf 4228358195) (lf 4228358195)) (lf 101553310987325458780586000) (lf 7449960495))) (node (node (node (lf 73733) (lf 16980484317) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 11274616837) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 98531217821735768159698950) (lf 1612349146651181094)) (node (node (lf 1261025489527685140) (lf 3547567) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (lf 6241755211) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 3457381) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389140541) (lf 15436824678) (lf 8389140541) (lf 8389140541)) (lf 12470386349580669698066) (lf 62129856946225))) (node (node (node (lf 1630343) (lf 141303956250817) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 786437) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3457315) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 14362001425) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 136904835916005)) (node (node (lf 6241361947) (lf 3539273) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 14631223350) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 11208532131) (lf 3244397) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 128658296356966) (lf 139101174472877) (lf 139101174472877)) (lf 118761551593620) (lf 132507057856721))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 16912449553) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 131954281152576) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 122060287959238) (lf 203416228479026)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913350874) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3506557) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779502624) (lf 1810525)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 786439) (lf 7315234859) (lf 7315234859)) (lf 8412670172896167501956) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3359035) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827363070096) (lf 109962437656616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 14966579355) (lf 3408225) (lf 14966579355) (lf 14966579355)) (node (lf 4093992987) (lf 136353669906516) (lf 4093992987) (lf 4093992987)) (lf 132505178595533) (lf 132507192090855))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 12214255621) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197630113) (lf 995415378645057692)) (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 3260741) (lf 1269787) (lf 1269787)) (node (lf 1387141674136125460) (lf 14631206964) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7315529805) (lf 62129722662957)) (node (node (lf 106113677910173) (lf 3408231) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389107757) (lf 16913219708) (lf 8389107757) (lf 8389107757)) (lf 46734814781461) (lf 1657386792662171696))) (node (node (node (lf 79791760605864921497911300) (lf 141303889133760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 15435874309) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 122609909481630)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 786449) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 139104127639757)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (node (lf 1135012671898681516) (lf 131957099724906) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 52232641470535) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 6913024035)) (node (node (lf 810733704834072708) (lf 3457325) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446953) (lf 12214255640) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 9150666052579048063144)) (node (node (lf 2214846491) (lf 3539285) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 117661166649416) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 3539315) (lf 125905692598437) (lf 125905692598437)) (lf 516127) (lf 122060220711062) (lf 3080313)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1105925) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 15435874311) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 127558718357668)) (node (node (lf 963870385950048390) (lf 3522875) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187603) (lf 11275075624) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881738266) (lf 125358687682646) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 1080978823360118928) (lf 131407411994799))) (node (node (node (lf 1105927) (lf 901182) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 13422362629) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 6510338135)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (lf 100344827939109294114947140) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 16107044960) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545656852) (lf 1657386792527724592))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 128104984289447) (lf 16107044869) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 53332555735073)) (node (node (lf 46731190509587) (lf 3309863) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 1477220814650114056) (lf 128108608430249)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973036613654) (lf 109964048269376) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6375989323) (lf 132507057823917)) (node (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (lf 1540282755446358086) (lf 9445818464107210014896))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 7181033515) (lf 12214255623) (lf 7181033515) (lf 7181033515)) (lf 125907571876035) (lf 1876069)) (node (node (lf 30238247673875) (lf 3375413) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645356941328) (lf 14362001432) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7969930299079227113608) (lf 9150666052578913616040)) (node (node (lf 2080595991) (lf 3473751) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 126457259802696) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 62129856897103)) (node (node (lf 8412490009117514285188) (lf 3424633) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 136903762026697) (lf 141303956185273))))) (node (node (node (node (node (lf 548869) (lf 140754200232120) (lf 548869) (lf 548869)) (node (lf 25841275035683) (lf 3187075) (lf 25841275035683) (lf 25841275035683)) (lf 1581121) (lf 122610379350219)) (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 128654538801323) (lf 13422878792) (lf 128654538801323) (lf 128654538801323)) (lf 125907840344261) (lf 1603340847750594628)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 15704342552) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120780468) (lf 117661971955796) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 62127843418185) (lf 61030076833871))) (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 1187973) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744825) (lf 12839492374438441746460)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 61029808365607)) (node (node (lf 18143619751945) (lf 3473729) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 136350717116456) (lf 417811) (lf 417811)) (lf 1679437) (lf 68726792478821)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575925) (lf 138552827412566) (lf 4362575925) (lf 4362575925)) (lf 5704933395) (lf 1076488969238724782))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 14362386518) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 6376054815)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 13422960712) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 109963377180726) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 132507057873125)) (node (node (lf 6644097059) (lf 3539307) (lf 6644097059) (lf 6644097059)) (node (lf 106115557138605) (lf 131956697071716) (lf 106115557138605) (lf 106115557138605)) (lf 120960776315076) (lf 132507192074417))) (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 16912523388) (lf 128105521160357) (lf 128105521160357)) (lf 55530505150531) (lf 1585320401323032608)) (node (node (lf 46732801187861) (lf 3506473) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16107315312) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3277139) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168998) (lf 125357211287616) (lf 104465954168998) (lf 104465954168998)) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 88255274378863047984037892) (lf 3506545) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 122610110881943) (lf 811091)))) (node (node (node (node (lf 286739) (lf 2072811) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 35738221944865) (lf 14967070875)) (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 14362402902) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 1603340847750348836)) (node (node (lf 84023517546408279781031942) (lf 3473719) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855234388183685070992) (lf 98967321215016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486246156249423938) (lf 13355929156955920744490)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (node (lf 4228358187) (lf 126458065109076) (lf 4228358187) (lf 4228358187)) (lf 101553901283135817486237712) (lf 7449927759))) (node (node (node (lf 172037) (lf 16980484285) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 11275378728) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 13208364209366475784230)) (node (node (lf 1261021641035644936) (lf 3359043) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 68726792478765)) (node (node (lf 87045020344130017658339344) (lf 3506533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4094074925) (lf 15705260138) (lf 4094074925) (lf 4094074925)) (lf 1744981) (lf 62129856716849))) (node (node (node (lf 40134926082057) (lf 141304157634800) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333091880732508168) (lf 1089632) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 5570617411) (lf 122610177982670)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 14362484822) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680295) (lf 12214599734) (lf 34638307680295) (lf 34638307680295)) (lf 15906480325) (lf 139104127639781)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472861) (lf 131956831289446) (lf 139101174472861) (lf 139101174472861)) (lf 120960574849172) (lf 132507057856689))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 16912621692) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 104465886920854) (lf 136352327729216) (lf 104465886920854) (lf 104465886920854)) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 122060287959190) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 3539325) (lf 56628540203047) (lf 56628540203047)) (lf 1441187619047604256) (lf 53332555767885)) (node (node (lf 1695889) (lf 3391763) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 1106016) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3391803) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 120410282221763) (lf 131407546245291)) (node (node (lf 12819095703) (lf 3440993) (lf 12819095703) (lf 12819095703)) (node (lf 4228276267) (lf 138552693194836) (lf 4228276267) (lf 4228276267)) (lf 132505178595529) (lf 132507192058063))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 12214902838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7121298999747529801888) (lf 1135028616360984732)) (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 1946378259) (lf 3293509) (lf 1946378259) (lf 1946378259)) (node (lf 1387137825643986964) (lf 12080382004) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6241755205) (lf 68727060930637)) (node (node (lf 88521290514576) (lf 3424615) (lf 88521290514576) (lf 88521290514576)) (node (lf 8389107741) (lf 15301640288) (lf 8389107741) (lf 8389107741)) (lf 1531274456545771588) (lf 13577312605488510795824))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 15436128358) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 15944596496403) (lf 3162407) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040468655) (lf 1187936) (lf 16040468655) (lf 16040468655)) (lf 1477224663142154308) (lf 132506789404841)) (node (node (lf 6241361941) (lf 3457357) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973036711974) (lf 131953610063926) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (node (lf 1135012671898681500) (lf 136355146301546) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 52232641470487) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 7181459523)) (node (node (lf 954848892909928580) (lf 3178801) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91880723694654925561987088) (lf 12885426200) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502109321) (lf 8855486620552901755048)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719529) (lf 14631370824) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 7584211051)) (node (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (lf 4228309039) (lf 119311441764553) (lf 3080313)))) (node (node (node (node (lf 1335431) (lf 208915598639164) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 1089543) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 129757741613220)) (node (node (lf 963870386419851398) (lf 3350935) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 450611) (lf 125355600674856) (lf 450611) (lf 450611)) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 1318945) (lf 3539297) (lf 1318945) (lf 1318945)) (node (lf 1414164371881672730) (lf 126458199326806) (lf 1414164371881672730) (lf 1414164371881672730)) (lf 1080978823360086160) (lf 1080995317913796814))) (node (node (node (lf 73735) (lf 770110) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 13422862408) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 130857454854342)) (node (node (lf 120407060603027) (lf 3260743) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 3359083) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 16643981408) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237829) (lf 132507192107241))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 16107217008) (lf 101716168335497) (lf 101716168335497)) (lf 42336097181763) (lf 1585320401457348688)) (node (node (lf 46732801122323) (lf 3375401) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154248) (lf 136905372803301)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 116561118134336) (lf 105015777091751) (lf 105015777091751)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 55528357437477) (lf 3408241) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592311) (lf 138555109113976) (lf 4362592311) (lf 4362592311)) (lf 1540282755446358038) (lf 8892402629997261095088))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 7181000739) (lf 12214919222) (lf 7181000739) (lf 7181000739)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3391797) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 1785880) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 4228112411) (lf 3490135) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 128656283091016) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434573) (lf 62129856897071)) (node (node (lf 8412526037914533249156) (lf 3449251) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105565935550638) (lf 119311374647496) (lf 141303956054201))))) (node (node (node (node (node (lf 155655) (lf 136904768684216) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 35738356260913) (lf 14967087323)) (node (node (lf 253959) (lf 3326221) (lf 253959) (lf 253959)) (node (lf 128654404575394) (lf 14227767303) (lf 128654404575394) (lf 128654404575394)) (lf 125908377215173) (lf 1603340847750594596)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 16107044888) (lf 132504104607917) (lf 132504104607917)) (lf 58829040083011) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3162463) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120780456) (lf 14631469140) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62128917192781) (lf 61030076833839))) (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 196613) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744817) (lf 12839492372788570325020)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 61029808136231)) (node (node (lf 10330320810210796666888) (lf 3506497) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 59930565189709)) (node (node (lf 53328528777241) (lf 3391845) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575917) (lf 1785952) (lf 4362575917) (lf 4362575917)) (lf 5839151171) (lf 1974385))) (node (node (node (lf 1237127) (lf 141304224751809) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508196) (lf 1785861) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5570601027) (lf 12913153249393488019486)) (node (node (lf 5570256915) (lf 3391779) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 14227767313) (lf 7449468971) (lf 7449468971)) (lf 8486466157489772093574) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 103366241058964) (lf 116560447045686) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 139104396091627)) (node (node (lf 6644129827) (lf 3178861) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138589) (lf 136354743648356) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573102740) (lf 141303419363505))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 139271) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 16643981329) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 14832378013) (lf 3342675) (lf 14832378013) (lf 14832378013)) (node (lf 104465954168982) (lf 126456722931776) (lf 104465954168982) (lf 104465954168982)) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 88255274414894044026257412) (lf 3539313) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592311) (lf 119311441649815) (lf 811059)))) (node (node (node (node (lf 548883) (lf 2072795) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 1441187619047702576) (lf 14698504347)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 1785863) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 3506487) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320592) (lf 100066832859176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1486246156383641666) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (node (lf 4228358171) (lf 128657088397396) (lf 4228358171) (lf 4228358171)) (lf 101553901350691461298487312) (lf 7449927727))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 12080021509) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728417) (lf 139103053717709)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 196625) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 1612345298024710182)) (node (node (lf 1261025489527685128) (lf 3178821) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 68727060930661)) (node (node (lf 87046200935750735069642768) (lf 3539301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094074909) (lf 16107913328) (lf 4094074909) (lf 4094074909)) (lf 51132995625029) (lf 62129722499121))) (node (node (node (lf 79790579942186610048679940) (lf 141304157634752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732491784) (lf 15301640197) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 6644359235) (lf 122610177982622)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 1785873) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (lf 15906611405) (lf 130307900350669)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 136354877866086) (lf 139100905971885) (lf 139100905971885)) (lf 990910679573102740) (lf 141303419347121))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 196615) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 11274616856) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 3473749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 125906229436579) (lf 3473779) (lf 125906229436579) (lf 125906229436579)) (lf 516151) (lf 118761685827734) (lf 3080313)))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 3383707) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441187618913386528) (lf 68725987057749)) (node (node (lf 1302663) (lf 3424531) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 43435608825923) (lf 129757943210180)) (node (node (lf 819742003734659206) (lf 3440955) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 434227) (lf 117659019165736) (lf 434227) (lf 434227)) (lf 129206375243971) (lf 15906726091)) (node (node (lf 14966579351) (lf 3473761) (lf 14966579351) (lf 14966579351)) (node (lf 3422904347) (lf 14631485526) (lf 3422904347) (lf 3422904347)) (lf 132505178579145) (lf 132507192058031))) (node (node (node (lf 1351813) (lf 7449862207) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 12885426181) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 131407277777063)) (node (node (lf 1270031589472165906) (lf 3342661) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 68727060930605)) (node (node (lf 105563922071696) (lf 3457383) (lf 105563922071696) (lf 105563922071696)) (node (lf 35738221977645) (lf 15435874400) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456545771540) (lf 13577312605488510795824))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128104447402149) (lf 15704342533) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 6241624093) (lf 3359055) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973036711958) (lf 136351656640566) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135012671898615964) (lf 138554169589866) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 47834326425623) (lf 132506789224625))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 3020251171) (lf 12080021511) (lf 3020251171) (lf 3020251171)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 954862087519248516) (lf 3211569) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494582086001678942224) (lf 13422362648) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668971721) (lf 9150634525732254580904)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184567) (lf 13422559304) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 62129856929871)) (node (node (lf 125906229502117) (lf 3375481) (lf 125906229502117) (lf 125906229502117)) (lf 4228309023) (lf 136903762043093) (lf 3080313)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 139269) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3375425) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 126455112319016) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 3195235) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414163271698956314) (lf 128657222615126) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1080978823225868432) (lf 1080995317913796782))) (node (node (node (lf 188423) (lf 7382745150) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 14227767301) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 6510338127)) (node (node (lf 5570207763) (lf 3522845) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 130857454854310)) (node (node (lf 120407194820755) (lf 3342663) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 110016824881924623630434348)) (node (node (lf 6644080675) (lf 3391851) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311901) (lf 16912449632) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237781) (lf 141303419363565))) (node (node (node (lf 237573) (lf 3252619) (lf 237573) (lf 237573)) (node (lf 128105521160359) (lf 16643981317) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 1585320401457348640)) (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 1477224663142137864) (lf 132506789388489)) (node (node (lf 12684861595) (lf 3162451) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 117660629778496) (lf 105015777091735) (lf 105015777091735)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 55528894308389) (lf 3441009) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 1540278906820018198) (lf 9445818464107209818288))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 12885426183) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 30238650343447) (lf 3424565) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 786456) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 61030211084387)) (node (node (lf 6375596059) (lf 3539287) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 131954818023496) (lf 136901614280873) (lf 136901614280873)) (lf 53331750412361) (lf 7584211023)) (node (node (lf 8412526040113556504708) (lf 3473785) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105565935550622) (lf 136354006221012) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p2472534 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a621c9ca4307261fd44fd886d1246018450f8c7110ae23d466882f7081d33466348c7714a524ee101893b14a6331c52786e1199f31dc52d4ccd892a17ca63bc7791075000e51b8a431456080c017802d000631dc6348a530fea27dc4fc887510d6244c47e8399066a0e8c517837b198e33045274cc78cce331a660c1f5068131a6018802b18d228ec3fa89ff10de251c65ec4db18f312543614c779456080c02f8a1f0002286465e893b14a60854653493b806200ac63486d51476296c3fa89ff10de251c26f87858b12292a001ca37148628ac1018a211436018402f8a1f005200140018a1905860e4c63b8a2f06f631e43c2808f1112222c446885710b6217c46088eb11b224ec0d8827f043219bc6638a4f03ea3304135826f0612015c52d84cb0ee6129c665c7f70d52332662b89f6998f00c40178cc58d12330e61987f499831b9c3708a3b14b616243b987f70f7232664fd88ef93fa277a3c2cc0113620b0c030805f0006000464c8137117a218c477827f0cde1e14354855d108532661018c9914a532f664c8cbd14a532fe24f86a8997b00c401787f513f227fc435886f134e251c6338a3b0dce293c65dc6670d1131c602f800118e132666348c99147532e64a38cb793c627fa63cc2c300c2017c50f800105ea31e447a4cb5943e000c50c808f0436223464fc9f511b1320e423895786ee200a286cca310050cbe197820302f603e4017802b1906040c519850d14be255c12788df10d623f46378c91996628ba645c3170669255e519820300be287c0008a19057a255c6534c738732318e43a891292af154c4a88a37081a102c6378a2f062e31cc50b8c9e92a3288450d837706d60fec1fc80a28a1b00bc015850d049e158e64588e28a1b0af46418103065e05ec02f8a1f00022864653817b19221434205840d0fee27dc43a891312ea26c41cc87e70fd23252286cc01057a05ec031806100be287c002800112ae26c409b88b7117222f442b885b10c6230447a88a511ae25440d882f918c61dec286856299230af402f8003000228646484c8382f6017c0008a191906324a659c317196300bc0168334995f0ddc4024cad85ca06741d1840d076228dc5318377108e10fa64fc2e5033a244c1cc83a3081a28dc1bb8c9f087d32ae25b8c7a9953121c2814ca589b6327664d88e49907290c197820302f60d441a9820f0416294c6418c9d14be319451d805f143e000450c8ca5194f023c647888a994b319c4a0894310ea21ac48988fd07320b940ce802f005a0e8c2068a37193e10fc651c37d066a28ba650c6cb1001327e4258a5b0efe20ea64ec0f902f6080c105820f14a6290c6348a3b1932287c018802b000a2864047888d10be24ec3fb84ab1402136c64dc871129132666338c97928e322e43789ff0fed31e642b8c71916e04da634c031005e00b463884b713f231ec4358a3f12d6269c2dc87e50d1231e2197c20318d2322c107832e872f17ec400432f94660e4c1cb80f9005e00b4015824f11be238c435886f11fa27fc1974c95894a176c2b086a89927043464788a4991731a40bd82c300be000c0008a191916324610d88d7191f216c646c8b9026d322e1018103190532261be8c879096200a642c4b70d85320e5218a53143e00c4017802b000a286412788e311ca21bc43889ff129231c451d8c6709b6023c255888d190327d449d4c7198ca31c2634c17b07260e5c02f800118d204da63fca3b0942136a639c02f005a23ec4fb832f865e31cc5174c7d86de31aa63dc5f50bdd31e652786cd0d8531de017802d065e31d63fa8c31986223f2633c0310056319a635c3c9087d31a6161820301f2018450f8003143222dc45c88bd10ae216c431888b114a235c477808f04fe31a45178c6b1466318c4d8887513ee31ce6378c718fee297a637c37306d131ae47a8c6b18db06ac5254c6b80c2287c17c877717f131a61018031005e00b4015832f11f623f443a886b1362250c4fc8c630206083c5218a530fea297c6328a3b18cf136c2aa84de98cb12dc36b86c298c7000c0008a19021a086c252866f0f0a1aa2630c8bd18bf27544774c5d862e0ec41984c5b862a083c19a86af18b323ec62bca1713613156236868898a7199c3434c51891217041a383c7189f0f1403f4c4d8bee17b2625c4450a5214242398c49929a28144974c478d361a642a6875b00fd311634d86990a9a122a61dc5751875310e334871d0e11310611086d90d8530fe33487250e0d30f650489bd942e26f261dc2e1014530e6334870e986f1dcc5db4c359362285c46e4c33934e30c650689f8985f1fc45de4c2d820e04146114c2b95fe038c59a4c2986aa1aac613c90d184b278c4db4c23842608545f6cbed0025308606985b6983f074c34e4c1d90de26aa60dc10306ad30661078354982f25d443a89689813004c0f08c08982b222c609c06b1823216c43f4c0f8ee61aaa606c8550025302e0098c0980d62154502887c980f1fd41aa8c0593ee300e50b890697fb2ff44444c0190ea2ffe4fb87ee97fb28144ac4bfb93621aa23aac7550ea601fa5fcc3ef10752fde3978bf58776206a5f9c4b70bd52fc62368b7697df146422c4bed811e2164503888a97d7216c5f4c88b011d2f9e40c8be590da283a5f1c9e9142e27da5f0c2270d852f7e0f483448ac7129431c85810ac5) (ReplayFast.packedGroup 6 0x36d6018802f197536c624386969aeb1d746ba4d9f805a00ac6b94c938006324c0818a3301f2367c1ed8d2f1b6228ba6d9cbe511fd36c61c78d969b5f2f944b64d9f9b3e324a6d6c8031a461bbc37586e514a628ec52d8a4f094236ae3bc8da98cce1aa26d3c6670d5d36966d288028f5f26944a088dd006200bc0158c6f1a5e362c10183f910063694515824918fe294c36b86cb0da228ec5278a5b09be1ebc3464c7f943600c401580290d4208cc01081cb06820d141e380f50bf631fa6d2c0310056348c3778c7f14a5368e33387790d55368611386be9a6f00c4017802b18de0dcc10188031a4a092c69b8a3a9b3f353c5254d49806200bc015880510020de41bb86e90dae1b8c5158a3714b6294c52782f30cce093c3448d7711bd324e0bd805f000228646a4834b1925367626b8a3a9b3712dc35e4d99844e0d426cbc02f005a00ac09883391b2b35ec4564d9385ba028a6c8c96d0cca363e43689949b1b1b444004d8b86e620126c4cd7b124135265218a3307de35226c3c8b310e228043f94d858c7e360e3318d818ab220e26bfc8011a4b00bc01586ef1a4935f61be880498b700bc0168c7b1002201424a84b70dde1b8c1be8a531456293c517866718b535ee50688fc8a1b00bc016850c9ac300c40158d6109be162452d4ca3805e00b465188049ac717e46b14d79928635de50689a69aeb1d7c03f4d4982f63524525805f143e000450c883d107618fc1658ca69a93000c07c8d489ae71fcc0988d71940235be4cd88b29a9300c4016802b026222ac45688b310ea21ac438890712d628046a44d6d8dd220026b5c7830d6535a64838a17123d358e400820318ca358a6b3c86d13f522de50288b69acb27ec4fe89229ac31b443758d6114a5358e52986ef1ac3083c5154d5f90da27ec3f84d5d8dde08526adc83d0ac220ea6a4c83d06aa1fcc31b87e914be16e46268a3e9173281c45c400381f2000c0818c6d149635246acc3db1a9d355e018802f005634ec4028a3f0bf6092c51d8a2b09b612846918a529aab1cbc6294d53993a137a6a8c6eb14b5353e31d883c9a9b12046a5c51108b1352651b8a331a92297c1bb83669a9328cc51b8d491495336618b8cd89a9300bc01687f313f218ec43588fd107a33dc517833507160ce26a3c5db0abe20e26a2c77f1071350e1e4836f087135061bc8d3f848a28aa69ec8e3081e21bc4924d3b806200b46984d39991628ba69bc4db145612841138a529a6b27fc61286aa9a67122403f4d318b4216e2697c37306cd34b61d5881c9a5721bc4714cf586e233d2694c47d0b89349e3b1807e8007000c0bd805f000228641f78c929a4b092c5154d238db234861c088029a3f185c2dd4d1d909620e43bf8a5a9a371e3468cc63f1071345e45c8a071149345631b883899df27e4634ca0d1415000e5218cef14be000c0bd80f900be000450c8c69192534362fb88069a1317dc4024d07844e0da2634cd07145e31a45158d0914a634341aa87e70fd231b451b837d006200bc016802b0496237c435896b134e16e43448a3f149e344e2fb8d118d96201a687cce918993436017802b19e7241c43a8cf29a170df44014d09806200bc016802b0496237446f887510d6241c4d8896b06aa1f9c3f486af0b72125451f85f70bdd33562fc880098d3341c5178031005a00ac66a8a530db20dfc10a88030bee17e45258a3f147606ac51b884b108e31a452d4d07805e00b418a833506aa341660188fa99ab0c745258031005a0d5466a89070bee21d451f89690b76340e32b883c9a0316ec67fc61719fb291c4078a6299f721ac4d94cd5805e00b41aa890710ea23ec19a8a2f042a1bbc3728a3b149e199c66a4cef800605ec02f8001143233bc6494cf98c6e17b267bc36f06cd33d6515802f0056158e2b1824a996f32dc4714cf391ba092a678c64b0be533ae50f8a19107a20ec2b08cea99df0c746034ced8bda33a631b883c865f0c2421f400381f20cbc0018103146628ac1018ce914be0de41b44ce9946628ac1018ce906a20c5c5174ceb8f1e023a482c873120933a666c8351145d339e1c08ce5861209c2671c5b912d633864358cdf93f21fca66ec3cb00fd000e0bd805f000228640018c9299b300bc01683938fea27e450688fd06690d461b883688007290c1978a2b040605ec07c835106a6000c52f83930dde1b9437586d91476293c52d8a530cce33645254cdb90e225c266cc031005e00ac2c484df128621ac4d3868899af211c4024cd5806200bc0158689134e21ac4a184db19a712542f74cd18b7226ae4d589e312dd333e19a8c8d92e21d064cd89028727288450d8031005a00ac0148c6d146e0e043a08a5318ca015c51d82710612296c1c98a2f042a200c2fb8847149628fc634ca630b12185c26f85bb17d7250c49dca0d12d51d06401884b199d0e4e018802f005a00ac19a88fd10d6250c65e421586fe201a031c3350d12018660e8900800728ac52180031276080c50f8a1918d2294c10a806114761fd44ff886f128e018c6338bea80c7017c0008c8c80c3290c6348a53198e293c0d58a2b00c6287c017802d1432132c3fa89f713f227ec43a886b10da244c47e89df066a28bc0fa839319a6023c444885712b2271c2c58399081a0eac5318cd100c601843dc87bb0ee61d02669c78d1075334652d8c718eae)) (q (ReplayFast.packedGroup 6 0x1aba6b1ca0d11bd358631d8d509aaf18dc6a8c3e7107935264fe8978986b30d41254d41982e176a69fca1712e933ae179824e992300045134c6d98ae2692471c6d10dba328a001c1f50dc21a62000c001020628cc0018a5f020203e4636802d00561fcc4fc8a0110d621c447e88b3026232443f989ff10de238c51b805f143e00bc0158a1919ee0dbc1ed8369107a20ec6a782030c8606c44608857111233ac0478a530582089c69f4d398cde336625086a88003000c52f8cd9000132d6017802d062a0e4a4c3c7450d3100060018a5f130e28cc6368a3701f228bc5218cf707b6017c50f802d0056000450c87f313f227fc500886b10de21c44b58947116620f40988183196a04340d888a3140a2302636c00318da297a67ac5571b0133ae67583db06da0d9c1018cf4865f0dec1974987805600b40018a5f148603e407f8c6d1b0e04c402f8a1f0fe627e44ff886b10de25ac4a383ef107620f42b08cb50362230442b89870c8d31b6015802d0fe6280443888b318da04c269bc0310056372268fc031005a347a692c3a3068134761f7883c999b0dec1848434996b00c4016802b0c6e196432b85bb147e17b42f985f5092a3672449c08f10d2224a656c88f10c6262c3234c7f908210543d6866298cf3564697494987620e6a489c5890cc51ebe31d8dba8a1b26c450b8940800700ac01680f90a1a040c51980030202333465a8a371a4a04c43d78a2f06ee0c5c017802d00560cd447d88fd120621d443588711226237c4a189711aae36941018a2b06d6093c1ed8cad07351ebe2868103146603e40018101199a319c65a8a3706ee200c015802f19ee31bc3d783db07f2080c43a89b11b5a28ac12588e510e2252463f8a530dae347451d4d25805e00b445688b110d621bc47e88e3128e34dc69c4cb598da00b40158131116221bc47189471a6e28bc1d28d9698cf28cc6338c6d19693476018802b11ca21c44a4883d0bb2136a633ca3318ce32d66578a3698cf00ac0168131116221bc4a388e3146600c401788051a920de451d8a2b18ce136c125824f05ce128465a4ccd949628cc66687fd1a1f35641b34ccd946633340d58a37108e0ddc531863b1a1e34045174d0f805e0c5c1d88c5d11f621d4489839b1a070f6c1b34d0199ee33fe1ed883c999b00ac0168131116221bc47188af10da26545198ccd146e212c1bb8a5b100e18ec41e8663107234741f885890ef232d46928a3a999b00ac0168131116221bc47188af10da26544918a33005e33345178d970776298c4228a5b0c7620f4331883907b60fa420385810ef20d9c65a8d40999b00bc0158d2f18de0dcc1ed8203100e10441d1824b0682095c5154ca394a636d45274c5b9b2216ea4a8c2510681143652180f912a2316c2fb85f9149628fc51d8ca307b614346668a368a1b33fc4b5897110d621c4481850d146634bc6484cff806200b46804ccd87b600c4017802d005606ac1f38131146622b4697886b145e23f44b583350fd216e2286ccff100614341be8ccc99ff250c46f8031005e00ac6b0824b09be28ac2c48d50999b0c545174ca3949617dc51f85f9147600c4016802b194633fc2dd896b10d6250c41e86370cb2333426b4ca3806200b40158dc098b7254452180f9006200bc016802b1ac628dc6be8caf145e28cc18a8ca306a6316c51f833511fa240c4358871115a237c4a18971026235fc2dd8a3b1496329632d84de98b732bc5198031005e00ac62d85ef100a28ec24a8381145632941254ca39afa28bc6578a33062a00c4016802b1a1e328c51f88fd120621ac43888ad12e204c42dd8d031495358e07c8a4312a2358c51f8a4b006200b401581ab1b8304c4456886b12d634026b1c02f005a00ac6268637100a358c43788b1120204c441e840907ce0ce46e04d63900217bc24a80310056238c4a384db147635246928d631465371e22984c29b8337045194951948603e4018802d0056371c4a885f70bf21ff45258a3f1476373451b88471096298c6e58a5a9b9b0f6c1f38367146525466e383db148603e4018802f005a00ac6e68a37108e212c5258a6314b6254451f86170b7625ac4b6897110d621b443888ad11be283c4818131103a20640ce83a30e5e293c6e78807086a1b94172824f1455373e017802d06ee0df45198a2f069e0cd24a8c84b14b6292c5108a1b006200ac62685ef0c6e12542b98dcf1476162426b894510da265432e86130b8a291c229864b0986028c1f78a33045e25426e7cc4d0bde18dc25b8dbb14a537361f08dc7948603e4018802d0056371c51b88471096292c5318a5b1b9a17dc2fc8a3f1476372e30b85890b7625ac43589431326135c6e5865c9b9b00c4016802b1b9a28ec2c48d0f147e185c2dd896b10d6250c4c984d70cba125431b85f09b9b00c4017802d1a1e28fc30b85bb12da25c44368871141e240c40c872f149e1b8c403837706fa28cc51783150669371e52180f9006200b40158dc70bee17e45258a3f147606ac09888ad115e22c4435886d10de25ac4ca89470b76185c531884514b6162433184d71b9718dc6664dc98b12137a6e3ca431b8b03e46764dc386e6201a6e0c373145d36fe3ac807e91cf21cc4734dbd8e8a1f726ddc779107136e63c6883891c327f44704db79b6620726cfccd118a9324e31f88408007000c6498d9f14bd) (ReplayFast.packedGroup 6 0x1dde3568ab508da2b24558804d15aa11842358e650d06077c55c81d703ba282c4f581d315c219a42c4877711de2af4692c31d0fd524d6692881a91df02445368373068a0d0407783a3023234bc725809301220f24200477795622b5456681d314d2288405285a900262b4442a885710fa01ac0d3877706820e8c40d880f15d91dde1b9837d157a2b0408182f3025e1eec47788ae8d5b27ac0e98ae10cd229a451080b3015e02943568add0eee2ba436c826d04e6080c11387fd07020dfc55e8ac115722ac40ec81e1062a24d4572871d1cbe399456681030fd60d6422385a10b52241c564801310ea17ec42a88ab158a215c72d846b1c6139962fc85f7158a11b45644e5f934e1a1249ac0b501661f843b88dc88eef1ab456e89a703a62b8405980af0eee24d41368203044e2b8455e87f313ee21d44838e5f1582398e1f38e61863a0d5272fc9a71cba2b9449a86690d0a02d4059871b0e4a1f8c4248aec9cbb19a4728c71d0d0924d633486d50d0a1c7457247778d5a2b744d381d315c219a405980af08b61a0c49a8ae51ca22af4113826d04d21b6c1ba8371158a1fdc5608ab91c4a11844fd8a0103b22b244368871132a277c45987769cb7069406f812a9cb30f6c1b64777956229a451080a500da289456a858903561eec3d886650cc60bac3bb86130b9a034c079812b016e060c5f64e5188b62b7456a8e511cb639645624859940e216272dc0b5015e1b6c25b84fc9cb31fbc4fd886d13be1a0c72bc5890eea1ec272ac1ab082d39463f68add03a602cc0578e51040609b436d86009ca32b343f789f710ea25d44838e511ca7040c5584c15982a023a728cacd15aa393e727863b0bb9393e3f483589c97206c5764e39892a177a71ac31d06b124d60e986ad15ba02cc05786d504da089c49a8abc97f7040c2ef4935816a02cc49a8bf90ee21f7441287e090d314244348952926b19ec05a80b300e201bc3b687dd11fb1dc45fc48658eda1f7242dc29b052a105a356cae10cd21ab4572871d0ee608ec4d381d314d2288405980af014a1a145fd8ae90fde27dc4fd8a0110ea21b443889b113be22cc35586a90f621ecc10181bb088614bc2668555052a09a447e8ab903c60dc446688cf11a62ac455e885710b6219471c885510f224d4009805308e203640964bfb88b61a8471a8ac508da2b242fb8acd15aa12842c487b113b6285c5fd4e35816a02cc0578095012629b42fc86ef04da09cc27e83791c6923f611d896b11fa29a451080a50fde27dc4fd887510da241c4d889df0d561aa43d887b3088614bc26685551c96216c42c887f1262004c03584710636036c2d2833302ae16da725c2bd14d2029444588d711ee24e4047821705ea129c722c3e5020e236618a83568d5b074c57086690d5a39143fe8ae90fde27dc43a89b11c962ae40ec8783047629a405980af014a1aac354820304da1bb4562849f107220ec1648185011e223442f88d907de085a726c70f0e1214b42844e4b95c239141bd837115822af4724c7831b91391e0d183e50829391633480b3015e09a413982030ff22ba43f789f710ea26c471f4e4386fe09ca356c6a1016a02cc04a80930d5a1c6c720c7a50fbd38de3158ad09a63037c1994c0181c634c2356c9a715c219a4356868490df30044d846ad95c219a40e9845b1c6e2b142368ac90d5a2ba405980af0fea27dc43a89b110de09a41018e3f8f061aaa437cae10cd2074c22d8e37158a11b456486ad15d21fd45008871116627ec436899513ee21d44d8890708c21e0c4374e3d874a1042437c6a90d56125425084cd099e127c5668ad5156221bc55e8375158206ac331812f0c6e38ee07c85f290df38e4097886f03562ae41bd8ac09c7329a451080a501f603fc611486f862a29a451080a506ae04bc096817701ae308a356c0b5016602bc2fb86eb159a2ac43f0826d04e612843b8820306f20dfc3568abd157226dc18a810310de24341ac4e378d4202d405980af012a024c53686ed0fc209b427e82730ee2080c24a86ad136221d44fb87f515d20de42fc8e35847200942644e33862e0e941984e3190fa01aa717c77515c938b61dd8e2b9c1a20725f3cbe713f538a62d08e2781c616da712c46d0d09388e0718cd10d09303642b8c0c9c430f6c1d1843a9c3f12842ed4e1d887e2b0270cce191401386e3f18ae49c33336c2db4e178776207270ac0e30665384e3428be71351384638f8e0f903238366708a0a935711b434289ab0b69382e41d883d0ac21904704c08f0f2222444c689d6929b28144a643d588aa14fc24843d387aa01e41e94e0783960d841a24e0586ea380e113827099bb0f3466e4e018a92151434b4dff8f2e08ac35f4dfd86ea0d926efc4bf1bbd37ee09d86109bf3152c2454df7897a37d435e85f30f2e1e5408a80a29beb009425e86bd0d861e5c1184df396ee37c62fc8b989bdf152c2484ded8f2e1f826f5c04d026137a64078bb09bcf17b427385f29bcb06240ca843a9bc70f241a14de1896a1af26b1cd6311f9251e4f189469bbf1e5435e4ddd99fe0db26edc71b0d2d37663b888389baf114c2e24dd584061b1a6e9c3ef1a9d374652b8725149d373e16084149b9b24ec4fc4dcb892a080c3624dc987ce20ea6e0c2030d7d36b624385ca9b4b080c1b44d9d90ea25d42ed4d8198da1aba6bfc8751362))) (q (q (ReplayFast.packedGroup 6 0x6ac3f9865f1b1f363c4fd4ed7874620726a0cd411d5d3b560ef83389da701340ef8cea9da3077c65d4ecf8d961b7456e8ae5041e3b36179824c9d9706ac32f4ec99a7e27da763c69715b13b1608185dc9d8725a4081887512ea177275bceb706653b0617987b29d7b3af456a4ebf87b634bc55e4ebd95c223bc33d80b5016618ec70d8ae51d7a32f43f04ebd816a02cc038806f108a20e43b687710fb923be3568ae10cd22b5431d8e1b15ca1ba44778ac50d0e31b47394ebb8b4216d275cc0b3015e0de47014eb79a7e23ea75acdd90fc1386e3ba883891df2b8405a80b3012a024c38d8e1b0ff223ba759c3771579386e3928e1b108a2bb2661ccc318a93ac61bf88029d5f16842db4ead997a1f72755c1a10cc53aa63348ea78fee30cc3434be38fd62f8c3fa4e738da239cc56e4ea5845a1b1a751c22d0d853a860d589129d3f19a43434e9d9c4a11b46684929882221ce43989289d3731bc55e4e8b934a1a1a739c4a11ccb1e0c3544e418eea215265ec77110ab18ec41c46ad95c21ab443588ad136621545748e41197a19a40e98e73156a077c55c8ab115822ad473280d31d362b3404980911d1603e40818abd08020d9a74dc5f915aa2b145588e97835637aa732c1d3068932f67208ac110aa2ba4356886b128624243ff8e9715720dfc1b98ab5157a2ac41ee831d06ae0d540818203047e083c5668add0bf2399465e8ac49d173a2c0954e9997ca392a74bc7ff03a602cc05781df156a0de41368abd04063a5618a8e9387ce0d52720c85515d239041c0837d156a077c55c4e4195c21ab4435885515d22774720880315aa3a4c4258ae49d271c743ba87b11072162431d8ac50bf22b32720cae103a619a4356886b136621545748e73156a077c55c867b016602c4038806f0ff210fc21e83c915da1db472086d115ca3a463ba8e8f87b620ea746c31d06ad390642a8ae90ff21ab443589dd13662b8405a80b3012a024c7468e4115c93a3656e8725156a19a43b986ab047a1eca739c0b3015e09a413982030dd61b645728c0f15b92f965f289a89c9f0e8c670c3730681269e2c487b0926b16243dd485f816602bc1bc827290ab3384356477786de10fa356cae10cd2269c50586ad156a077c55c8855126a217c1d1833b0eee2b041e48aed0e4a1a1473f882090db184c2e647778eee2ba442f8ab107461fd44fd886d12463a2c438c3e10821217e55886ad156a077c55c81d3068e1ddc574885f0d5a2ad449a87f5140221c445989f710ea25d448381df1572034c7278103157a0dbc5608e7302623a2e0d58ad49d131c9c742c46b0d093a0e230849909b539ce3568ab503be2ae449a885f15c21ddc57488550fea27dc43a890712ea280443888b301a6393c0818abd06de2b0407e89fb10da265449181d703ba282c4f589a70cd229a451080a50486048c56a8e73082a0e2c7428aed1d061fac43e8e878b4e3032742c5ad1442029440a863b0cbe198c0ab88638a6201ac44188631306189a741c6690e4a0efc34288190a6a01aa727c12d025608fc56a81ab15820dbc7278abc90af040c733485595c225ac50586ad156a07740eb81df1572217c4d381d31d022b2473b85a10cd229a451080a500da2894392868508ce2ac443485b70c4201ac43e885710aa004c05b80f5068e0e8c7254e819cd22bb242fc9350eee1ab455a81d703ba077c50589a703a62b8442f8ac91cd22bb43928e7b95aa39d630b88189cd3203c568485f95622b3455a8ae9157216b42fa8ac515aa1fd44fd8a0110da21c449189951166217c1c38ad50bea2b140268ae10cd239a41a385c10b7e39d45768e7b1cba1a14572871b109220d273dc46b08c239ea73ac6690e4a2064342853508c239d273fc61308b61732734c3a3079239a242fc04d157229a451080a506960dbc56081ab026204bc06980b9068e0e8c208841703020b9c08688a3114e215c42f889b111a03a404781550afe199273ec20f0d5d39ee5348a21014a173406987f7140221c445981311cf6069c6054e7b826204b40d580fb15820dbc55e4e7594d2288405287f710322804309861d10e2173403588b301a621f4098812d10ae06ac42a8ac100260dbc07d8abc926b1ab455a81df1572282c0e98ae11cea2bb439289349ceb39d45584e798b4616946054e758d5a2ad43bb8ae903be2ae40e9834107460f245608e6b1ce939de334872708de1a1273acad51ce706ac3fb89fb140221b443889231166105c72fc24302611dde4d38ae10cd21ddc72f4e718da221144014e6f825e39b64838a171155397e342871b0e4a1c745768e5f15c939ae06983449c3702d4059871b0e3a386a734caed1c971c9440d47778d5a2ad40ef8ab903ae07744f5896b03a62b843348a69144202940368a251cca2b343bb8ac50bf62b2456a8ab108de119c2d088690b6e1864035887d10ae215400980b701ea0d141b98abd06421faa434ca691442029406c80e118151dde7328acd0d061ab455a81df1572075c50589bf03a62b843348a69144202d4059846b08c22b54558804d0eee2b9472587fd0ffe0dcc1be87e1157a2b043b88103035604bc4558875120e25d473387e906421c1c2ee80130ab621a44334e6787ce0d5a725c67b00e201bc725876d105a0d02725c3410746392c72fc0b50166025404988450fc623be3ef86d10f49) (ReplayFast.packedGroup 6 0x22cc4578add15da3e744da89ab15b2199c39789b71c3a116c70949b7915e2b7433386a91366283450589b69c3b02d4057849509423cca4dbc61315da3dd456849b595da2b447ce8ad5116622bc56e80b30162184c2de85fb15622b142c484a1136e1f944da8f5d0d5226cc4d88a0d142e282c4c8881d1d8e19941d187ff035638724dac0b3015e1ff43fc8ec7141e27f44a289b509ba1abc02682031ec53b1e40c871b0e5e3b1a4dbc8af15ba3e742fd8ac5116612845688ad50b122ac430989b709423e9a4dbc9b1136e285c4f18991128225ec26e85df024619927d3cf5d1f233e443544f5d8ee63dca457cad1102222ba6dec0b501661e4c6de49ab8bf63d724d4c72f08da25b640c8daf0b6923be4fe896c915f22cc568861315c223bc7d386cb0db21b4436b8ad9156a2b9456286690e3a22bc3158ac90b4226aa457c71d0cd22bb445986131032283c50589fd141a26a4457894513261a1422d846d15922b542e58ab10b123bac069804d025a176426e4fa791de22cc4008fa91f4e2b527d4cae111663e6e56a8e4115c93d8e1388ab491df22cc47788b31f362b547b18fa790962b047d2c63b1e253e6e7cd8f629f4727f44d44f6380e201bc734876b116601b431a85bd0d2e3d8a7cdcad511663c9631d8f249ec73af456c48ef8d9623bc56c48b395a2203c4594f1193fa22ba459cf1111662ba4566806d00e217dc31a4f119ec62af45768acd11662ba45688f110c2617b407c8f9b1f462ae27c3c3e71f0d3e8e4088ae117f20fbc3ba87831f0e2b9456e8ac11f3f212c6c64f9b95a22b544598ae91e222b347b18ab1157a0fbc2f680f915da3e6c7cf8fa1909635f27cfcabd158206ac1d5831d082235a41ab4f9d80da01c431a4f9b90763e6657287751ee53e1e18a8f871c2d3e2e18b83329ec72bb456688b315d23c4403680710c262b5431a85f7189a17ac7b18f8a9f2f1b744034f8b95da2ac456a8ac103562b0469683ab07c23cd65058a0d1e693d8e2fb8377100a212c5728807156212540898f8b15ca125456e8f9515b23d743728f629f2b1cbc6d58f939e4620627b1cae500da289453680950dea371c2e58f6301e53e463378f729f173bd436586d9158a2b6455a85890e5e013440c84dd141e3de64fe894491672b3473488b2920f17d45f948b38fe62bb430989f9141a282c40e83a31f22241c3f68ad100da01c431a884f11662b747bc8f1715713de605980b106de10d41ed8f8a9167184c4fc8a0d141620741d188190e3628044cd88b31ef22b9478880b5016602c478b8ab906de10d41a183db01a616fc41d85ed17e62ac43b880f9158a04b43ee804d0daa2ad27c8caed1ef22b9456880b50166024c04a86130fe627e45068a0b10321c6c70587df1f1b20443d24e0b816a02cc38d87df0fc61e4c3648f9115c1241e55e8aed1f1a3de43f98ad50c2627e44fb8a0d142e282c48388190e361a845728a69016a02cc05283ef063a2fe41aa877105961f7470586c91f231c9456c4f8d957a0fbc7c64f8f8cde1e0c7764f8d95ba2b447c5c83b1f131e0c7b94f87941e242c1ab4f8581de0d0a488c92b12213e0e3d684149f03008c25e81170be53dfe333872f1c493de656886131cd22bb47bc87ee9efb013455a4f7b88da16ea7bcc9f91eef28345058f759e6e3dce4088ae09ee3077c19a4f6f8bb61aa47b6cc2512f5132605a80af14da0254280850308f213227b5c0b501661dc43c187df0e8e2b827b4cf5512493ace05980b107b60fbc759843c9ecf02d4059871b0e4a1f743c98ae09ecb1dc441d4f6381260244536809515ba130c3bc8023004a045c1b988070dca20ec1198f6187b60d927afc6cb0d7d3d763718ca89eb71de45724f599d921fda654c0b5015e32a27abc7b91eab278c4f04f5389423d462c484d49b9b1fbc6e685b49e9f1d5c05a80b3108a3d3636e87e29e9707d44b8c6cf0d351d064b8874106653d261f0883a9e8f12846d44f4582063b141f38f439dc60d5a635c0b301620df46354c2d86ae30b41aa488d911a023a7a0c4a10bbd3cfe36486969e7b1b8455a4f3b8ee21f7a79cc9950cc926664cd89989e6f1c7c40c4f3592421042799c4fb15893cc661e87089e5f33bc4114f2d89021a5c35a84589b6f03e42f049759b6e0cc243ac97510ea282440e4f2b8e361a62794c0f901a121ae4358a0b10313c9e69f89909e4b02d40598eb497cf1fc43978be69e47315c5044f21812229b406581169e3f285c4ed4f1d874610d278dc7f113f23c664358a0b1e2f0ec440e4f11812a02447884f159a5e2ae2789c3e110793c4630386509e1f197c40e8f0d98d2264a785c8011e13201c1bb88509e0f1dcc33786a89e0b3bdc7754cd381f2334a781c0d31df93c0609680f90bdd3bfe07783468813102432f4efd88b6172a77dc1df18a53be605a80b3108a1b443f04ef79b1e1fba77ac0b5015e3bce25b86d70bf21402778c5f9100d3bbe07183349ddb083c3554eeb8b12197267dc20f0fd61aac67d89ea921727f44854ee993fa26d2773c1df0662018462a4e199c321fd263ec0b30162024c0488c7d080610ea772c06d144a044c07a4c7d816602c463e4ee392fa266c4874ee192ee28344f54edf841e2ad24b5c96b10d6264c32f4edd8b42128423685db182e16d276dc0b5015e02545368071144a132424884fc9db3)) (q (ReplayFast.packedGroup 6 0x25564f687ea925b27a43f548f393de1faa33cc99f0cf1232e4d086789193268c33c45ab92ca16aa463c9610b5522fe4af85aa9133259c2d5489792c616aa29dc9550a7511464968450854323cc15041c99196072244ac8c70391224646481c882b322fc0ac40c9912a0322447c8970191221e44c80c8811f22440474883911e023a035c88700d52206440806a90cf220c035401390ce004a430c8610025217642e801298a300e46284c6d8cce31b26fbc01f1bed37d600f8df4984701046114fcb80963f2a7c0c01f1f013f063338fc098fb0f2463e4f5d8bf63d72828c7731a7135ae3378d6aa09f1b94690410b807e042a17cc0ab05f10bde05582f685f702ac17d41ad815206b20d8c0a9036106be05481ae81cf00b407340e9805a03a217ac0ab05e9079e01781e683c700bc0f141e5805e0792086c03f0219042601f81088433010410c42178082085a10dc0410435129e02184a68957010c25544a9808612a2239c03108e5312e0188c4a88e300c4238458b815a162a028c02b00a1013e015804e8b1f02b42c7458d815a1632029c02b00a541363718ef098d7211c6354fb9816a3ee26dec6c91b79371e0258dc69bf300e46fc4eb98db23ae26f7c0391bdd167605a859c8983012c26044c580961312263c04b098d130e02584c2891f00e4247459f816a167a2ccc0b50b31166e05a859a81e700d407940f5806a03d2186c0b306190c2e059830a862302cc188431381660c4a02ac04500a906de05881b680af011402b41b5816206d261dc04b1875045e02381168233011c08c411d808e047208dc047023508de024823684630124118448b8072122a07bc03501ed0c3e059830e840300dc1004235809208d211cc049047108ce0248232892300e4248448d80721232249c039092507fe01b81fe83f700dc0fd41fd806e07f20fcc03703f13ffe0588ffe9eeb14fc7ba43d580720f5271cc6e5100d1b161ad835704061fa471c86c4a0971d3c34c504983561042823c4bf0d8d41162bb85690fc1410e3ed856b0fc5410625985ea9387278c4e15035a06a1fca81fc25509f931e61018c78a07b121434d503b866223fe4fe88fea05f07cc34c49bf941a26fa445c15b087121fe8188789011e222c503887f205e1cb4395806aa07311ec22c5037890a1a7a81aca0b13f140ce06b812a8e971d243a5807e911322240474fed89423fb223ac4dd09be110c23a50318c3a0f0c40e502f903620641e183c10c3601aa816c2cd05960d52815c3f72053190441e502781be0f0c199502582aa0cca656ccad011d2216035898d1109408e3f28684a0431c6c34e501f8e3e206a4f0c9e113c6265a80ec18d0879406e18a810306b23b8c2f0494593fa251426e5019892a17aa7f4cfe90f61216642c8012a02f0bd4608c06b182223da80ac2bf057a0d52809c0d3066524c65038930a0231bbc401500f8ee220dc2f084950d8140363b8900b892a1af2505ca0d1416206a804c5430ed5401e37785f9101140163c1883897fb2ff40475003895e17ba800c71f171d3ff624a8ffc9fff061c0ad81b49fdb3fb43544ffd8af613ea7fdc6eb10053fe637288029fef0e8c40d4f1f8e5e3faa4d8cf1f13613fd63778ef09fe71bbc4034ff1897217aa7f7c51b08b13fb63f285de9fd71ecc7f4c81b1fcf31a44ee4fe5890a1a5a6dfc20301f20daa3b3c75b1b7d1d963b2807d0ecd3f8e17a808f111223d27f0c6870d1a19ac2384fdf844e0d927eec31d07de0e6a7edcbf910763f661f08b428ed308b41b643ff80f601e43b443fd87fe02741fe4fd789421fbc76485e09fab283c4ca861d103a053c32f4fd387ee3f46322883c9f9f2c6c5dd82f307c2103a7e6c12d025606ac58d804d16ed3f2e26085671f9315d43ee4fc78c6218bc03f442b8856107c1b24fc5833210027e1c5890ee61c7c3d84fc18fe233243574fbf868a0d040b480f49f7b0eac5b44c45988a3eee01c869a9f7315242cc4fb78dd63ac24f5c9eb0fd530a6107866f18513ed60f586989f6735e426d4d938092364a7d8c46d16e93ebe01a80390b953eb62fc8d6c9f572a440514fa99b2a0cca7d3c5f70b913e460ef8f911df53e760ca85f29dc3199c3348bca9a4b34947708ec4911328144444f9180c20cc27bac4550a413c965d885fb16e931b63548c6d0d0927ee3f58ee10bb5274601a80390b9921f656a8e6915da22bc5748ad91166029451086130c761fbc4fc89fb141a27f45058995103a206432e865f10aa353c0a7829f0e5e1c9439c8cf5059a01ac3c8887d140a274275fc08f0212223c4ea88a89d5b0c5c19848af95a2203c4574e73984e0d525f5c46d09aa2fac2da49b58e661a1a4bcc11f1d5d22be4da8ae515a23e7456a88b3115e2b743098e730bf62ac456289790dba2b644088ebc92f31284576863b1e4a212c56081ab0cbe26544c989fd141a25e450585e11c2e353c6a880f91d7e2ae2739c9b515ca184c56888b3115e3e7456a8e730dba2b7405a80b31eea3ab27bbc1ab15613dd63a28ae11ec71e0c42a4e738ba23d745628aed15ba02d4059809300de02540388ad90cce2044570876d0f4a1c943ee8f931ce53d7637484c89e671c9440c4ec78e3620624dacad1115e2b747ae89b4936f0bcc3dd49b595da2b4430989b51eee26ca4dac8af15ba22cc4da8ac509423e4456849b58c26) (q (ReplayFast.packedGroup 6 0x4354351880d170e2ec45d685a1200a1fcc5d589f71a7e176c88ed00d107136766ce89f6a237266432e46a396660c5c5c38bb10b421fbc4fc89f7125a34fc2ed88390d4644664068bab175a1b2488bce1b175d44565c78e1b1721444e41e8d1d07c22ca44ab8b2aa22320f468e83e1169a255c5b1510f8b720cd4886c45b03a61a6a868c83d21a2425286ccdbb1755072686c81c8a21734745ac510989423dba86ad0d5174d441e36e8698a20b0bcc20751038d961b8c5bd50d5a1222e5c86a91019f4a2d8287fc13701ce227c45d50fd87de0d5a87dc575098143e6833837716d543de7628b54a1eb20345be50eda1da1de4879c80d17a543b64068bcaa1d31b2c35e41c9a14a2ecc5999091039220e43b8880d173e386c3c18ba121d22e720e4d09121da0722878c7f1176143be2408458a1db1f9441c877121d620343f98bad13ee19bc70d8d3f17562ebc2ed86c92015072658c831721da24b42d385a9148e2a3c5678bb10fe627fc41e883907e60fc43b8880d175a386c3c18789175e2eac44686c910ba1afc0ea827d04060722876c9f90fe243ae41c877121ba386c3c18bd9179e43a63ab86c90d2e1f6435e84870912439e2b38598a14b42945d450e585d21ee2852d0d9214a2eca871c68717d21c9c60950a59666424418b90a5148e2a3c5678b191762077c3f889f9101a35dc6bd8bad0d0e0cc4870c83d10721e243938729075e437e1f983f1182943764068bd4a1b3424486c50db97420ddc8678b9ca1b32ecc78990d796c2435640690d11759434e60882f8a1a3347441c8e1b16961e0c5d783771756433e3688802a19b20141bb8af4a16307741d382ed04f242c2865c8391c361e0c59e86d11671432646f8993049e198c863c2e5033a10f2862c58909b9430e1f790c1901a2d4a85fc6d7100142f605680a90cc53eae5688faaa177291c5478acf16322ec40ef87f3214227e285cc2f313e942de2398013126d42d618b892ca167424441e50b18e520a82857c8a7111942a6336866b0cce010c2da8eaf08da037485450ad835a42ae43388c4a15312a4853c013127d429633490a3901a2eb2850c317127635ec49683351d5a19ac33680e501ba0eb46068e31213f185484ec46f0b69426e46081aca133197c6c286151829425e41e909587c22d82849cd1d1695285e1d28a16a1232e9c847c63b172d42362e584530bdd422e2b485730a01422652f8bbd154e2b9c5ec8b090cbe19740d381a1210f161c2c08c14a10b13bc27987dca10703c41e38342a103040c2f0507f96a61c945a7507d809a093a83dc18d036941e63b3807f09121a7283bc2db05be074283ac22b0d8d41ce36986bca0e315cc2b78458a0df012c02385eea0db2c1c5818fc315ed41ae68e8af29c7f19bc71f506987c20fbc5a14fd9907a34747ec50679a3a2d5470d8b52a0cb1dcc38350639dc241863928684a0bf27244c6905d8cd21a12552caa517a61c945e24fbb806e3eea82dc589009a137282cc64d0aee194404e81970f461ad42f75057813a194a327c037006a0d12326c64f013e193282ac09b012e194a829c197023130de24184fa955b11e427d4aa9986e2ee2552c71f0e5e2f0a550cafd02062d2a54ec5cb02d6171254cc11306cd2a5640d83b1166529c60108a7095233c5c40c872f166d2a361d8872f151329e46d9881a950b01ec0a04a81809601243634a7d8bae0d624fec1cd13f929e60ef8c5c94eb3ba46a484a10bb617843f280f90d5e080c107836b16a929c60778a6d868a0d0c535c2b103f5289624685c4943717ec36b8806942f0c5c0ef8330941b0f742074a078bf62816371880693fb0a940fc49f5863a0f7410783551ad2103a4f9c1dd18a5009e52e802693e329144f949ef948227c24f6ca3913dd27ae51a89ec93d329944f549e3949a27a24eaca6113c5272652c89d4934728f44e449a19462268a4cfca291341266e52a899e931b29444cd497d945a26324b3ca4912f925965128966923b288c4b240458066011201dca1d0075028e014891c80ab00cc02a40578066015a028c0a700a1013e053804e80a7029c0294051807a0142027c03d009d014e01e8052803f007c051401d803a028a00dc01b0145009e552802693e72a3401349f19512009a4f7ca81004d27b653e802693d72ab401349e9952a009a4f1caa9004d2756550802693932a1401349a394f2009a4d0ca71004d267e54e802693372a64013498d94ea009a4beca91004d259e536802692cb29ac01340998132009a04bc097004d012e0258026809301240134045808a009a01dc03b004d247650d80268137026c0134047808e009a035c91d00d5004e48e8012811f2634047488393aa220a433c9d510cd21864ea8860927b275449e493393aa24ca465c9f51195225e4fa889690bb27d442e48d193ea2342453c9f5114d227e4fa889e90f727d443d4679940e19e2463ca07118d258e50389c8929f281c4a748eb940e23aa467ca07119d2276503889c917f281445f48e9940a23a246aca0511a9228e50288a292ab27f44aa489193fa2242447c9fd111d24b650689ea912b283444a40c9941a032248aca0d122924ae50b892c88a3285c228415992560562443c92b110d246e495891a916b24ac45a4961933625f229dc9e30a750a864f182a08393278c0e447eb93e61faa4afc9f10fd5) (ReplayFast.packedGroup 6 0x2f6c3688bd0a2a710e421b819d05ca093c46f88e51af6266475683ad10c7298c575865f10c6198a861cf1321862dba8a8c147229f0b1c653514d86660e6c2079049082202ec0a282e701ce227c44650ff817643fa031c0631665452e37186dd165a3bac59e406380c62e9a8a2c7711a294506338867317d944fe33b885917d20fc43c5883aa25b1e4c35e51118eea2fe286bd111107242ee36586dd176e1de45dd42438a5e19920e4c4530be5018e18b824303922c6403190d70c8218fc5c38a47151e2b3c5d990bb17521fcc4fc89ff140224ec6bd89bf1a5626648a08be9111a222446088f5225a24b4894913d1c4e16d42db844901ca0374609885d0a5e06fc3328e33035944f630c8615182544a618b9128a25b21ec5c38acf151e291c18b87e50b46169442e81d51c660cd475680e501c616c41d681ad182619942bd85830a4e161c5ba8051175e0be436f8245101a44b40e08bad0ee21c3a86bcb19170e20e485d8ba917661dc44068bad1c361e0c5d78bab0d92366c6ef912b225942ee3f989f91af635dc3f6831703be42ec2d9c3350fca16cc344406397660c5c86b86410c7e2e1c5238a8f159e2ec40318ba922822fa444688891262229c57e80e3227a44fc6678e2703b625bc4b98947120a0ccc1d283af16c238c48a285f916ea45260268469228f160c26f51459002201436586dd06ee2eac5d78b4b22871de45fc513f81c60c5c32b86190c2a38c41d681db067223ec481892b19b635bc2dc8deb089211ca89ec63f0c8218dc18b87e50b46169489e8a8f148e21640ea88b9159e0c5c2e880e3066a44fc47d89030bf2318c66d8d6f16ea16ec6f5804d08d2069c0968c13026e04341d68fdca2830fc441d878b214544fe5678a8f148e20042f685eb0dc61b2c07c849516ea2eac02691350d5e04b445a89baa27b2b3c5478a470c6e195432b85b10c3218542d78e7915fa44f419a85f912062dd46b78dea9cf307540ed8e78a27b20042f685eb0dc603e424a8b750256013426b90a1928e22c2031c31703be018c8508ccf15f94286031865715fa077c5678a8f148e0c5c07190a1066a22b447d8deb12562dd433385f9217e2eaa031c637062e018c57e81df01c60cd44808903184a336c2dd846d16ea17e485f8fad0bd62eac5d784951b55018e3f285b10b5e077c03150d7907a0f8486b8bb0999f038c6678e26a277168c2d28c0ca2732d943658b66a243038c577510b9c3620f468e8b2307c22c3c36889571621090e1218ba6a1c318dc07c8c4c84872ccc12190e0a1f32234453810ca1c3428c5d950d1809a223426e84df1902225622184aa84872c6412181c9112a2eca861c5f7100a0ddc88548bf83be19a43f889f91aee35ec34390e11d59225618b88bf112a18dc5d48bb10cd2077c2fb85eb092a1a8c4d989dd1cca2eac4838d8d16ea2ebc38e8e56a03317dc4004895917e2ea470d889511be20e43c190c30bea406485f8fad179940665ec9019179d430e78988390f061e2441e83f107e6077c33486fd21f2240460e86870e524344861511795b62a6c60a50f990721dc441e83f107e60c5c7568335075a034c86185f71f4e3ebc2e588050c6218bc4578fc7091a114c84685eb032e19442b490f91b1a35d43ef830716cd430e5538ae717022c24047804d11f20be41274895917e2ea40ef8e1b1e2619a418b8d771af624b43448447066a02fc0ef86691aee1a2401886870e521c9c38d8d7b0dfa0c5c3518ead0bee0e8c1d78a6115d22a9c5738b6d17b220d444086311f8e217418381b904fa22540fe8207056e2d5c144809d07f206d421d48bf862e16b42e88ba9148e2b3c33481df0fe227e46bb8d7b125a1a1c3448331066a02fc3938729088e0ebc45f8e30a0331b4c8754f03809a2b460d5812e8d4735dc6bd86891e060cd2121cba70d4618dc89081c90c8218fc58c8b3317662ec44068bad0486241c2fa8bab0f0619bc3f889ff184a4064354424395a220345d68acf151e291c33d85ad16ea1fcc4fc89ff140235ec7aa8947184a35bc89c8bab04862ebc3ab86c921861a6488b8b60848716243ba8242a27335ec18b8acf151e291c3c1866f1c7e1aa4496820d0412126c446885d018a02fc19a823f025a2bf289bc1ad0cc9090e18b87b90f620bbc1748721111224bc7188475075e090c1985135841a08245f6511783a638ca351c1c90d462efc4068bb9222e40145db5117a22e2b5441e88391c360f843b88bbb16c6366c86151178d92386c5dd46a3a24207245d991170d4544662c1865ca22f20e43c190a28d473c4c35150f383a61a62875c9071956366c2bb81970ca1430e7dd87571bbe1a5c89584890fc633741838fc710691a8e88c883d107243ac3b886a31b361af435f8495097e44ac896911721e643d48618589045a1fbc4ff894709aa116c899c69b0d2e44c615981f8a25f1dd45d7512d8eae1f62895ce010b311a8e41c877114aa2b745b386a30eae1f643ed83071f8e380466e8834a2530eb4893c1db06614496127824d0376086a890d1210391448e1798e54a24317dc40086cb0dba20145d78bab0ef220ec5fc83e116960ddc5b050cda19a2bca88fcb5b06ee2d12876cbd30b122df2852c6cb0dba440c2c48bcc8d4720e48768e1b0f062f320e4d0a503921a8c5d950d5907a34741f08b5912ae2dba351cb972122))))) (q (q (q (ReplayFast.packedGroup 6 0x1de47ab88b0a34f038c18b8335120635bc66d88fb1806240469583ad075e0e8c5318aeb1556469c6a7883d10762e94320863f23522d641ab8355205a03ec10391ab91122fa4446885d1c6244f423151a986ee20142fc8b83009a37ac127819d05ca10fa8d3c3db07de2d641bb843708720b940ce82471b7e04aa8c5c0e314c62bac55583170fe627e46bd88c722520cd40ea832d23160fcc1f888610f12455a8d2c1cf050537164848dc506ad33e607c8cf8a3470cb471951a18fe627e46bd9129118e28044cc81d5065a462c1f983f1106e42628cfc80f00c546761d291549d1724ac745519ba2f208b42f9864910c545e611684bf10c542668bc81ad2131464e18b87f313f235ec19a80e301ba44a44638cb1140226644ff8d2b122a20ec41e86410c7e464c430888917d221dc46088f51c6222e489e81ad026e19941d085830b0e070402882f90489466605380ab049d465e10d8246a32b11b42da87e518a9464e16082cb048d46261638c14919324b42dc8449119121863f989f912764622196c7f3107a18fc320883b13f235ec463891512760754017831710c2245449d81db03aa077c01783170c2a44f473c888517d224b43c5878f058e23242248399065a16e2430d18510c2168c2da9191889224b2430c86110ba22f44468137058e0e828bec1d90fe627e46bd88c7122a0c5c8c2918f065a45f28c7c7f313f224ec70c85bb227611bc718518d91122fa4718913d08de16ea8c5c7f313f235ec463893b107220ec320863f07e24626444888d17d238c489e8463230a21728c3c33501c62bd28c2c5a501ba3862231c5a308c616d28c1cd67122d460685780c1073542be1ab902d215e042a8bfcb09155e29bc3f989f9122a45f61cd914f073145ee22d869ca2f323044618889227a45de67a865ca2eb17e485f51738ef22d9a89ccb6522721b743bc8b6aa2e32f143ba8bc2a2df2da43ba8b6aa2db0ddc579516b840638fa8b4c7b30f620ba484351678b4619d44aa515581c641246c48332a27f16842ee48c7862e0ebc351c0e5066508fe03186a3101e08fa45fc18d0875218e00f801b009108fe43180b7964e2f748aa863b0c7e190431b87f113f235ec89489f7180627fc4a38d2b122a0c5c05b8837047e0ebc387c333028e0e6a11fc771174a35ec5938a6315d62aac5ca823f066a1c3c5ac835706aa40b405c8203041e2fa45e8889d1826241c36380e717061254090913e8e1f35ec19a8b0b01ae455c5d28aeb15562e543c5870f17d2004433b88c7125908fe3b88b2714c62bac55581d5117e2d641aa902d0406083c11f8be917a2304c48386c71706125489fc58309b922fe59391570e1f2c2c1a58aeb15561e0c3ba878b17a22224047890711ea236c5c182f904360e3e026824c816f2c9c5ee87f113f235ec8948a01133227fc6128d2b137e24548aa8a6315d62aac18b883b17f20fc45f48889011e23d446d8b0b016e0cc419981d501ae037c8b188591826141c33a892d0e0e113429c87210a661aa417c866504360326092824c816f2e945858aeb155620ec1f88be907b62c9c6bd9129137e298c18b83af071e0e3460980b7066a035c8ab852d0cea44fa05bc317065a455c5fc8b59137e298c5328aeb155614b43f286750cde44fc5e880b7019203e42f98769097a012a296c7090a5a1c3a431cb2717ba22fc4318bc8a2631a6c34b81cb2261218e59387f1107a0fc41f9883913f235ec8948a01133227fc4a38d2b1eaa24548aa8aeb15560c5c8b0886306620ccc0ea80d322ce456c5eb916317d236e43bf8bd122ba2f6a8b1c8b911d609fc1cf80bb026d456e5ca8a6315d62aac3c4915b17d222243168c131182458a8b3c83d07e20fcc41c8aeb1556050c0aa8147029a456c1cf866104fe33d44758be890c734745ac883d07e20fcc1d183af10c5458659381d322ae1dc45758aab1c361e0c3c48bdb17a2222436488f50d7e0be4101824690c720f41ed883910c636e43bf878917a22f6c5eb915d8e8a4562431cb6f172a298c5758aab17d2222460988c122ba45945eb91610d3a1c6c3a2886317b606742c3843b05ca1eea8b0d161172945963b88a651c361e0c8ad8bdb17a203b436486bf0d3608b42408048a2bb2e548ae91638b9a458622d848710c62e0c0d6858322bf013426f515d8c5a455c8adcaed14ca386c3c18bdb17a21d9c8acc6c90d3122fe5ee8a6315d62aac45f915790222f5a8aacaeb15560f8441d883d0ac219043f8914d93f2280c6bd891510e64532871c6690f16438a8a6c31707c20e948a6515383be31d475650c383be1a32351c063101e2e5459390c30c6e190431f863b174a17dc80c8c4d100a03e43518bc90dba1b2c5ed8bd10ef220ec5fc83e116b20ddc5b746a3900a298c5758aab062e077c8a98b6f06ee2c2c5ac83ef17f20d5c4848d7b0d460cd4335866d0cce035c42c8bd117d21b443c08bdaa2a70f8450b83a51af624848248b0aa187430c5e490d59072435436e86cb21932f6c3bc8bd0a1872c9c5ca8f1321862e945b781df062e353c6e983db16b20ddc4028b0b0bf62e0c02690c9066a24044818d2b1ade092c6df812ca1932e547898b6f21862e946e98b5916160ddc40285fb1706013486a8d4f07e60f6c0ef8a6315d62aac06f80d722a60e8c75689011af634ac4a390c904963a0c67a8589226a) (ReplayFast.packedGroup 6 0x206c818891707e20fcc18b8cb11d5a44a4199920723f2075471880d3150e0e7c4748fa704fe2a2c3808854892f48145078d67092e484e3f88ae6892f481450788ff142626645048c631422270c6b38f7911c2125a906c78904fd125e18b87f3092e409c58444978fe60ec475681d5062e0ccc8948cb1241a184c30d8496a41b0fbc55383e107e20fcc18b83b122ee220c047888d17d2231446d88f91826458c395920d0cbe20e470d81ad024a48463c182f9241f086c126520d954e20dc58480d710ba19d42838706a40b3c5c81886130c36454c90288ff1ef2359c24bd153062e32c489483b10666034c6098a7907e20fcc3f98b93154e2f1c5f485cd08b6121c5c0857f1612035c0269201092e135a8a9c31707622b9c563915315ae029c05687f313f227fc6bd89470666034c2e6845b090e482626f8ac2a40b0c5c9029209005a00ac0008cb12417240c6b7812ca413481448b8f170c360ec440d903107e20fcc18b9209007e002401e8aa70fe627e45008d7b1ade44a48fc812f110a0e7c32b88f110721c0413f5209a40e241450183b110363c5c30d903107e20fcc3f99209107221fc8fb520987e20fcc31f8be918261cb48fb5207922e3c5c30d903107e20fcc18b83b11d5a44a48fc81d5182622141cf8be911e218fc13f887f1071481678b861b20622c245378a2723ff0f841f883f323fd480e24385c4a4033ab489481d5181547fe3f989f91af644a46098be90c7e47a28fec4810b8947ee3528246838b071410d51f9862e44a41998867017622f409b51f790222f528fad0130b9147ce00680110b5547a64ca88c323d22fa28f8cc75225147be4ca88bd116e220c460863f23d333d40d68662a39f05dc32f50ab80c642ac8e791e9107a0c5c1d8817f0736245c47f91ed8666038c57f51e9a3ca2c6c8f4883b23d70c5c1d887810f1e0b1c5dd8bb707321b4448b891b11fe28547568a791036074c7958bb4a3d32c6c5698a4b152647a20e3c317141e282447f895518c60e6c1cc81c70e0a09fc03281db026e037419b51e99ab6479e18b83b11106222445e91e71e2e206c30f86211c6231ce894829318e623ea8f3c317141e282447f8c6323b60e6a8f2c317076230bc4fc8c69122a206c1cc883b0e02478e4088bb8a3c31c1413f51cf8c2e3c5c504883d0c7e190441d83b1062e318c1cc82c70736284c4cc8a0f11fe23bc68f91d1239e2acc539888317d222f409b80e5066e16dc0de91aca3bf039419b51cf91de474441e864110760b1c47f83171d5a231c894833303aa473a8eec6410c2e3c5c5078d67239a1fcc59251db862e231c19980dd026d476619b85b703aa46b28e8c5a501ba16da8e6c6171e2e283c4778d1f142626646b388ff062e0ec43f98ead118e44a41998aa715ce075406e91b4a157018c1f983ef07c247348e890ab1699475e61288f2a3ab190c2ee50ab96c60ddc58d85ad062e0ec457f80e3066623ec481890519b6285478b881b0c3e188438d90ab0ba2168449585b908b619f45da8697100a1b8c2fe50ab87620c5c19989031ade2d8c1bb8ad314962e648558bb5151a1cec5dd8c13118606c46f58b771be620263748808a1572d8c1bb8ad3149641344ab8b770dba37ac5dd81b10e6e42aa6a3c6431a8d474e3218db8a3a30ec430b8f17141e23fc8e89121862e448419951d18c2e3c5c5098999141e23fc47783f107e60c5c1d88cb11d5a231c894833303aa03748e7c0e3155e29bc8da51cda39a2c6c5928f1b8c2e3c6a8e6c3f107e647245498a4b15a62ef43f891cb862e0ec44fc89f718d235ec48a8f17103644a475688c7066614e40ea80dd0b6238c4440885d125622dc4748675026e09fc1cf51c98c2e3c5c5078d6711fe0c5c1d8833301c6471e3f98b08a36b08fc8bbc63f22ed08fe44491b517d1018e031823f101e2d028e2d0870cb9470e3348b3aa3832cf43bc8b38a37f2cec3ba8b3c9c3322245f4913d235a38642da846f08ce38c406d8858a37b11b426d51bb8da6366a8dcc88917d244f48db91ad1c3146de07080d9236b38c42318858a33f14244a78be8a31719b43358858a1ab18ec89f423f80c608fc4078bbea18f1e0c5dc498f874a0f8418b88fb120635ec6318cdb12420e6c1cc883b107a1044207817f058e15840a282ed11122fa444988c11c6222e44c781af026e191c07185a91d5e14d42dc4f5797761dd45dc423f862e018c11f919f164e2c2c7ab8b6f07c246727abd18b17ba038c5318aeb15560c5c7ab833311f6240c6318cdb218e077c0ea81db17924354320863f23662fa41f88399058e20ea8d9d13d1c4e46b62d185a510b1431e071831723162f747ab8333120635bc47d8c63120234ac5758aab218e0e6c1cc8d4f107a20ec0bf82c7174a18dc31f8be9117246b46f5812b170603e42fc85eca35b05fc0d38657026e169466751a781820432863c3db07de2d641bb8957100a469c5c1804d1bd6431c12751a78bf21b5c3748ba517a21ebc5ed4ca5920635bc66d8901128e3074071804d08da46546528dea9eaf038c1d191a703be2f247ab91ad2363353c5d251ad83be2f248d681d30b5a20042fc883b0ee246bc5e887790f062f6c4c38bd6a35f43a425e8c44a35b1b7436591a997b631dc5e84f5787b60fbc5ac837712ae10dc21c86e30dba1b2c172819d17062f6c5e88deb0b12)) (q (ReplayFast.packedGroup 6 0x14e4311898523e201aa005d0ab00c607140059237162948e600e897ca46f20f43878a7315660c5c1d886410c7e48dc5078a0911fe318c199839b073220ec05d914ea46f18ec58b863f0c8218dc3878a7314562acc18b83b11e2e206c309861b0caa46243f98b250bee3e9c80c85c50bd6034c22d849509ca0ccc5898901128e13528c4c31713f235ec48a8ead073220ec14e9188a46b02ec0734897803a2752005d231062e0ec438791532426283c50488ff18c632c47569129066629e41cd83991a9e20ec41e81d501760b1c3208137117622f444f8c5f01ce09fc3c1870512aa225c005922b15962b5c56d86cb2031484e4e6883c9f5324541cd49cd9e2e195c31d86370c260c5c1d89237139a029c5658fa7189a2abc06980f91f5204ba4e6cf170cae19041d8881b18e6186c3878317139a219c003803f007a22f409b8a6f073604bc78889168e1f0c5c1d8870ea2a70c5c1d8923922a6283c50488ff1ace318c6588ead22520ccc1cd83991a9e20ec41e81d501760b1c3208137117622f444f8c5f01ce09fc3828955112e002c909922aa2a73c5c3099153107a48d452f8cb5996a28ca91cc31707620d2c91c8a0f14123c4447f8c6319623ab4894833307360e646a7883b107a075405d82c70c8204dc45d88bd113e229c62f80e7021a09fc3828955112e002c91580a9014e04ba91ccf170c26454c41e8f170762195c91a92379b2e289a91ad10b139a48ce3f98aa68e1f40c45078a0911fe318c3875231950e2b1c51f831715f248b4917d22b107948b68188db3204d48ae31f8641062e0ec44e68a0f141223fc631833307360e6441d922981ae453a4e6c63f0c820ec478b881b0c3631cc609888517d2273441d831707621e2c163878107321cf448b88ff14f131ce18b8c72a3f32b1c51f8b930fe2442e18b83b113f231a46bd89151e2e40c41cd883d0c3619048fc41c5a156018c1f983ef07e20f840e28b15161e2c444748b2506ee255c40285f70bf62bbc58b910b1625489e50989990cbd446630d9118a21718ec5398ab3062e489c441808f17d222f446988f12216409c47f8fd4a21728ac5598317076248a45078a091f4623fc6318ead0666035c09b839f037a0a3c0f2827f182611ac37e910b20c548a65158ab307623c5c40d861b2452304a913c63b244e20e2914c7370e762c8c36e8b1ca44f1dfc3c68b230da22c7a819c811164104262f085db018a0422474ca7314562acc1f883f3062e0ec457787f313f228046348d7b122a35bc78b903110363ab4199861b053a035c8198c1310ce38c4442883917d222f447489cd10fe1dfc09b873d073e076413f41c5a15607140315225866e4884073522397ca206a910c0b90b5217728f4cc1323d22fa290fc6dd12ad48763978fe0a4371e0c5e7521981a61722908c1db066d48364618be9035a43362bf86629b7f15fc5f441c5838a125a6c1ca7f14f62a0c54b8377140d1c0e0698fa6838b0f841f783db038a02a405380ab157e2b1c55d8377100a17dc5578acb0c7642f44ca8f1111c204bc6df824c838b0f841f783db038a3c444708703024a00fc01e804114fe29ec0978377033a10f4172824c824b0ec418b88ff0666035c8138ead03aa44a465888e107e20fcc6c18a111412284c4e18c631332141c41c812523f238c41cf88e9241a2222092c83907c20fc41f783f3062e0ec430d91770cbe19740478be9024a421c46d88f92422458a283c3f107e60c5c1d8863f106e22345f4885d1826458c283872b0cea1c1a6c1c3b1062e23fc8138a79225232c41f883f31e2e206c30d8e31110a22244e6863f107221fc3bf873c8e0723fc1d8831706660f841f78703142626645378d830c3a053432f863b15f24334907c5f715f5360e3818a131332282463188ff22520c5c65883e107e20fbc1f98d8323d318fc8bb8cf50c3642b43314d83876223fc75681d5062e0ccc8948cb111c2220c047888d17d2228446288db11f221ec609916301ce06b430d80bf0cca255484385830cde0be4028920e8e070ec447f8ead03aa0c5c199912919620f841f883f31e2e40c440d861b23f238c4609886711d2230c45081ad01ce001c05f888912aa18fc381839f123226646c147038e0609fa0e2c917132a283c78b8613240a240447d8903183a34ac69f8d6f23d20714021803f007a2a1c096812f01a6195c7d385e11515071690b8f170c360ec440d90312066071290bc02d0056000409641c5907234fc1d8881b1e2e186c309903107e20fbc1f9887f23de33d46dc855f0efe198c8fd81c521b720445a941c590720f841f883ef07e60ec40e281db0e760a6490b90db0bc2048c12752178bee406440283772271071618b8e31110a220445b88d511f2273417c873d03be071486d85e10bb603f409185a7026e091442e81c1073d436e86d8b5e838b17dc2e2845b048e071434451fb90222e3a8f7c3f107e6220c5f488bd23f540ce1f883ef07e60c5c31f863b0cae220c5f48d97117a22a46098293073e04dc8d39032a3d329bc90289011a5623ec5078f170c360ec440d9031122e0f841f883f323de485c8f48839144e47ee78b861b0762206c81883f107e60c5c609887f03b60a4c39d8299073e04dc063800d001e24ac8fd8678a42f0fc41f9863f17d2289c609872d242b20445825205941e3c5c30d86130762) (q (ReplayFast.packedGroup 6 0x1fcc61888c680c7265403191f116112306843913680c7018c018802d0b763234659406394de0f841f8863f0c82222446081ad0cca421c5858af510922c1a005c00b00c62cca149c3b310360a4c1cc49d78f0243920acc3f307e22fa2031c00b00c605645979245166a275c8509113219649028a5ccf50abe1372850c6130c6e18ec32b8655166217dc62690191f4e17ac2e280f901a6125422d84e515e22cb409590a109a9275e0ac8b2f156e29dc5178b35161a2bc48a58a0f142628547d1890b133221cc9278d1d107a20e48898b2907e60fc41f090cb16560ddc92b8805166e17ec8bb865f0cba2cb45f4808f034e160c77589d718261e44928c73b13e5493e31b863b166217dc626880501f2491c5958377165243f618e90fca48f0f848c6514b82b22cbc55b8a77145e207440c8d2d07660ed4595914b1a3a20f441c911316520fcc1f89257249e2a446098b3d17d21b446dc8b38a29734b45958b350c76452c5988bf90bee32bc594524580162cfc0318159165e2adc53b8a2f166a2bc43f989f91402359c6348999248a20f47ea83f307e2495430d9251248d495641e83f107e6207440c865d22ee0ecc925c5331829491658687f313fe34ac4fc891518d22adc53b8a2f0c6e190431f863b1662491430d861d249220ec9258be91172304c1d9881b0526494e1cc839d064a04da924cab714ee28bc1f89247a4922fa2922c63b166218fc3208637161a1fcc4ff8d2b13f231a455b8a77145e207440c83b3076a491c41d924524970b043c782cb16720934483804d1659491e31f8641156e29dc5179246a493304c8d3c3b310361cb49204c07841e301a0acc1591665465e1d9881c854309dc150514b903a20641d983b5232d45266af89952495056659a8617156e29dc5178b0d24922cfc8a591a7141e28546348fa311de3c444858f7910e6353c41d883d1ab62cc43208af1231a2cac0ac8b29063a0d5c7308dc5205a03ec10385f917d222348d6885d165a117c2da4159966a2cc432086370c2e2adc53b8b0d0696494c44688a724ae2cdc92a81592291495e4ab86dd0d9647028a4cb350c82185c5869197229146361d59048a2932adc53b8a2f06ee494c5f4918d18262cdc82691491659494e1bb878f0f022ce48678b3ca49b0c746e251a7966a2c349248b3f2296469c41e51b79572006c00f801d1341469e59a8b0d24922cfc30b881d076a0ecc40c914b1076465e59a863f0c822adc53b8a2f249a49128a5c617156e29dc58683db07e60fbc1f883e116522cac1bb9253141e28445098a151f4623bc78888e11eaa26645789177111a222464f8959234e197c41c865d033a10e421e83a305ca46dc8cb8b372296255a8cbc06903ba1cec8ca82a10b1a09dc3bc9196a36f185c32f81a70cba29dc55b917717d228bc8438c13167a446459686e92225469e53b83f107e62adc44688a707c22cac1f78b290c2e18dc31d88371662495c8db8159876a03840d38159234e04aa92bc3770c2e495459b904d12ae2cb436e8b3d0b120bbc3dc525583ba1cec8ca8b2d0bf217ac25b8c53167146de53b8ab717d2185c5178c13249e463459b89570dba45a459e518d97d2304c444918d08de03648db918b03ae1a2a929c3e116560fbc59483f107e6185c55b8a77145e207440c83b3076a493c6098be90c7e494641c87892481493e39c8735166e487c59e5249966a185c55b8a77145e1fcc4fc8a0118d2266440e88191a5a45dc1d983b5249220ec41e8641249e4934064c7f3140226644ff8d2b13f224ec30b8be91112023c8dc8c1311ea275c00680110e6a1cac299853705f21e4433285bb226a0322927c7f313f228044cc861718d220648bb881d07660ed46969249107a190441d8ab714ee28bc925924d8f164902925d177111247a44608533226d492655b8a77145e0fcc923c3f1248b2fa4609872b2483204459d522f823e197a092c617170d002e0058b1900162e9c0058063024a2b3c5478a470e1e48bc57e4125a4820fcc1f783f107c231d43f68125120224144a38a15152a3c5c8188539148e2a3c5678b4b16c20ddc57e88050bee3c945cb804d1ac6304c91e4125a482049463a5243a17a45dc32f909b9112053484d41258b5a2a3c5679205024a2bf263acbb11c1a2b3c5478a4718ea357c9035241862e0ec49208a47151e2b3c5c386171e2e28246318399107620f46ad82c70c82479a920cb87062e0ec430b8f17141e23fc6588ead118e44a419981d501ba185c78b8a131332283c47783f107e62a3c56791b4a39b2e1c1f883f3239905ee0bd80c1026d48fe22d84dea47b2fa491dc57f093a137286bc18102ee04ba855c57f093a135a653c1850c722fa2005d0ab00c6002c58d90d718e72b4c5258a93062e0ec40e28bbd18e6283c50488ff18c60ccc1cd883b107a356c0a380bb23d605fc6534c73862e0ec478b881b0a7231cc311814b02aa0e6c199923791fe245a86bc3e116c60fbc5a683f107e62e245698a4b15260c5c0e28bbd06ee255c40285f70bf62bfc5cc8b77009a365450788ff1ef244a453c9027176a435c36586dd0c862edc5dd8be90942304c2c284dc9b2b0c5c1d88f17103614e46b1862302a205548138d950261188e31188671305358e0ed91290532358c12741c59c1a0ec45698a4b062e3c5c40d81c502aa261663a8332838b) (ReplayFast.packedGroup 6 0x172c22984e5091a2e0c365804d0b1213741b28bd11282080c62b86b098eb17dc7d385c5204a03cc229861100f620442b68520985f30bc4078b6e985f212c4238bdb1c36455a24bc377108e2d620e2c7450d2d018e0e28063177a2c941d88317185e125c5c986171e2e28246318399107631d441e4c2f977a2c948a98bb091d321640ac41c580c623a45498a4b15a62c6c5d381c5171230bc8f283f307e2472a0e2c5ad038931d616391dc91d3018c63a8a7314562acc474883d1ab619043f8870f076227e46348f171036186c8c44c7580c63c6c63a91f9092f47348e4849698eb018c8a98c750fe2291c567910aa2a716b424b870f0b5a125c8a94c718d9231c28b0cbd50cd22f1a8adc3e1229f0e9482450dd8fe22f72850c5891dd60544331406380c64262390c5850e421ec244ac04d1bd604bc06b810c816f137444a915e80c7002c05b883d07c2018c5ee8b6d10922f6470d90dc80c7453c585914f016e018c5d98b270fe627e46bd8d31140226644ff89471a5647c468e8b59107a0f841f883f3062e35ec6bb8839164e298c5758aab0b5a20445eb916521422f248b0915aa4bb013426d419383260342850c78921414596069833503a6077c8b28bc8835b06b492dc883118947fe33185310cbd476e026914aa34708bc36351a181f204b28a7c0b7101e20f41f0800b229a453a8c2c22906c9453e5b08849175d453670d90a2a04b057406680f29bd320f41f083f107e60c5c1d7902524860cca05bc0b71bd22f7279cc317074a41241cd8627922a248205bc0630b5a189c05b8bb28c4f444c86587f313f235ec6988cb313fe251c31d863f0c8218dc03185ad001647c4313883b101e42445478acf229a2d844248baf0ef21e048438bab111a241c6408b7513030134451c4dd112a137a313d1f10fe627e46bd8d31196627fc7aa863b0c7e19042d6800b07de0f8441b8627101e2a3c5b081591092304c5d791690e42428a313c7f3140235bc054805d014e3ce4098812f0c4e035c4c088a3021944de021803d218a2a0a889c80f1631438e5ba89071755409618b9024a1972bf44078b0a9e7302b40548f38a143077c871406380c642665df9089901e2e9a618c6cd1b35232618b833307360e6406e817f229d0cb60ac925b0a62304a031c00b00c60cb458c8c31170e42245d886190c2a2322618cb87107a30c430c8615148e2a3c5678bb10fe2359c8ff4c3197621fc489b8a01133242f2196c6410c7e291c5478acf16322ecc5c38bb1065a47c43f890a1219628041f883e102b226644418b61227a231442481ad175e421c33240638016018c8d1883d10720fcc1f883e121322c9c5598a2b14e62c9458a8b1110922c8c3bf8be9117244f43f98c31075a0c5c3f98ead23b627e41478915073d426684c9113107a0f8430c8615230a2326071883d07e20fcc41c83170fe647c44fc8a01127635ec4cc8cb3066a42f40ef81d5234222140458db90f1239e44645099a1322be2812c3af2049426641e83e10c32461441e83e107e20fcc8f887f113f228046bd8999196642f45379098a347468c4078b26a4af44f45f451a3a346495c889525b906e05643d892598a72304a92bc65701c6495c0538d7315cd495e196917ea347468c88951c791d609fa8e2c49509b9468e8bf8aaf0c7e47c43f889f91af632cc89e91a314de432a8d1c15922fb203c555432d8c7e19048d083f10659432e3f889f91af632cc8d190ca80c70c5c005806322fa20f41f983f107c247145938ab3145629cc5928b1516221fcc071884913f228045918d7b1332231c199865d075a421a8e2c83d07c20fc41f99089172a28fc5638a8717262d743f991f1109227e45008b911af6266469891c4a11320f41f083f107e620e418b80e3248a471c5ee8a5f154e2db44248bd90efe056445c9089075a076c8948ccf11f616948d68c6304ee0e7c0328136a1132a9c52f80e3248a42244ca88ef11fe46cc927c1d50669471e07192450fe64684500899922ed45f618b86410c7e471c5938ab3145629cc5928b150fe6038c4fc89ff127635ec7aa85bb118e0ccc19a845b074a0eb40e98b1110922c8c927883b0eea45f45908b1d0e9a1a72927c63f0c820fc441b81591112421c60988f50a6e0bd43db51c7a38e444a698c317075e34c28e3c0e3248a471c41d832d17ba46745b68849249e2f628cec3172339493e0719245065a1dd48fb467991d622e418b81df03aa09fc8d691b3074225a409b892b001e19e2196c0e30c7e190418b87f3234227e40448d7b065a0cd2922c0ad0152029c33281311e2226528e3c3f10c7e19048d0917ea36b0c5c49d8d7b23a244a419a81d52369468607183170fe647c44fc8a01127635ec6b78cb3066a07548dc803f007a04b2031c06315dd464e5918e1b2065018e0058063107a0f848c98b9516ba21244089114a327464c5738ef79dee42f28c9c83d07c244dc8c2cbdd16da21245ec8e1b23ed44de41e83e107e20fcc8f890a10fe227e45008d7b133232cc84c865f0cba2aac53f81ad1092230c55185871825018e0319113901e2e52031c00b00c620ec89b80ad01522b9c79ccef70cc9018e0319113015a02a479c5137a26e42848bfc80f17b944de31f8641062e2c245138a6f230a432c1d2917ea19746848c94063a226432c03151139ace471a865cb092143)))) (q (q (ReplayFast.packedGroup 6 0x317e016802f066d1ede39a87b08a0f289c32a861d0c362abc41b863f02b2437c3db914a88bb190442583b1062e48b422e8507139a283c50488ff18c60ccc62e912907360e6406b81d5026e22f462f883b0f021dd413f4507951a0c5c916840507620fbc6cb8f17141e284450488ff1ef23d544e18c6319620ccc62e912901ae07542838043007a43146c14507906e0fc432091030a0e454e05587b89b2f20dc1f78317245a18ec31f86370762184c30d86570caa365c912922914f6454c545522982b2437c8e687b785de1cdc4808f550f6d489655d91531595487663a85eaa157035c0ea850698eb31347d380cb18e9117618b922d0c7618fc31b8aa314b62b8c5728a5d174248ac2fb85eb189a0fbc0ac849516aa0ddc089880718ea184c314862d1e2e03cc03f8a0f0b960a2c7bc845b09ca304c5bf858309a9017e031849700be002c22e8afc8cc302b40548660952b3c5c8188a950c361cdc5238acf21bd11764258baf0b5a20f441c8e1b0efe2a3c8558f1111fe485c22e511b9e2e3c3432e445d959e446a02fc0630016125c22e805ea40f204456f5103815a421a02fca6f1a3a45b441e83f107e620e44258405160e386c3bf877900be483c8818a0f1412284c47f8c6313322abc1f883f30762056447592070c3a197c0328317029a051419b839f03aa09fa903c1ad0cbe452e309861b0b92289c06991651825440e907880707623c5c818881b0c361cdc3978a27222e1b2c580405f880a34748b6884b160e20f470d88390efe1de48a58d4911fe3e8c3b883f107e6017c3fc8aaf1606220c45486bd14eb1254084405f94ea16b41d88807244a0564903893100be019c30e903114262664775910316f2077c90e522595b61b2c56b90bd0e5e282c4c9520787620c5c0ac889d0b5a481c0ef9224a40f481c4088bc2a40f201c36591f190222f2a8a5c8390efe20f41f883f307622654507903110361ea485e81ad0cc5451e52786cb14a529d61f883f30b5a0ec418b84cb0bf6286c5298adb02b2222450289311782077c3978a75141e28247d188ff18c63f84343833700d2019c336916294eb0ec478b90311036186c39d8e3088bb018c005884b092e347441c8a7508ba2a8c53d8a8b151a1de41bb85f7152e344454d445d80c6125c005884b14ea1174889c81120cd117641c845d0ef21dfc70d8a8d107a16b41bb90ab1e2223fc90b911b15b62b2c6898ad688bb20e468e883d062e48b41d88a5b15c62d541bb911316fe01348f788ff1ef23174199914b03aa035c0ac8859239a11748a34a759072347441e85ad14ea2d545198abb14f6386c3bf911b11fe42aa53ac839107a0c5c9168377222629d4021803f154617844bd91c5928e44da53ac317245a20f441c91130ee216b453a8a8d1c361dfc3bc90ab1e2223fc7bc9217223602b40538adb15862b5c8e290e8a23731740ea912907620c5c19983f107e648b40ac9087239a458c30d911b123142ae1f883f3062e48b41d88995141e42f478b881b1112481430d8737120638c46b7921694eb0c5c916883d1072444c3b883db0762296c5718b7f009a47c490388ff1ef2352453a8c5d14f20ccc5e681d303aa2f1406b90e90d36125422d85db2156169c474520795c6296c8f751f195c6296c41e83db107247bc47f8a7514f22f343658bc4a3df245c5079207120223ec6958947229647ba889c5fb143628148f88aa3222547c654687791781444e1d8831714b62b8c5e68bc51b723e440ac87390e76304a24bc497185f444c593449780c6002c61791f1172a125c5b783e12423467458551b58b42176a532c5890cf31de43d8449794ca2c2c31d8ba50c7e19044258bdb14c62bac555849710761dc43c087750ef22fa44498bd1127e358c5c185891e72250c6bd89150cf13ce602691b49ac71b5c6cd449781c618ec5d2863f0c8218dc4258bdb14c62bac555831707de0fc441b8159092e358c5c185891e71358e82685f9179217ac0ef8495096e0cd45e88901184a36aa532c84b17b6298c5758aab107a347441c83db16b2125c3b8877917a229945c18d63161529965768a650dae1af435f84b1096a08b411789e923f3218c0878366a3e30c5c4238845101e2ebc5b083e1074a0bcc2078923124223fc48a83331d5a44a41cd883d1076356c0a381d502fe1e043ba8a8f159e458c5f451e5889e12a28eec5890f7146d68af84dd08be12aa33cc0e3062e231c894867906693ce68ee858901c626544ef87b905de44f433281a7236a304c4a18f389ac7162402688390efe05646b191dd91fe3de48e68f3988d2457a6b1c589132a277c775913d05de358c3dd4bf38bf22fca617cc2f1e722eca8e6cd312252304a79ccafd00163ce403151cb834230528e4c5670b353ce6422884723920c5c41e883b1ab619045478acf16c22ebc1d2915b1e721e04491888311fe22f4698833301ae04da8e4c847212930be031800b185e203c585883d0c82356c41d8aeb15560c5c8c48bdb10962dbc1d2915b1e72248c49088ff122a34c41999229073146263ba9156a2cb0c5c1d69210985f002c6178062a21717ec9014c2f87c230bc57a8847161530be1f083ef07b630bc31b863b106e442c5b78fdb16be18ac8a9c5f7189a17ac0898c74a217212c423849717b62d645d285f7189a17ac4038113092a31d4314862d01e6) (ReplayFast.packedGroup 6 0x3c663668db09dfb304c0d182e717d137a637184870d3536ce0d580e69b2b12842f04c758cba05e43324c7383a645ea54ac80f2121225624c8a9489b306a40aa865e865b121c0d741c781a617320d7c5f50b89018e31585c880bf0c5c005806300be2a4c5258ad31636071c5df83b1065a212c5b183e109b22e2441e8d5b107647ac44a8c73141e282450a88ff18c621cc463839b082205fc92d81ae98e7292c56983b11526206c38d898f142e31745da81d3220d13661f084d8865b017c5dd832d118320ec3ba88c0912b0ec418b8e1511f6318c1cd817f23cd15f62be881a89b316b4639449791fe0cca196c00b00c6017c0e38851080a2eec5df8b1b07de2d341bb832d1712125c57f83ef07e60ec45698a4b15260c5c70a8a8d120624145da8d6f142a3c5c40d861f0c421cdc440886721be229c462864303622e64826889516ed125e02f8b8900c6002c0e38bbf07622b4c5258a93062e47b41d88905142a20e478b881b0efe187c310873721bd0cb6005806300be071c42883ef169a0ddc5dd8bbf1636125c1968f17141e284447f8f791eaa2bfc41b83b115a6292c5498317204e2a341999129176a034c5038b77009a136486f85850f6d1366321855d0aae2e6426c85f71df90cb61968afe8afb1c7c8f1432d951a2ed45038b77009a20dc2d68ad314962a4c18b8d95141e284447f8f55204e44a4311832d0afa14e43d8449780c6002c02f81c710a20fbc5a683771776125c5df4c5f8e3e23065dc870f90222e9a24bc3ef169a0f6c57f8b1b10721de45db8a1b16ee1dc40268a8d176a42ec87486bf100e125411685f722662e6422d84db128234fc22ecdb706cd071e58d8ad315260c5c423884516c62eec1f083a51f9e248c49088ff122a44a4756839b073220f46ad883b03aa05fc1638be90eea471a02fc4970762017c0e38b150c2e3c5c50788ff2241071e02f849700c6002c0e38b1908ba2c8c4258b11107a353c31b8b1715de17dc2f5918d18ea24843098f1888bb2c6441d8775206509de6348908838f017c031800b07c22c444258b2307de2c3c1bb83f107e629cc5168ab51566125c0e386370c7e18ec41b8b1911122c5c47a85f70bd631344038c750226184c314862d1e2e01fc0798a110516172c7aa82f509ca1ee42c48b12838f464c58c405f892e018c005805f04ee0ec422e883d0c8218fc91886171e2e20ec5378aaf062e28246318399058e0e6c50788ff18be023c4418be911e222f40e385a5235a04dc0ea91de8cc31a6434e86e3091511761d88317107a37a422e45079b663c5a22ec70f062e48b451f8a87245509de1d8831707c209dc5ae86171e2e283c47f84499c2a2bd213bc84b08ba141c3308af9155e29bc583831707623c5c50788ff18be282463188ef0c7e0fc41f98159111a22e485580dd01ca04dc1cf88c104ee46b442e8955089216d2460c3171e2e0ec41f980e50c7e0fc444188c5141e23fc62f8a1313320f8446050ab98be4762283c3b1062e1c3c2838a871bd3185c0718d179e2e27366d983328e1f2b1c30b80e32489141e18b922d0762141c78b8a0f1422282447f89c318c6317c62e8333225242aa283c317245a20dc31f861b0c2e195451f922917211176283845c8cc3185c57c445d88ba284c4cc8661141e23fc8948a6f0e1d198656386170cc11c3e1d8831711fe0ccc62f8de910720f841f883f32486186c30b90df0efe2e4222ec3b11e2e40c422e450787e20fcc1d88317245a141c5078a0911fe318c62e8333225220e40ea80e3158e2a1c5c88e1b0efe458c0ac4507862e48b41d88f1708bb206c30d8617147e2b1c5438b910e6e351486f405f892e0ec440a8063062e002c2d6805f10a2117431b86410c76141c4e6870f2426283c50488ff18c60ccc87f839a939b484c18b922d0762283c50a88ff10e6317c8c68abf14fe48aa283c3e114722b045b08b5f0bee17ac63a86130c5a3c5c50788ff14f231745b281d30dba311a22ec45d107a0f8457a445d907a0f845b0845d10720f8453f8abf146e0c5c91685ad0762141c40385f70bf62d7c5ad89cd141e284c47f8d4913320ccc894911901ae437c900855f152b169c2ed49cd809a0f8453f8abf146e273447f91ee939b3c5c30d804d07e20fcc90291cd1ef248f2283c3e114fe2afc51b83b1062e1b4489c8b671f221cec3c6873921bd11761f08ac114720ec418b87fd0ff611741998c5d14f2034c0e98b650b9218b4623445d90720f8453f8abf146e0fc41f98905142a21fc4088b6880bf018c24b800b1096017c22e8baf15fa2b3c5478a470c7e190418b922d245620dc54a8159141e284447f8f55239a44a439a916888bb18ec320884b07620c5c22e8507160e43144e6870f141e282447f890b18c60ccc1ab839b0176042c68b817aa18b18fc320840507620c5c8b68aaf14de431478b8a0f141223fc631839b073220ec3c08775011e220c47888bd228e04dc032814704fe075419b5147801a02ec8b2827ea18b18ec9078a6f155e18fc32086130c3618742e480d310760ec418b87810ef22fa440390c51036283c50988ff1332317c8b291e8a18b1cdc39791471825360e6348dc48a0f18ec90783ef106e45b45838a6f0a0e3c5c5088f551b061c7c90a4d9790222e7a6c1c63b0c6e1ec42c4920f15f62bdc2f58a1b209a12545818f951601)) (q (ReplayFast.packedGroup 6 0x1a443498550a57f120c0d752bd803a007c02348e98932127447452bb8f261afa95cca0f1e2d4ade3f88bc6a56b20447ba8610a56717bc2b98dc6a563385457e52af88b61712956c4891e7d482605680a724114aae22d81c6a55348c457552a7860e1f7a952c2f9048d4a8e9178b94a5430a3c1cc498581c62612147c1bd051e09fa938d27114214a7e0df81e4a53b16847ac85dca53700fc01e8a6f01c604b294ccb6910222d8294bc0cb01e54a4648b9290992300b40158c911962482c5135295899a16e2949c72f0f614a461cc870110754a3e3098f169b3b1fc42d08d9ca51b246c50a528b9ace43c2944ce15160d4a1e66d895ea50b168458a528398ee2eaa940c4e508a6123293fcbe924fb462c495527b901e2d2a93ccf1316dd323664685b8a4ef34745a752759072386c3bc8bcaa4e70e3441d48f3983a23ca938cf550f6149be01e8041152e49b60ef824aa4d7038c6f55153815a454a693c3f123cd1d863b08d26a4d311b472e5267a332077c56b526588d21352931c74d006e00e434e5261901a2b8292fc9dd0f61496e4078ba89493203c5245249901e2e5a922c043007e177a921c80f151d48f63ba883aa463203c567522f901e2e1a916c24f04960af417c522b8cde24b2914c06b12b948962378731218548765ed880f175d46268c4883a918b23140d85215942e2ea2909c80f16c148065eb91ef90222eca05bc2e50869002e005805f166a43fc06480b710962cac90086370c762ccc59892131a5a47bc50a52138c26185c59792058bee4872900c84b23f33c4c59551ef90e6491c57851df8d521f942ed51a78da2201a05bc0c921fe205402f8b35161a002c4288b3d016e18dc31d8b331662469c59691df23d720ec3ba9240a3cf1e0441d51df8b1218ec598863f0c8218dc55b8a77145e0fc441b888915e201348ec8a0f14223de47aa915f09ba1ec422d84950e361cbc2f58b370ff21a5a8ecd17b238e38c48e5c61b0e6a20628e3c61d23730ed440e51a78bf217ac2f684b7096612bc59c877910760f6c1f78b2906ee045408991b7230a268205bc0b71079458e59e87750213042459d4a918b123bac88c86630c3a472a084c811166502de41c805f07e20fcc5868b3521fe0324005881510a22cf48b18589156e29dc3bc877f112624fc0848af1009a2a4405b8a0e952345ec1f88a77156e0fcc3bf8889145e46e47bc919682131dfc2c48ab714ee28bc0848a1114263d544cc90a12232437c39b82ef0f7504261f883f314ee2adc3bf888d114e22243bc8b390ee20fbc517917b232e3de46a491b9021212548748a910c36469a8dcd17b0ef22ce43bf87710b122adc53b8a2f009a457c26e849521d22cdc548846b234f187486f5197932a3f5488c8e30a2f70ecc8b2c7371035458e5969163107925e66a488ef12f244fa8b1c3db07de2ca41bb8839157228c43b8877916721b5c35f86bd045a08bc25884b523f20122869c8ef1a922664757922f227d0a067868818819343fc40a805f156e29dc5178b35161a002c59f884f109a10143d390d322f618dc320863f0c762cc40648b2d0fde27e44ff89f718d224546958947180620ec1408b29063a0d5c730902d052603e41038be9111223d48cb85f3092a2bc4467804d20fa03ec26d81e708c22162140c7ef13fe251c69589f918d218fc3208405156e29dc14087830f1e2fa4444896311ea465c578804d20fa093435384db09ba14bc32a881d10320ecc341873c85030d2c2028ab714ee2bc4026828105820b2c12642819112223447a8c9f232e4492064cb3f156e29dc5178b35161a458c4fc89f7127631a448a8c0310760324594831d1cc240b4149820f040e2bc459c91b9120e2cba064c771080a2adc53b8a2f161a459459c87830f1e2cec1408b2f0c2e207440c83b3076a03248a442818bea17ac2f684af0966044c08a89a1236e08a418083f905020b8a8bdc83d21a71e9c2028b3f156e29dc5178b35161a0fcc1f783f11652434c31b863f0c7620dc0ac8889111a2cc446788f5193e458c4fc89ff13ee280449d8c691a5630946b78af122f62cb4026919720fa449412690bb234e199c0f383b3053a206a8d3c04d0d52125424d85f3226a03e4192812d017e24aa8cbc2f90532464e1d9881aa2f72c3455b8a77145e459459c90bb22f62cbc30b9197237145ee2fa85eb092a1aa4333866f166e2cec36f87451b61459655c86d3096e37dc75185f302262682869c3f107e6101459f8ab714ee28bc59a8b0d21a61fbc4fc8a011ace31a44cc8fd522322ccc8b291a723d145963f78a011332359c7ea89f918d22ccc88c883913fe251c1f991db2491434e58690d31071458e3fa8b3ea1a72cb42028b3f166a434c578514b849a092c14a82f8a1a71fc4500899913f231a46b38ab714ee28bc7ea92550c36185c59790d30f1a437c1d9881b0e361cec59b91478dbe36c2869ca2f156e1fc4500899914ee359c7ea89f918d2495430d89f71a7e27fc695877107e21e9c59c86d3229636142af91471b361afc59882030bc2048c125829521a5452e1f883f31126437c4ec83b30f221cb440d51478ee236142af8d9b0d7e2cc410185e10246093205bcf79016d44e60d58414a243083c73050ff80be3f3e7e78b40a18b075c8dc50bb8ce6082435550ab88aa14fc246503387c241227e7c80f1665) (q (ReplayFast.packedGroup 6 0x9a44be824126e204c2925c019002e005465389d5146a0b0c51c87f3140621cc500899913f235ec63481ab062a0eec81383312092216c1f183e526ca06ac5118a1d00523b6441186650aae492a653ca35062a0b0c51c8019002e0054526938513d2455465389eea2ab0eec07186172705329e51a82c3147245541f283e3002a005c00c938513d20eec5268faf270e17ec5228a3d194e283c9b28e168c7318e48664ca782060c545118a1d005223fc4858d49258a0cc41ac92c9037621646538be9093a42028aac2c31472005400b8019270a27a41dd8a4d035628d418a9155082227bc49193871216306c5225385802a006400b938513e24e24526938714820b0c8ce8a38a7130b0c51c83dd14694e1e2fb8faea70b293400c8017002a292451a8103058628e40d58315144600a407185a1025622b4455893b1af6300c69f8e2906660d5c965913f0bbe185430c83b725ad1d0607187411c514e0e19988ff2703283c70b4ca581c632929bfc12d1cda0d629bec20f0942406a710c19d05ca3882404c84b10114dee4e6881aa6f31bac99753778eea310a9bac2310d8d417e5288019002e005452c872520bd4dce3c488888b1733d42c5537181c629229b7c3f706ae060c41e536d8e72430c9b5c535103145961e09164a6d30fdc07f8356a6cf11ac29884d49d931fcc76485dea6cb4cf45265363807200dc370869e89a704c4269858ca677259c988c039006a4cea524c9ef007200d400c8017002a4c42161c017002a00641618a4913d14d4630f8818858728d41f7831d1446287400c8017002a293416189a107624cf478b8bf9141e282447f890b18c640ac6ad839b07320b1c5f488b906660d5c0a3817a858728d41f7831d1446287401a8019002e00a400a803726a20d1c4ea83a30fe627e44fb8c69122a300c40e91c705260e648158d5b06aa186c71882c311114d861a28419068d4d7e2228508a6bb24441ac51cf8c7a473a9adc1070bb94d6630989d0a6a300d401b9350a6af0e8c81a4d35841e34d43f85355806a00dc9a9c3c9068d4d461be834499f71dcc3378cfaa69f0b54186534d87e640a2649c77f19254d2e29785311d754d260ab81531d5d34663bf8d18a68f190c6a25345876240d29a1c22307f20daa9a0c1e1076e0cc299fc3f5205a20ea99ec019002e0054309861713a227ba99dc62b0b994ce66ad8cac8cfb31a433e8818a66f1e4c8dd467d927624b433e85b4a66b069c3325333903227a2998c7f313a94cbe019803726554cb60ef8ea69193356c4645311a6221732995c30904e54ca664d8926a64f1af4992c6c30f2e08c279dc667041e3984484890d1aee34ac4a38c250d0a093426f86ab0e360b942bd8f3aa637013423689231ef2137a912c1df14462874014922526363152991c66b0cda3032652c1df194a0cd2990c26f04e60b441874c8d83be11b462a83350fca3232768c019002e005436886eb13363b444be531f85e6091a98ed2e912f94c5698a8026a63719ac3368c0aa6333d5449a520ba4160cd298bc2f314194c56003899a9d6f16840718eb71d894c4e0d5896b1c514c463158966a61f1abc986c10122694c2e237846718154c264958a08982f16847628c171c4d4c1e3378f6ea60b203c4b353038c763f62980c73b077a208a74fc1e11d3d1d463a8874f00fd4bfe1d18346a5fb177c97dcf6d0d5d143628684dca5f31ba428152f7894612945f652f5879e0f4403f52f392221faa978ca0f10354bbe31c9080a1730eac85c52ed8f6232643f852eb83ea1a62974c3bb03be4b7a973c6690eea1a1476092e59aee2772971c3bf034a105a970c5310c454b7e7d188ff25bb1a1c96cc7e706613e56294847091e723cc3424f6183ea1d443a78341068a05a403f4c0995aa007400d89e29363076460447859076080c7b0440787821cec40d43298cda0c6449640078e5e199c3bc883b107206144d883290d5231b47ca89b313723ba401885351aee31a46b789df18a6206c8a987b10f66055c14d8885110201ac7188cf50caa101c47c889f12ba222417a858b000e00fc01e8efb08da03a41a6c12d14dd0ca63bc883b13620f6c41c86670e5e010c3c2855d25b2277c4ee8fa31dd2359c6348c530d0a36d46d188191036110c101853502ae0a6c96b834d1272129c2e98328869b14d410181bb1ace0f6c498885908e21694194c7ef12aa2b9c1a6832915762adc96dc37306c94b5e02192d6a5b31de441c855d0f0a010c41d89b1030a199c39791530f6222244498959127e4b643428c1d1422206429886550b154b662ae84430a5e129c31d858a8f0b1de441c84a1092a1de431b878522a62b2c4ef8fa31ace3dfc56387ef15ce4b562fb85ea8f0b1de439792d90f621e1496a52d980861de4333872f13be27747d18c6918a61a146da8819103620ec14d846b02ae26c496bcc1325994b5602187790cce1cbc3d887b30b0a13343428c1d142220ec40c881b13624b34969c157052e304a4d8c7790e5e0b2415f8da313621eca968cc0312560d5c1aa867101f603fc61152cf831e045a966c55d030a2fa2965c35705920d62964c5a70932177a963c22706f209ba962c0d706360cca961c3bb11fe3e8c19c833101be035c3f383190d0e1a2439c873b08c2302a90fc84b243d34ce2e485cb02da34ca627d083189d303e3378c0ea583) (ReplayFast.packedGroup 6 0x96e03981b50032005400b899f26aa2684120836706ca046412d89ef0bea3eba12dc3170016261412d8f1c93a33b4c00b801500324d544d0824107f60d9c07c8115148a274486a8a409da33dfc768807714a228f4520846d0032005c00a89d527221fdc4fc8d7700ee006400b8015278a417a912c439086a1f544264f7f8032005c00a8ed113aa1fdc4fc8c69002e005400c864f1342274600c8017002a259c98889d1251e27a2768d3c9147a3b4c00c8017002a193c4d08ed113de017c00c8017002a4f2a768ca4d00ee294400b80150032193c4d0846d1efe25f49f18ed1135a336c9e085b49da301dc528846d0032005c00a8ed127b2430c01380e501ba1ccc9124f7f80ee29442368a4d002e005400c93bd26f2266c01386671efe01dc528846d002e005400c864f134226b466d899f01c616ec9e0c61727213dfe7bf93c0a7b3077c64687e718a94f2676993d914c2321c9e453e380ee294400b80150032193c4d087e9194a28a29e4c015002e006476993c313d2193c4d0807714a24f244be8a8d004d4f860c4843ca793006400b8015277a4de44cd80272792200a9ecced300ee294412080330032005c00a80370fee27fc61293b9145a4cbe1378227265e080c4cd8da3004d4ee601a803727720c9c9ec53df84060d949eec3db27b71e0c41d53d984761fb406453d78af60b943ee53d588c219ac34453d3943a00a418d83191819369607c8da4a79b0fa496b53599af624ec5118a1d005216e42dd87e9227614e43518e309da73b4c526531da77a4c7299dc61726753b4e00a801700324e4400b80150032193c4d08ed3148228e430b8e17141e23bc4cf933ba2aa1fa47134ed39472006400b80150c9e26849e69387148a267c7698a4d035618ec99d884513d24d9432f8f0d1c2d4cee00c8017002a28e49e68ed326762142986c0f91a053b4e00c8015002e267c9c38a450c9e268403b8a51100a200c2fd8a4d147a06ac31d8ed3004e1624331899318d22fdc9ca4ed3a70e2914526863b035601dc5288a23143a006400b8029002a1bac368897d1336077c02693590cbe265478888e11ef23b4c097824b1d0648ec062930c9da701dc5288019002e00544708d491c3e29549de86d112fa3b4c01353d187d630529e6c019002a005c4ea80150032005c32787f7272a005c00a8019134228e44b383bb00ee294400c8017002a27e463493cca79f4c444f483bb279b392c40889c8a7974ef49bc899b004e005c00a8019272a01dc0038a50a79301dc5288019002e0054423800713d14f1e30b8ebaa78b20444b353c3908e200a9e0c9e90d0a1c749dfc80d13914ef61208033006e4b1e36c92c6a77716842ef53b9868a28c29dbc17702f220f29dac2d3061d4cce16e82329f7706ac071812a80ef01dc53093331f764ec6372800aa6c70b7c1195333848200d401b83730689498e179840f2043206c415cc69124101de01c80370d3a20ac01a8077105a25c61a3800a80ef006400b801513d201dc01c80370d3a1c6c81a407792e2295401b80390d36006400b80150d921a7401a83a3068e268403b89c924c60ec44f44077802e005400c807500ee1bf4982876a94b3080c1b64971807200dc8108019002e0054415897d0fe227fc7aa89f918d225c451c9333004e0bcc52c87b30ee62724931881b13d129664b88a390032005c00a882b12fa4ccc01382f3006a00dc1d1834713420eec3f889e913fe498c7aa8a58a66725c451c8019002e005401c8035006e1a7438d875713d21fc44fc8c6910362fd41d18347146125c6415800b048200d401b836f068920ae3f789f918d220ac4b852958c262062415c019002a005c01c803713a2184c34e871b10564cca4b8c019002a005c4b8899b26c627b49d889a1276a009c3f789ff1eaa3eec3738a41147a30944fc893b007200dc4cf80e325294ed612083750dc24cba94ac779204209041ba8033006e4ed413482030d564bb435887e525294ed617293b38ef21eca52cca590ee61eca9d8c241006a00dc9d7c37106894d8e00c8015002e00d401b936307460d1c1d289a0a75b0b2441d5363807200dc8109362a7530b249d453ab838606ec19853a9857a103a9b1c7f313fe30947aa89f9137e35ec00c8015002e25c44cd823b04820d2c5118033005200dc9b18027206a27a49318a590ee619bc97687b30e0e1c2435582e505d60bc40e08203042e09a464f852706e222044cf8d31134125c601c803712e14d8e00c8017002a4d8c3ab903513d14e86364869aa5ff0c842d2892c946b15542c742c3946200d401b92fe8483006400a801727220b0c51c8a3507ce006400a8017048228c401a8037133e0d1c1d193a114994e9e31d8a4ca74b040c89f53a183564e8420846c59216352436253a3908a36329d0c92118d24d9440e539f83562932120c24114514e7617991dca7370edc8935399876e0cc49cbc295081d4e5699d89e8a727185c78b5391a60a27a29c7c8d103c94e362ae86a8a717327c10c538991fe242c439833106aa08f49c2c3bb081d1a8e1dc86a2a7071fcc6b28410a6e3190c24e85da9c7b0f7471e53398db2201a925ca23143a329e99c883c870b0eec4c24241949a006400b8015194e275451a832705860e1418a8a39006600dc0d587f313ee28045018c031ade21cc92589e927120d5420a820305ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc8284a398a9a1232518c53f0a3d28a6156830e944706ac9c14a1d82be05024f9c2a50505208e00a882288470f242118163068526c60b1843a90e3059c0da48238ee21de4540899a90170d0c1a3837f03f5189698c89248a0f16847a243858382086219cc63b0cb90b0e1dd882284b711bc23389b080ef314c4f980768483077403bc1d7181501d62d085b903be01cc233833506721f9c18d93490d0e217414f888080e7076418c8334806f0dd41b54035820604aa019c0e3147900a608a836680331bac40540178a0e317200aca2904b609040198a3106de28e401b81a5033e0b0c3128019002e00541b989d500ee29441b8897d0fee280c43989f91aee0e145118a1d00520f846ad883b081e0b0444982f317d227643c88c131cee00d400c8017002a292201bc25b048200cc518836f14720b0c00c8017002a0dcc4ea87f7140621cc438403584b609040198a3106de01d40398035006e0f5c1a346258032005c00a825b048200cc518837313aa01dc52887f713f231a41b78a390c4a27a44c1c73b077a206a312c019002e0054120825b006628c41b8897d06de28e41b989d500ee29443fb89ff21624efa019c0150032005c01989ef0c4a260c9ca4a2d831e04624c1c405064e0e1452a825b130628b45078bf4945b096c1c28a55064e10144c18019002e00546b3933100ee294400c8017002a4c724c1c07714a2090400c8017002a1c6c397872514ba27243c98983131f1b546d049838f26090403a801907124e1c368912d0d7e08bc18587dd1f96139c7d746258032005c00a825b048227b41bb89d500ee29441ba897d0fee27e46bd81df1e3a005c00c80151da2259a019c07714a2096c1208019002e0054071803313da0ddc1ba89d512fa077c3fb89f91af6322a019c0e300ee294400c8017002a00cc1db93111af624844fc898312fa0bb472a8a4c8067038c03b8a51144600a431281df006625bc4b98c1d120a0cd419c87e70772263c03b868914a100ce1c28a5501c61894202825b064e08ec1c48033145a16e251ec46d19a24f62019c07714a2077c00c8017002a1fa42d0833513e224040198c1d191a28f2516c07714a21894202825b064e08ec1c4838514aa006400b801508da268c0198a451c524d949c840398ee23702019c6d7007200cc25b85f909fd263e2378f7e8c4b28b44c189f9140235bc31249838032005c00a824104b60de4998462581c601dc5288a23005224ec6bd933d066a1a8c0ec862508de11b4609887900a64e7c0984625927635dc03b8a510b724d64811438584b601dc52882410032005c00a8ed31472263c11d837906e227544cf89a10fde27e4500893b1af635bc9618a4101c64c4499e8335002a006400b824104b6263c1b889a11da628e41bc89d5133e4b0c520807714a208ec3f789f9127628046b78d7b01c64c4499e86a3070a35dc3338a23143a00a40ec918f0c4a4d64342462580ee2944511802908de11b4609886710f2260c02981310356189299ec0e300ee294451180290fd216e4237846d08ce4f4c43b8e3100a606940985311876e078419c52c38032005c00a896700ee294400c8017002a090412d898f06f227543f789f918d20dc44d08ed3279e28e27fec1150c9617b2530c0f906d9263e4c78a450032005c00a897d1da628e403b8a51007200cc52692c30b5a168453089d50fde27fc4fb8a01128e34fc4cc899f0bfe06ac94789a32622176c7fe8662a623263c9d38a4494c3263c52292c30b42293400c8017002a25f47698a3904b609041b989a1133e038c0d58a61115a25dc4c98deb134618ec12d80390066176c33184950af613ec3ff84fca58701dc5288019002e00544be8ed31472096c1208039006a27bc9888373134217347d781df0c2617ec51e93950032005400b824104b6267c1b989a100ee29445118a1d00524b0c9c05311802a006400b89ef149a263c5228ed312ce4c444f48019002e00544ea8a39133e4cf4997c63b1db14c5617681dd048d4a3e250924b88da497282fc7790f71296652c86aa94c301dc52881df1aee35ec77d8cbb06720cd414f83b920bd263e12085d10032005c00a897d1da628e412d898f14620dcc4ea899f0fde280c43982c307c23d2481984110f1e067c925498f80ee29447698a39142e35ec4fc87f714c2006400a801705864e1c520899f1242288c50e80292066263a161c3a50585417e03b8a51144600a429b8f7f88ce4f4c7184ed38032005c00a8ed312cd3c7603b8a7914a13b4e00c8017002a096c120837713aa0dbc4d0899f00ee29441ba897d03be1fbc4fc8d7b14f23b4600c8017002a27a49888a4101c6322a327c11506d9096e03b8a5104b63b447698019002e00543278f7f13aa1fcc4ff8c251e3a1bb436d93149eff01dc5288019002e00549de937926291d0600380268c9f096c03b8a510032005c00a897d0e82009c3278a8d13411d0600c8017002a25f400c8017002a267c12d8ed11da6006400b8015277229843278809134217ec2fc8317076229045268a450c2e1d0212dced30032005c00a89e926aa096c9e189d50fe627fc612800b1e3b01dc52882410066006400b8015006e4cba12dced326aa3b4412d8a6113a31bbc005425b9da6005c00a801926aa3b443fb89f913ee31a469f8a4d13a2096c1ed800b0dda1b6c0138c771335) (ReplayFast.packedGroup 6 0x327c55e80f914d2288455880fd009a2174102912505e63404560420585d2081412645598632493a24ccca9158a132456e8dd702421b245728d450d9e2ad44748a69014a1fdc4ff8d2b15620404026888d0f020ba442082c90499102e72988e8824323a472988e90932175c2d385a90fd21f942648add1bae2b643f789f710fa4efc65489f91aee2b1449d89ff1a56251c69f8121159220f441c82cd030235ec0498091012a2af420591b724fa15643bf84d515ca116c36a85c7156a034c7b8527d94d202945108be910b20764344845b00e6034c2e3449989922b7456c87ef13ee4efc65489f9158a23a469f883d10720b343b881811af629a405280930122288404a93710bb62fa44468495093249f455e840b0d8e46dc1138329156a21740ef80b906360cd293eca69144204141a7927c8817132456e8ad90fde27dc9df8ca913f22b14474893b13fe34ac4a38d3f02422b2441e83db140235bc07c836d19ee080c1138ac1156a2ac4997804d049a034c2058130824303e42d0846d26e216d42dc93a702aa2ae455881030202048455e84df0a6229a40528a21107a20e41ed82cd06da33dc5f48203044e2b0460993151569375e6548ac509922b7447487f313ee34fc4ff89471a5627e449d85d1012a4f2456c887d277e4f2c56488390ee21af46eb84c0a79729a40528a210b4211b42ed85b50b72125424c815524422ac40818121157a137c29886c30406089c55a824104954f2665484c915ba1fcc4fb8d3f27924efc41c8771279647f42e88095279f130435e53cb9592168480585daa79339a45768ca9158a1fcc4fc8c69016a02cc30988190e364efc41c87710fba377457253c188b61a5a9d3c5a10b723e660718ab09ee7116c6ed88189eb31c6c3ee48e991d2132456e93bf1eb23cf688e85e09bbb184c56a863b1e0923a69df84c915ba23a40488093012a3eac3648ae51c363dca474cca909922b740498091012a4efc3f7883913ee34fc2f085dd227e1f942d48fab159223a455a86d51f3123a626487ef10fa4efc41e89f91aee17145628ad914d20294510845b0d12075c4744ca989922b7453480b5015e28842658ca915b24efc79e86db0da61fbc55a8ae513f227dc6bb8d3f1bba17842ee8839092a1f942d485a70efe13ec254845b12721a240eb88589bbb13246548f3d0fde27e46bb8ab101f22b749df8ad9016a02bc081810101fa2af46ee93a709f5377635c8ddca74f1b4c5728e1b15c2116c41c8a69014a28843c0877f17d2462c342872f1faf20345764f3d899232a49df8ad915ba29a405a80b3015e029451085010a06125422d87f313f227dc6bb8d3f0bb617843f285a90b4e03e441c883d0ee20f6c16681811562420455e836d044e2ad434286890e36075c3ee885915ca1dfc5f44ca989922b7405a80af0d9a32a42808ac9092a3d642d093bf0bb5132605a80af277e1fbc4ff89f7184a34fc7eb8f3d158a132456485a10bb6125428086df1b762b9279ecd3f14d202d405980a51442128470f85e123be1f942d485a70ee21de43c1878d107a1abc5728ae103021d1489a8f3d0fb93f5e56c8fd70c2639a456a93a715d9132635085d109921b7c2438ae51c3a1de48ef53bf8c762b527ebcad50c762b643f789f71a7e27e449d8ad5277e4abc3f78a01133227e46bb8d670cce29a405280930122288404a86850d120a747d5880f15da21540038fd50e72474c6a7878f00d6304c4ae8be903024edc7eb858d0cc54efe0498091012a2b242d085db1c3a116c2da93bd8c2e2bb49dcc80f1f554e9e31d8a69014a28843f789f91402359c63489991faa206442a91d31a9e1cec39c878f239e3052997cab10b92184c9978ad4a73f1a243f38334a72b18dc789539195da001c572538786de0d0a9c1c6eb06f2200a9c0c71d0e0d29f63f48a7ca6f30da49998366a6cb05ac6fc8a0d804603d2313c3dd063a28343138398a6ab0d141a0816926a94d661a283410d321a6c0b4854d26ab0ad403f51e7857e479a99ec6d904294cc640c881d0e6a0ed4718530f98ae34fc8ef85db0bc21e343f285a70b524c3a8efcc571a7e477a98ec2e10806027c3d053198bee171297ac54f02da01fa0adc611030e056c0a052c38daa089435f4e858e723a1295ec84b060e10da8cdd1190cba197c2bf814f1829463e55e801d0036007c4f549c5920e32ac0cb8116923719a439482790e1a0e7448d89c4a2f3383440e91218cae4e0a858c83b1ab64edc1608be8a0f300c4017868ca0df1afc35e84b1045a012a39ec06b139e1cf282ac195022d3f1e3f88c331cb937561f78bf906aa1dc46ea4fbf9562007400f801b133d3ebe18a83549eff065408c4f6182d203ca7a2c77316753c768908b9c9da713cc6fc4ed1816602bc13687ff04d135d61788c14989f116c2e680d3026206bc2678ac4802b00546274d33802a4bd266ec01525791d8600a87608ea300543a84cd1802a3d82646c0151a65322e00a917890c700544314c47802a466a605c01520f1026600a80989503005482a4097802a025a023c015008d026e00a809a809300540244a5d802a41ba025c0150095295600a8a8094a300547e34767802a1d9a3a5c0150e95293600a8fbe949300546ba4a45802a3372520c015188d01fe00a807e8eab00543aa487981c606ac0399311026246cc43c8052947b)) (q (ReplayFast.packedGroup 6 0x1dc456a80b5016618ec55884d9158a360455a886b10ca2b245728e5f15ba1b4477c86bd0fba2bb424a871b0e8d397e56a863b14d20294510928e9b03136456282431e921dc43b680b5016602bc75c837915ba1de433384a115ca1bac42f87dd04e2074c38d82031b021a1a435c24309b22b1456a8ab1035618ec2e8876d1e9222bc3b8840514d202945108ab5009a2194572886b15ba1284717d30f1156250409892ab09b521ae45780b50166024c04880950da21f8435e84c108a6008c08c85c508021ff41b34865809a06ac17985890cc626544cb88e11ef23d54127915f0d0624d226cc5d104863d243b6886509b23ae47178a1a90cb2b5455881ab0c761db47a48243159221ac4328e2f86e6002a435c77115aa02d40598eb90dde2b743bc8f6b15ca2bb43ee86170e360a0432f486595922b5455881ab0ba21db47a482430ee219ec72f86d710d62b844328e2e9cbf024456e877915ca1ba476d8023004a271e08c937890d7168456a863b0dae1af424a85db1a92265432f86171fad216e40688508e8f18ec2d0861710d6176a26ccadd1eba3d6a269c46f1b99090e56a8ae90e8e2b743f88a01133227e46bb8667156206ac4e3868509a614d412144d395aa2ba43a38add0fe2280c4398ab1035627e46bb89c718a6216c5008d6f1e921e3c3c6877914d2029451084d30c8220dc0478889082a104447c8e3105ee054c72f44d395aa2ba43a38add0fe2280c4398ab1035627e46bb89c718a6216c7a4878f0f1a29a40528a2109a63aa471844d38e8e2b743338ad515d21fc44fc8d77138e1a145588a01133235bc7a4878f0f1a1de453480a5218a2ff40d5866309b2134a4e3cad515d21d1c56e87f11402266455881ab140621cc7a4877915ca1e3c3c687830ee2101453480b50166029438d87ad0fbe213c40a8dcf0e7e271c754d0c51111373e14c829f082d1eb629c85330cc91d1e5748f4915aa1fc450188730e8e0fa41608f7708291d1e3d68acd15d21d1c56a87f1140621cc50089991ade27fc4a38d2b14d202941f0883d1ab618dc320808f11f217b42f58ab101f212dc0d5812f158a1054208804d1fc20a5c17b474795622ba43d68acd1d522b1456a876d1e921dc43f88a0310e628044cc8d6f13fe251c695834b080a06ac7f08ae50e8e1b5455a804d026204bc05c90c5219a421c1f48dcea19b18fc86650c5a69a2b52843ca69014a43e27f0cad503561db47a4877114d20294510877f0f021624a0886630cca1b1c3208837092a2fa420a841126ce4b4a754cad51e921dc43f88a0310e627fc69589f9127629a40528a21096e366c8dd85f50d8e1b6c5728ac91562080c55a877f0f020bcc89c9315048e0fac86247ad95aa2ba47a487f1140621cc500899913f235dc53480a51442174431d81211d522b943bf878128622ac40d58ed90bfe198c2d685870f5a1ea420b841502ae0fac9f6908712620a6c7f054318ba2132c3004ea995d204842e88f490ee210143a386d30c011d1e57480b501661f743a3871b15c21ab4754542f8cce1aaa7b3c72f15ca1b447b3542d8e4a19a472586870746074c1a0542b81260244037806d07ae10041a083652853072c0fd54278e6638c2930c77524c13dae3bc8ae5108a3daa3b6ce690ed950969d38ae08edb1db455e83e7080a4f24570923d15ca20ec05a80b30ee21e0c3ee87df15ba1b44427476d8cf601bc03893c90ed9508e05980af04e6072c138542188ae130a3a3c0b501661f843ee8747109d31fe1f3897f1a9221cc4ca8c7ea83f1e043dc541d8c76306c7719080a837054420854199a3a2af2a0bc0b501661c6c39287dd0d922b62a0ac0210281504e38d8ff6a823080c1138ab5009a3b32a07c83d03021772435c86b12ed50361df940b8c422072a04c61f08d216d26bac2eb1ae9501e39b82f10f6550162d08dcca8071a5c34e82650df150062368dcca7ff1b2c401528fa51e4ff6250930f12814fee3f78ae8a7f303e469753f78f024fd61fa883aa7e7040432285dca7e31cdc40d82970f654fbe1ba8fde9a8f34fc6a353ed94d202941f483eb17d14fae0f78346a7d31fd44fc93e798d234b29f2c3e927c71e3c41d4ceb809a33aa6edc45b1bb54f4e1d5881aa7970ef420753c98126024404a93a790223eaa2abc5570ac21ec29b8c7751e914cbe3c08be897c31b3c5f052e5880234ba93ec66f2211493e0498091012a3eaa914c71d1d4d3dc61a280cb1499394e0d0865e9c270a642074ddd86da097c1b34dd78e4a1a1a6a2c20910b932a6914858c92db1cbc70948e98e3e25b2465c5a12211219605a80b300de01c477c886490fb185c79b45d79f86185c4ee8c691e6d173e2c4846d0f624b9434245c78c2e15662368e128993034c09844999aee25da205c0b3015e080c1078ab507021bac1384205892a44b2090cca9158a1fdc500896102424efc44a41219bae23a42648add02421b3c55a87f713fe251c695840b0d922b946548ac514d202940498091144202542ac80d301722ac4080804d277e351424c8c9f0b8e21748db820501be038c444912515920bbc6ee85cf1c62116c2c2915e89334efc24c45598fee27dc9df8dd711d2132456e81210d9e2ad43fb89ff1a5627e46bd840b0d922b9433d8ca9158a29a404980911442025470d84990b8e46dc2ac885d119616a4061892a8b8f) (ReplayFast.packedGroup 6 0x215456a4039956a075433c8add04862b6436585f7159a2b544d58ac5156201344a28ae51b7a2b8431d8c5909b6116c34d81d318ce2af4840897b1a56092c01c885498cf090c56c8acd15622b5490f8ac1197a2b540d5824315b21b2c34d81d313562b1402688af0d7e080c12585cd11ca034c6b7813098b32b5431d8a69014a28844a1894118d234fc42a8d4f2102178416683db03022af407c887f1e29251655a81d50cf22b741218ad90d9617dc5668ad513562b14558804d0126024404a858909ba3de44ef87b10ee243a435f84c10046009424081190462319c89946798bee2b3456a824315b226ac5628ab1009a128462c8ae50b12251433c4c5984862b644d58ac50bee2b342508ab1016a02cc0498091012a1b7462c8ac11096487c40187e1157a0df43b8820f020646dc35883151c3b4d744dd4c5984862b644d58ac5156222bc56a81ab0942013453480a5144218ec71741d584862b6455a81d51a222b7462c8f9715c9316656a824315b226ac5628ab1009a22bc2c486791ef2457c26e845b1c3a4c64566467995aa162433c41d5956a2ac41218ad913562b1456a8093012202547ad86dd0d962b9456e85891eee2b041be8377236e2af40ea867993be19e20eac20f062a2b542c4804d11c2242c7bc824d04960d648af84dd05d20754221849f18b13dde56a8589009a02945108f769eb72b541218ad913562b1455a8ab1009a02945108f5b15ca16247ae8ac11eef06ac17989b713be27944f388e11ef22664439824d049e457c26e86650cc6105c20a92e305920a6c29a92d69ebb0df40054f5b84862b6405a80b3012602547ad8ac1109632843f187e10e8a1e927adcad5156a090c56c89ab158a2ac402681ab1eb62ae41b98abd1eba3dae7888f679246491a7aec8af026204bc06981031f4e2b327adcab115aa06ac1218ad913562b1455a804d115e2fd45078f11243204c22e3c6670b8d3be60e681fa9deb07ec1a34edf87764ba4978485f927635dc42f4edb843e0d92768cd771af64b7275ec4a525dd0afe2088417057e0bda759c72f1031397e01081cb1499358e18a83589ab311b430b896c98b329a40528a2101fe03ec5f64a258cda06ec34346ad8cd248a226cc0f9020632ac56644998f1e20ec164942e881716043bf92ec8487090c5748cdf0122024c04a8fab102239a45768ae10e4a19a42058ac90932184c6bb824315d23a9c34286ad255d12666348e6915da3ccc9e48ae0881739a45768ad50c2e024c0488095081627e46348f332849102e9fd82438932102c56488af04862b0433d806d00e2316451285c91ac603cc24c8ac504862b044258ae515aa162426c80710cf622bc2058ac918b228941be880715621b6455a804d1ab22b347d3931901a6116c246915f097a252c2f788b5234135661be8ad5016602c404885d10c76046472f8d590869397e20f8d2f283133ce679835898b3102c56485f7159a024c0488095274e3af226cc499158a102c56488af04862b0433d8ad5016602c4049809100de01b404a807115ba136462c8acd0c76128472f8ebd15623b440108023091a173407791b703fe203475983d906ee10fa768cc59159a3b4456a80b301620df46ac843c9da3316404880950ca622bc049806d00e203cc2e6848d08aa05043088faa9d672b740498abd0472406c7688ede9d530c5460d4e5f893219ec1218ac108162b2426c88af00da01c451285c91ac735f40794a258046289262cc8af00da01c47d385f7263235f4246886b804603ca26cc2431582211c42593908933102c56488af04862b042fd849915ba136457280070ef22bb44238eb3195e21ac80c8fa726323c842728c7a90d72b54566863b108113664258fad1eb912662058ac90bf6090c5608ad5016a02bc0498091012a3bd450d86d7217e2b341be83770702140c28088470c7646dc55e8ab51562116c24a8aed1ece420424c90c28817090c56a8a69014a102c56e84d915da3d9c30b8819141e284c7d188ef133221ac5628ef5159a18ec6a788551d5e197c8bb91cf059a25e484d486b88da217e81185b489b3102c56e82431582211c6918c6b0015102e1218ac108162bb44238eb309b220ea205c4d904862b040498091012a001c572884b0eda0df41bb8381236e2af455a8ab1062a077c2058eef18b250ba3b6c0b301623a3c21e44d98cce090c5608ad5016a02cc3b887791ed62b94576884b0fbe1f8438d86e90b8e2b12121cad5016a02cc3b68f490ee2090c26c8acd10d63ae41bc8add0ef2199c7b58ae515da1bac3ee885f0e36074c3438807183a17dc5088e75159121ae121876d09b22b344578f49080a19ec0368ab510d63e9c2fb8d6301e60dcc6c58e5f15ba469c572926110a1397e1b98f6b2855358e4579319012202540388023022612346268ef50ca23e2456e486b89b22b341218f490cf602d405780711592358c56e877915ca21ac56285f90dd24be42808453092121ae56a82431e92358c56e8f6b15da185c3c18ae10ef22b9433384d915622b343b880b501660134236855910d61c6c26d87df0fba12543fc8091012a17ac40886509ac7090c26c8ab1159a3d243b88ad51ac62b14026846d10d6457c26d8589092a2b946c0c6d10d7921ae56a876d04862ac40d58405012602444a588b5026204bc07180f925ca2ae226ccf490486))) (q (q (ReplayFast.packedGroup 6 0x1e92036c06d0996090c56c806f00e202bc090848b10d21db4215868f0ed62b8442390191f362b32434c0af04862b6405a80b30d4e1b7442587e28d4f024c048809510d22b92090c121015e024c04880951166212c42386a715c922ce012824315b202bc036809300de02544598a2114d21e8c36588030d320df469181f894d31154012809300de0a0c38c4a2195aa02bc4598ae50b12090c56c806d08a6116c04980950f4243a456e8a2109be413c7be8ab094432b8456a8ae51ef2277c7348fc315d922ce1218ad9016a02cc7a640af815e2ae4052c8b315ca02944248c7c814b22cc5728ae915aa29a40528a2115da00e43f789f918d24f24570872b0e5a29f441d88390c7e31668e390de94fb00e43b88783282e2b724a2c81d0cbe0a7c9db919a9167024c048809510d339a4353caed18b200e2057ce8115aa2ba401c8a69014a28843f789f913fe359c6348f55206202bc57285890e6a1cdc68c8a7d1c6219044448177a3ce507a057c0af00bf0c9c02f40af80721c6c1218ad9016a02cc0498091012a1b843ee87711f563e34057894480db090c56c806d0d2e04863b6806f00e210ac734876a80db0484574806d159a090c56c86cb15ba1b7457286e5156a128456a858914d20294510863b0ef2477c4c889db1282428433187b90f62137426a82e905e60bbc29b804d182648340bb8840824301b456684cb0fda1804090442b84862b6438d874d19fd01b62158ae50eda090c56c86dd0d922b743708ab5012601b455c869d03de08cc1218ad90eda1a740e98ae9156201342b1820f157a2ac40268ae915aa174445984cb0d4e2b040d587ef140235bc097813101f2034c1b685cd07b6180c67646a7809a2b541b7836906ca03e41ed87f713fe280469589471ade092c41d883d025e1a9c32c84dc80db10ac572876d04862b6436e86c90dc20c9c0368ae90fea28046b78ab50996090c56c806f012a1a740fc802509862b242658ab10c06038c0268f0080db1744459824315b201bc036869d0b9a07e4410c02101e51db61218ad90e361d5c67f442b84862b644108ae90dca1b2c4348923132a277c00585d111664c6456e8ab504862b640498d0f157a0dcc6de81ef04664de41b28ee507b60d0c1d1842b220a2b02215c37308561de43b64d0f95aa174445993191592090c56c858914d20294510820f156201346878ac118d62bb401c87350e6e185c38d8eeb0cca1a740bc81a703a6304c12588e51936137424f8be90efa4392687cad514d2029451082f3035626dc3dc8e470cca373c3bd877d24ad21a64108ae904862b6437286cb0ba222cc98c800b1ef223847888ad515922b7455a85891a1e2af45588373009a457c234845f1b7a074c0f7824f04964de4177820901f221a40964dbd949a3dc401093789a1f090c56c86cb15ba1b9455a820f15620134767824b1582074c635869d15da1c6c01c48219abe208267fc03915d920864108093012202547348aed18b31c7ca124a7d95aa34644ca8a69014a28847ea86631072304c9db932e9043277c56a858900721ec49308aec80732084566803915922b5430b8ab1103218ec4b2ca0f21a6284a410ca7d10422b5401c8ac90c2e090c56c8a69014a31645748c4f06fa2ad48268ac512ca283c5088a131ef23d544cc8c6715ca162449a8eeb0cca1ec417782c10aae05e45f48cff009a2ac267fcad5014a288426f84691826069c5584c678dba322262cce0d12c929f656a8ac112ca285443983ab20662ac2057c24315b202cc05786cf1c09259601c8e7b1591208604a8093012246dc01c8ac915aa185c1d883171042283c47f8f99066522be30b8e0e88170ec49bd40b187564c5a01ccad504862b6453e8ae913562b1401c80950126024462791b70dca22bc62c8add19fe3e9c56684a10b9a120431d80b12846259463380f90bc2102c4bb4cff807229f45748c4f00da03cc0658c6701630e041bc8ac1157a02c46a84c6780422b54049803914fa2ba41218ad90dca316405980af1c7209c42fb82391a1e2b32627c24315b21b9405980af189d316601c8a7d15d23ae455e80b11a39313e0fa8e4294fb00e41218ad9206a4d141d183ab15722b0433cc1f506f60d0226ccfa701963132058c8af15aa18dc31d8acd1f4e3c84626403980722ba40588add156a1fbc56a80a501260244510809513f227fc6348c251036206430d861d1f5620445708e3f076619bc3c1820d0d5220e496b883a881731a4064c3b1103502c601c840b15aa2ba453480b301620294510924f10222b8406487ef13f231a440d881927a6471c9a683a30766186c5608c1306de10d41ed883b1ab61e2c5f4440b80722ba455a8abd15aa1fc44ff8f5513f231a440a8a69016602c40528a21103240ac40d861b0c3a0e8c26c8ae5109a102c9fb8be918260bbc1de87bb1582195467f843a89b32b5430e861b15d22ad455e87f113ee40ac69f89ff1a56090c56c8a69014a28843648dbd15c225143b8878b0f122fa45588c130cf20a6c14b8ac5048e46ec26c8203159a403c6a7494597f22af233ccad50c3a186c3f8902b140235bc4ff89471a5629a40528a21009a19e43c5878917d2304c14d829720f919e63098ad510aa20e456686550cae137462784de83ab29f4762403984862b6455a81d50cf22b743658039092a1af43b885f7159a) (ReplayFast.packedGroup 6 0x7ac34d52e785e644e287dc6bf21f61b0a972c83b17f20f6c5a483651bfa0dbc971cb1715ba2cc2969c66f17c54b3e05090770d8e1afc36684c0a59b08b410f86f8a5870e1c1a04e099076356c7044e13853e384a957c29b272d4ab618f82071d2500e601c92f4a55700e49aa528f80724d6200ac039002934ce01c8d3299bb00e466e476180721d823a8c0390ea1334601c8cd0991b00e46464c8b8072322a623c039188d302e01c8c0a803b00e400e401b8072006a00fc039003d294601c8a508ecf00e43b3474b80721d2a6fbc0391bed292601c8a48948b00e45224c5180723142520c0391481015601c805480af00e402b4c3b807230ea03fc03900fd1d5601c8754a4c316845f1524f83c2314c14f8330a4731b4c3ca84b50d8148a654f8aa3152e48663a28718a41b00e4316862900fd375e3348dd6a4070acc1a348978072007c44b51af8ae615dc75251a590b2304c18c939aa3431c942ac519f807229443b55135807207d4975869b0a9a4d5288bc3e716d543e65a6820f176d43960b683d6a1a7491c41593d2a18b327c44650a98fde27dc69f90d5140226644fc8c691276359c31d85a10c2e215440c8dcd0b6e197c7ea883d103a14dc08f82cd053e47a284dc6171e65421e01c86d700aa13f2831c039003e48e2627c03906d21b0c62786bea0c317b4811c0cb022d403e24f857f09b93f8616f82309faf00846378373019629b27cdc89d11490a0e16c82829f33265431d88550c2e40ac8e9878f0cba3f5440e881917d24d2c14f8c129f2f00e424392030d2e1a6c54e854f056601fa00cc381109600627b6cf6d0bc13e562b684570a3d221e36c86be81b7304c42c80db026a221a642c6db19093e36089836c9f1307ac83b4f7d80460462717c18f1c5d3dde36486be9eb71e0c59d4f5191aa23327a7c3bd05e2103a7a6c66917c53d16183843e9e87044404b4f21905634b278ac3ef063a3d0a780c00716793b961118dfc9d9f08841374ec3822204fc0684eb988da31b275bc22f0d7d160630b8f331422270c6218c3f1eaa283c7d187250cd225b473b87b10f66119c2c082bb233d3a7e2b980929d371284740c78318d939ee117837706c939e633490609cd312846364e65863a2ca2723c5a11c874c2440c4e3780f218d2717c0cf0281382e5958b2915e237861ee918c9bab11b47a84d938072006c66e4d0f8cce1a1267fcb3d1e8a2ce2676c125174d31fe2b2853d0b3525ae0d5896b1c4d31f61118364985b16844fd87eb094a128c4888c2c98d700e400e801f003627a2627c19518752bb616f809095d3455457d409180720242572c31d1ba92b862d090a895bb0c9c5624ad98e3a4b9a56ac40526052b3618a8eb6956b1b2c55a4ac98dfa418a3cfc7291d3d1e763ce80a10f3d2b1611d800a8ab3199c2ac4241805e090212dc02f04b52b0602192f6957b00bc73c4ab9808244d20d6c0a903592ad661891ae9563294c88b4a7d8cd24e02534c759255928b63378e6494431e5c96149f380864b324d5c375268511162228f9491670b5c8d248698ada5082431c1cd13e5214e06792ce8edb13fc2b385028d4f00e400e801b003e266a121c039003a006c00f89ec8243378404a40af819e28b204ac0390036007c00e8a54812700e46c94091803a218a037c6171c5501b65ca90d5174900e61218ad900da2b1401c86e700de002a01cce8115aa00e438d80af1592185c04a8093012201bc8db824315b21a640e98016815f01b456282431b622b62052c4870b9901be1218ad900da2b1456a806f158202944d58c6b0dc60df45648aed209a2b3405785a112d234fc09085db0d4e125465e86bc8d4f090c56c806d158a02940378ac106fa41345668c6b15da1b8c05789691a7e26ac5648121227e03e401c871b0d3207bc2d08c4f012608cc5588ec51d3504861218ad900da2b14052806f15820df482693bf1599029603780a5158102d6747836481670fbc730406f9d0202cc574824315b201b456280390fe61c6c4fc806f0d2e121c0908ac880df01bc55e80b315d21fcc501887304862b640368ac50dce1b7c55a80b115c902be01c871b00da2b141218ad90d2e02bc2438ac8816701bc55e824315b201b456289ab0dc62b240598acd0b422ac405a8aed277e3b0c05740b584862b640368ac513562b2455e8ad51e9e2b9408181ab0c7631fc86a40b38126024404a93b904862b640368ac50dc602d42fc806f157a200420280b315da00e438d885107ce10ae7b287dc80df090c56c806d158a2b540378ae90d4e121c2158aed00721c6c34b86e70dbe1fdc55a8ae514060bcc43983ab1caa2ac2215c24315b201b4562848715aa2ba42028e3708561a5c37386df0fee2ad45728ab114060bcc0d58873082e0e8c42988348857090c56c806d158a121c71b81af159a2b543b6842b15ca390457046a79cd22bb4564806f15d2337c090cad50c2e4f9a037c24315b201b45628ad513561b8c627837315922ad48268acd156206ac0378995133a23bc6a48873015e2bb47a78ae505e643549869138815f090c56c8ad50072185c38d93c11d7501c601081ef149901be56a8093012202549df93bd0cbd01b60378ae90d4e1db405980b504862b6436e87dd0ee201b47a48ac080df01b47348aed0fda00e4353876d016a02cc0498091012a213c3ef8e0b274e)) (q (ReplayFast.packedGroup 6 0x2f6aa9ed3db1785549e5c78b4716ba2e443ba8dc8aa135404a8486932a4e20447ba553b907a20eca69877929a95426012849107aa54cca84553987b633a2a9bcf1316c9549ea939533833206443085527803a024c16c81d0aa035404a9384f309ca120c04f80a1080654cc2005535aa5a1722a99c09f0b9254bca9a86492a6554d62e4952f0bd654ce0058021043e0dd408c8368aa631bb4005552faa2a03c40f6807eaa5b05740a05527813e028420184012a02549c34984892a2a204404f80a1080646bc200952927624b32a95cb3916622cd43d78b3ca59b015c96655298dc2002aa22c5710fbd4b3637c92cd06ea0744a228268a35f028404f8021102208b40e891af050a01e40a086110ada15c47525527813e009401083db091a01ec29f814129f5540e5e4950317b5549618b8948aa0739745eb55018142027c01295010d26540c289848b0dce100ca8b8400aa471c7c7f555218cde1aaaa8fcbb716ce2ce48a78b02aa3b2dac59e8bbb233a2c1aa8dcb910b422e82a85cb8f0cde2e3269acbdd17b62f5c5938b5917a21dcc3378d34a1f343e458d5503aa021a4c050809f004a100c200950b0cc20ddc40786e52a060d04005550baa02027c050840308021a4ca8588112a1a1b9ca8cc4852a2f002ca8acf512a270dbc1a0550d804a122c966950caa2300940108611028201ec245950f89e613942f5550d83a201f4142550baa02009436f848b013e542601094feaa0f2f5c8028bd0aa0b1fbc5ea550380e2525aa5fd4bf1715540604f83d50042009424894ff80f60504a7ec3db29f733a430854f99dc23e8c774868929ef2f0c5cd8bc116f2128451644258d122b2459d81df1641108621284210fbd53d6392932ca9e72f5c9ed8bd0a9e320eca7494e7005e2b2456f8a9f16d2496459d54ef97aa4f6c5e754ed940621cca7693db29aa20f2a76cb69177244e458254eba9ce20eaa74cee11076539c662921ba4362f52a73cbc30f062f02a72c7ef179d538e18594e1909e1f7aa6fd4db29bb53445ed54dba4ea3a02a65c37f06813a065528bcd17a62f145d094cb1d0153665d2863b177d535ea6a8007298353045cd54d5976e18ec5ce54d3974218ec5dd54d1974a2efc3d78bd0a60f2f345e994cb0f064c1aa67cbcd299b40145e9506da0da2c12a65cbcd09422dfaa64cbc3200a2f02770cee1178619bc5e054afa95e2f626e6cdcd29632f6c5d28bd71c822efa6e6d4b11b9a20ec6a78aa8a95f2f545c994af177937365c88bd91776185c6e654c7974618ec5de54c5983a27fc3f7923d17a9530e0038bb6a98318ec5da54bf8c2e2ed2a5ec669198952ee5ed8e1b17ad52e65da8bb91f8e2ef2a5bcbd9115e2eeaa5acb9b174239745cf54b390e626baa58cb99170a2e845cf94af8c2e23a2a56cb4516aa2d4c5a88fc3169952ae35c81d0a947528c5ee54a990322d74a53c61716c55296a508b3ea9472f6c5eb8fc71791528659e8b3b1f8e2cdaa4fc54509154b4614b8622a2834b4449583f522811d063a0898ca93b20445eb8bdb0eea20ec5fc8f4907b62d649f78b6ea93718b47d354998e3a19a4479549780f601f41ec486f90de50baa4ac1f506f60d22a49c1a10cbe060c0974787841a1e1c355549187f210f2a47c3090daa09c20eac97712120752a46c47709fa14f422c4ecf83d23b3aa45c54b1ea15226192892aa90f038c5945485822217caa41c6cf290307ac6224ddb9eaa251c3d88ddb09a951fe36786bea78312dc9e0547d941e426aa3dc2dd046151e61ea84fca8ef1b347cb5475964e51ce5858bdb20b62efaa38c4db009a2c2aa37c01b045e3e32a36c3630d8d51ae1d880c928d34a341cd54678762407a820c5f52081519602b8268a8c723e415f54618b962a740795449a8921c1aa2fc4bd009551761dd8410a8b70e241b4545995da1b0aa2bc6cf0d85515636387950f2e0072a29c11507f60db2a20c4bf07f60fe4a20545186ea341aa27c22706ea1b5462793eea89b294441a544ba1de1a4c7b8544988b6141422c543b845a3a8c363857728921da40cb8d93287641dc0f786faa89315dc0cc82e10039511e08985f2a88b0c0c142544387f6024c1b783f91b260da2a20c01d284550fe1b1943b0d8d1e6e3cd87991b2550f60e993faa8771e543cb8d92a8731f843ec82af061550de4688880a86b1d9c3ee543391b64492a18c3711fbd50ae38f942585e63faaa11c4bd097e006c02549f1803e006c00e89f0a84308bc64585f2a83f02e408654198a2215e42a28458a82f05ac07a4a3589b628d426f430f84e209bc155830e98fb0dc463e5411949a03d403c81fa9ae301343fb8d7102594fee0268562a7db1afc1178120a7930aac18653c18db61b029dfc56709814ef630085c8a7730d141a18a6d25823d429d4c1f725561a729d3c5a113f54e6e168830ca6e71e2c9b95265a696499293ec78324f93b262d08ec8a72f18ec30b8e0d103a1fcc5008999081310246a747d58faa1f2415b4f51878e0f1403f423d87764ea42078331273208f410c8f5103c949661dd8923141e4e142088bf51c2e0a64858815124b14e462078d8906614e064258faca6f71bbc2fd935986f2201a9aac37125554d0e10f8048a65f018453c5317854e0a1298ac9351fce4f4a97cc22f06c94bde5ce8b9b0ef2001c5d28a9510714bd636b93c2a5d3) (q (ReplayFast.packedGroup 6 0x566e4fc883b122a549467f55998226011c30184530bd5565e5428693071209a4ac99528ab2b38bc3085593aa2a0dbc29f83452a5a1842ac8c38907b6508cac2c5f306c65612ac7c7ef2b13017c59f4f1d96923c7458b558797762edc5dc8b4d1dea2c6aab9cf51068d0f4e07780ed07a60adc03f556380be2d02aaecbdb28eb36ec5e8521797022ef45e785d717b109a6a9c82689f5303ac068439d89424972134c389080202847ba94ff05a60b6416e82e107fa2a1434983db0c22203c099952d04d2172424084870912558c04c80cf027a01fc15b83a307a60d441ce86009b9b485c513439d88b617ccab284951b9a1fdc4ff8947073a51d45c14dcd96da2e045de8b2517b22c2402692e72652136a1cec7f7206a27e4501891510e60e7441d870116d220ec2078f1322f21eac5dd4389813e3dd4a99426987fa2a14a7f83db0802028417082dd1eea1844099952d04d2008c0678369071255f43638dcd18de4ec26e6c69308b655741a383a32a96122c36f94af1b9a1fdc3f48fa913f15576a7787f113f2245441d943f1eb6516e18b83a507350e2634985f30bda13943ff848b0986552c3678347071109a620080a11eea1844a9682d305ba0b8434980990282114c23d815f0d8e0d1c13493b107b654ec20082dd07fa1b84aae945a84d30ff42f9835f00ae09a4005556b967a2ce45968b351676175c597543f96d24f6c5b35229808648a45168a9aa56b213c3ef86f0950b203c54292b529fe55cca1f95872ad5537e36c94deab0f54e4ac34d799af2457aac3c3f9256a0f6cac395892a7556367d18ee90d0a53daac5c0cb26f15626abf84f30bee1bc2ac3c3f9256a0f6cac386d721561844abb952d2ac6024435c86b70af215142cf5587ab0e1844abb84f30df6089ca288d93019e026c2299584ab0f3dd422a90ab01361b6cab08a71001555deabb8610ab0b3d943634f5b9eb62ce2ab5d56b0805528e5e38bd517ba2e045d18bcf1d371c9474d546586de29b2a1fd573150a4ad4a7f943f0806028417082dd05a6528cac285c128c9561695a84030142194c16e82e12b0a1724ac384e508f231ec0658098ab0f02846e390230bdd561636a85c90d8e114c02580ef001550feab98a8529fe0f6c674943eab071c9481a5581909632baa1fd2b5287e1ba437586d1109642ac9998caf0c221704ab1543fa56a50fcac085c909e61802ac0d52d0c223dd422a90ab013603bca98543f87f2116ca1f957f09e6170437b805706120dd477083db29de1fbc4fc89ff122a3094a7481d304d2080c04883630be60d1424a84b900961abc0688bd1167204cca92557f8bda17ac6c981130972012aa1fd423287e17caabec4e52add55ee1bc8804aaf3102c59e5577aa5a1722abacb690f062d9aab9d2b5080255aea9c94a2aabf1b4cab952b5813e4ad2a51ca8529fe0f6c050809d05c20b741698f750c2254b42e4956b2abe528aab9d56f0d8d557e7ba86112a5a1724279955f1f4e1fe43ff8fff087e057c0a0802309821b1ca9d555f89e604cc22d86f10df6527455295712942557c59f54a1954a4d14a50557186f60d0c1a283a303a64ade5529557141e3e8c6b3868d256d528e279952d07b60ff4ab194a2aadf114c26055639f4e1ffcab154a38266116c37886fb0d8e114c02580cf1b32528c552883d2ada3074ab7868520ba1f9ca358b3aaadf2d945e38bb5166e0eec8bc556d93fe28443f793d316d955ae542809d2a5a172416982dd05c20284ab5946589e60f6c22d94fd0fbe10843fc841f0686002c36a94e903a65192ab5ca85013a54b42e482d305c20284ab2556997ae559e3c18bd0aacb53f43ef87f9109d5296a52831729462a94a3554fd89e215142cc41fd83fa0ada9bac6d926e94ee600d80269deb083c6074a859dea5384aa483d529fe53f40c8860d2aa213cc54285790c1a17ac0c88401080654b49dc879d0d6e1b6cab09563aaba0da2ab0c36f00152a1600f801b150a12429dcc40108061bb4a98836f277153f61ea94fcaa5b0334a964cfb863a168467d555f862e51aaa57cb9317ba2e8c2d094aeaabb033c08c4ef585ba0b8404e954907b6203c3638ef519d255241ea86112aa213cc2f5883d29d6556ea5894d3000e5352728cbc917ae39445ed5557954a206aaa9cd8b00153bd677a809d07aa0f6c37495529deb552416e82e10d8e3bd437884f32aad55660038bd8aaaf0b7417086c707b633a4aaac5eb2a753bd604e83db1dea33a41ea86112a625542aa9d4fb2aa3123c249802315093bd6a9c8ef4a9c313c42a284929deb3bd41fe94e12a920b7417086c7013a0f54308954f0dda0dec2478343004654b2aa7c45b07b653bca708ee105c21bdc2788421068253acaa6c1d31989538616982e11ea2107c2a287de9deb0b74170880f05a602741ea94ff07b60fe4a70807b00fa552ca7d81411c5e03341a88ef4a9c3203c24984f129c1552e03d807d07ad55262728453091d54060f682b6a9ff540495a801d05b2024ca7f869303a14df65e68b2316fe2d54583937d174154d62f184c0aa132e0c5eb8bd1174a28f45ed52b58332064495a54ff90220274a84950100423dd4a7f84f32a7254d2aa3c851100954d6a9a8610a9ff54047ba809d004a0084a7f848caa7f2a94a9f8bc8aa8b2f145a791111785550e40d954187622cdaa9fcbd70e3a) (ReplayFast.packedGroup 6 0x519a511c5c30d261b3c51183fd26c2002a511c6cf0b861a4c2a5800b2b5e48341a2860b068e0d741af80d1054e074451189d4a98b09a495385c303fa1a4c37086c90dba002ca62936107f95316005854b2b5e170c1ed94ef0016288e315861307b60d1c1d18a22a8cf2f545ee8bbd17022f3c5ec9467292b3f9c7e153ab97ae2e0c5d28bd120a22f6a999cf5129294a9e0fe869304d237e4373880f254d4ad67a88340a54f152c953816b0c694a9e2a592a6a353017c5974cffa3521fbc4fc883b18d23c5c67f52a78c6a002c0b6c16d068d07f640881fca4ef2efc5d28dd316b1271e1d883ab16551f5e6968b648fab17ac279854b092616f42f541fd84d2181c0fe42b79ea20d220fec26924ee18ac2de85c30a960adc0fe86e90dde002c20c837d08433d441a1441987fa0b664288d8a83fb0adc16c82690a964a0493b85bd0bd618ac90685c30c260f6c22d848d004a106421093ab05121b640fe931d26e907f66579465084e107c0fe442188020ff4428809f100a1e841ae83790d8e1bd220cc2890dd61b449998421060e212c4028d7d083207f2210c40107fa0654201cc6f00150ade16c82690a964a0493b85bd0bd648342e183db056e11e4210953b0db6002c3ea8f510fae100c98e819503224d8406886c703da01223ebd56106851f5620083fd013e06540c887a11d4a034452a4421a4ee0adc27882690a9618ac16c920d0b861b4c37687d500163d443eb8403013e1e9421083428faf152ca988f51270d1f561ed884f06090ade134854b250249dc2de85eb08b618ac16c920d0b86184c1ed90ab091a009441e82890faa53f42cf809f0fae100420189710daa53bca7494d50fde074c4fc82b718d20e8c9ed881d17ad25c6a32800a8fab0a241ed883d0c261f544b894d3298a52d431d8bbf176a2f9c5de497187b60c1c7b292b50af2025436a86c707f608c23eac3db08020ff4427809f060a1bc437d87a1044e1b1a182cf650fbe0aac156830512e10b66134854b250249dc2de85eb0c56483430983db08b6028404e82e105ba0b6416994fd0faa008c01284790d8e4ad44e393ab10964a9a4e3c3fd138e1bd4428957a938f1bac3ef87fb138d4ad61ed86f1256a53a495381d32b451f561349277014253f42a592810b7a17ac906862b0c26116c24687d50dd21b5c1ed953a8fab0b6416e82e12b4a0ff4acf83db2b361b4c95394ef29d6107caa687d4ab4b0b4c16e82e107f2213c3ef959f2b3533ee0508402816354fc40c8cfb141e24847d18685169e2d945e280b11639567e3638ee0ab37565c66f8cfbaa7e33ea511c7ef13f231a440e8bbf16de288c5855597978e2f744b68bd8a4ef203c93b5559908e32baaa7cb8b280a2f1aa9cc9ad183a336c4ff94e18fde2e4c75d8ba2a4ef0f6c6749276a75752c4a9f93aaa4ef116c134854b07aa5524a708def092613cc30985eb24ee553c37486d72a7252c2aa7c5eb0c2653fc1ed954f2a7e20645078fa3296a20f431d94d3177239745da554f87b61b4c7b28579003e3b841ed94ef2756553c1fd94eb20fe1c945c78b9f063a4982aa7c3db0fe227e4634881d10763ef439294e6a4ef09a42a584932a92116c30982e105ba1b1c77092770dd21bbca9c8bc917ae2f6c7288b27134a2b6462b8b6f07f256b2a9cd53f07b64eae77093aaa4ef09a42a5849309e655242f5845b0c2649dca7fcb95174a50145ee527784d20b84aa482dd0d8e3b8422d861307b649dca9f93ab9032283c7d1868529d549de134854b05c2552416e86c705a6124ca7086ed0fbe213caa7953099f735dc63488191ca109a64088268950b2f1c5ee9559179d266e6629276871327249ed899a847b4eac11e4269901e09a41c48a850d2653fc67d8481091254e4acb840301323bfc9d85597ab5e4ec2a9cc3db19d254e2a33cbd517ba2f64a338b3eaa732a14349826919f61224a7f84810712565ca9c840301323bfc0508f7507b61844099959f0d9e56a4acd94dcaa731a4c24495af07b65694a7791a90fde27e46b3883b18d233fca9c8bcb0ef22f4aad2c693091256bc367800aab2f2a1467d82690d260f6c364959719d2569277fcf511dfd56961c4840301423dd41ed95770c22170409993612b49565e1ed8ce92b2d56be1b780150681568e20f82b6873b2df45908bcb173e0e745825539862e0ec494880c8aa131c041cc4cfb84d22a1434995092b461b7436586e50dc654e467d55ad97ae2d645e88f8f164d56ae40e8617171e407c5c84cfb8712100c0508dc71eea1844a96936110a6017c5988b3d16522cec5978b0d19f62ce290bcb9317aa485c5ee55a3950a09a4a8495392b4549f62d0927cab4f1c7c72b55a38712100c0508f750d260f6c308952d26c2568cad355a9ab521b9c6e38852ab531be42728852ab4f3dd430881332b4b53bc3f889f9122a20ec7ad8317129253ca429c8530be554261348a850d26542436586e5276256461bb8dbcaa531e8404a5509aa7209a41c48a850d260f6cac995912b4654a4ad286110266002c37394ef2b365422ad2d5a10dce002aad1c6c90d9a1b3cad086110266567eab1946b10761fbc4fc89152a4a46faac8ca850d260e2413494ff2b260fe41ed95912b2e543cacf81330c22568629f84550915567eacd91a8ab3b31dc5ed559bab361fbca35cbd517b22cfc18b871f28d5))))) (q (q (q (ReplayFast.packedGroup 6 0x181caf385c8abdb528c77087ef13f227fc6b38d77128e482441e883929ce3314342802f053a55a45648a9f173e2f2c5dc91d31faa437aaf3c6490c96130c2f7811319ba31f4079499b88b618dc37b899b2b635154a37cd1d16ad51563f789f9107a35dc5408f1d87de2d62540c3ef2bdd266e247899b0c02192432585e528de0db43b480489337181c2e4899b001603bc82987691501266e324864b28de297411687690bd25152182c30508b63c742a58ed31bde170c940848d2b6217ac3698ee100163d44ab9834303a60dbcaeb8cc52982266aad6c00b12e207b4ab94f1d860a07f478e4fb397ba2d645d28b0b180b0c741f787ef180a306a78ec45b2bda3ecc36986ed2a1e3b84aeb87ef13f227fc4fb8d77184a300cad695ef063a0fbc68e90fd125a175478e4fb3abda579c22d90ab091a184403d85251c5e3ecc36a95d70fde27e44ff89f7140235dc6348915128e300c6b792092bf604ccafa55fb97a22f5c5ac95f98f062fe2afac5251b9a57e2666d5ef199a0e8c7ee54719fba57ba7d9d0ab0c2204cc22d95f50c0217cc24a9471178e2f545c08b2517ba2c24392804d1f664172a38c7ef13f227fc4fb8a011aee31a448a8947180635bc90485f3092a3734afc8b8328e22c9aafcd5f72bdf57bc5a755f7863a0fbc7ee8bf921fa4dbc1498d5b076a40b401f8c14abeb1bdc855845b2aee17b404f957d2be757c45d18bbd1ba62d5aaf8c7ef13f227dc6bb8c032be657c45728b58abe72b945a755f195ca57be5a9907f20b957b6af3825f09e61bb424185c9001657ae67b95e9aa5e03bc02355e788b6124424783d500f61b4c376950f0c2238bc0058cf72bae1fbc4fc89ff1ace35dc49d8c69184a56b4af3802f149e52f452b55e7abce2b2456b8a97169e2f045c58b9b1f322ed2af3cadf153e2d4c5cf8b8f17963e645dc55e597a22f5caafc7831fb553c61f08b6484bf42ac246861100f61514717836d06ce097c37b87690d721adc11780490af204fc00d4305a9e20c14aaf86d30dda575c3f889f718063f6483494d51e3a353c9ed8bb8aabf0c14a78845b21561234247807b00fa15142a5954b0c2204ccaaf86d52bae1fbc4fc89ff1aee31a448a8c2529ee574caf1cbbf15ab2dbc56a8ba4aba73b84342907f2b8a205c7ee555fa156184400586f72ba617041a381fb039600840a0809f29da557aae9d577013a538ca76d0691ec90c160fe83052b6201ec29f854b09e318447178ddc860b53c442781fd2ba613cc27886d32bb6002ca7686131bde170c90687ef060a27e463495c52bab0f845b754edabb6213caea85c901e203bc3f794ed2bc32f44aefcbd716de57763c18f48a9db116caee8f75013e15c408c87df06da0b9410194ecabbb1844abb8e2f013e02741b687a504061f7c17294ecabb72db4a77c3e129dd53b64fc89ff29da35dc61295d9159238fc5e055d987c22da2aeac45b09220f5403d86111c5e0db410195c717922f445ee8bd70f0621baae9c1fd2156123437b807b00fa15142a586111c5e0db435b822f29c553c622d884f03fa543c855848d091e01ec2a2854b2a96184471785ed0be61704ae995d50daa130c2ba87df04c6099c1a095d70fde53c45018bbf16de2c2c5a0887322b5575e5ab83ef29dd53c63f789f91ace35dc83494f0abab002c1c38342aba7543c246807b2156152c3088e2f1bba42ac24686f700f6152c3088e2f0be61ae41b655d183be2d02ae7c02103f5572e04f8f74aa0b3e8c6b38ac92a09460e5e38b65166e516c8c187eeab8f572cae395cd978e2e2c5cd94bf2809572e5ea8fbd2b932e3c0378bb8ab8f1c94564956d983a55b2ae2c7d7103a3ccc7de55c396de2d048a78b0aab83382c59a55bf907656f6ade87790eea2f2aadecbcd0f062f4aaddc37d0685568e96a95a30bdd56e636e86e9091953165c98bd517b22e8ca628bdcab6f2da4aa7c71f16d53976a9c954f17162e4472e8b8eaa9f54e4a5a954f280a2f5472e8bd8883310642f55597978e2f543349596ab6b54fca9c94b50d0a553aad9cb7d22be2c12ad8c6e10dda1232ad4cbd517b22e8c7208bbcab4b2e7c31d8bb8a97352e44fc863b1aee52d2ad1c6491b25567e9ed872b2af71e2c5584f2397aa2e045e78bd917462f7479b8f2320a154c65d28b4116b23aa458554e196a61c7c5aa41fd902207f2769c5bd1da54a9e78b927684d33c5c59f41fd84d2181c0fe441983321924049801f05c21b1a1afcb950b422e920fec1fd0d2609a420c8023004a114c23d84812a620d7c36586e5254e002aa62c5a111d14a9e0b694c507fa41561b98dbc99ff33fc5c7435f901e1a4c30983db08b60d7ca7092a70be655ec82a52a7a9de383495395859e2e2cf479b8b3aaaf756642f954e18c26116c36795550be60654a70931d19f6024c36354e188b6184ca709555ab124b8c02f9405165d53861ed958486bf184c0b6835f298a0ff21afd54d29c217cc1af8a4ca9c353fc76b8a0f11de359ca70554d81ea0d1aa98c41904d2203c0fe84810d2653a62a586e11445531607a9360a54f2e54a028ba499ff4f6c5c64a238c6a002c0b6c16b02d910660fe869304d2152c95385c30b7a18aca628a2308320ff49b093b088331a4c9d895af0831288e31585bd0b86121c349861307b6288c37c8cff19f6130caaa4cfb813e33ea67fd3af19fe) (ReplayFast.packedGroup 6 0x56bc005464f843a07f44088d35090e1be404f8f75091202743d086930622193cb1f864b0c2237ec09f818f00fe025c2f985ed0d721704af8800a8c9f027c6f784c10d72193a6f7c09d1d4a37bc144813f021e0f4c0684d35813e3dd422d950d1a6a1b3c37384c32bee52bc51ed53b07de28f2afbc64b0be652ae0c786109a6b543404f8f750d26116c69a86f9091652acafb96418c6e419aafbc09d00fa0a1437c8611027e063c04b81d10d7217cca5787ef13f227fc4fb8a0118d224544a38c031ade4824426809d00fa0c342928133030e10ec7d9c3a31f663734ad595f6a957027403e82852c7e192c308813f031e025ca5585f2ac7f3f64a69961bac0a1dd4b254d35aa1a027c7ba809d0d261b3424282371a6a2134b2090b90c6e5466ae38838a17318446fd813f030e01fc04b843b0546074269acd3508b642e4b0d963eaa1b027434995190dce543404b810f1bb9546604e86932c9e5464245950d00f6025c09f810f01a233dc07b55198d265462b27c09f1eea0274349845b2c9e543404b813f0c2218dc32594af0fee27e449d8f132c79593e22d84f309ca1b34b26864b0bd55936b1f94aeac973d24b064267a44a099c21d564987622fe4594560f863a583ab23c047009200da8b9d17316d559167898242ac870dc41a055f7abee2d32b20c6e7090a3d44005563f8fee27e449d953b07c258f65ae8b6f16c64f1c5af417d873205f409b563b965a2cd47a98b38ac731ee414c87b0ac6f2be458a912316b958d61cf839b058a09fab19d6291e2d28f65a28b5516a22d4c51e8b48ac6332c4517488b82be222ab17cb451c3e2d42b16cbb9181e2eda4d8c169136158ae85e8ad2a1732c945e78bd916da42e45ab56299732185c5c2421d901e0872b13cb6b07ba2d52b10d621168d589618e8b56a0eb025483a8a54ac47032c023562187ba2d7210ec8110439587e30b8bb6ac3b0dec1a255e797f22d3aae3d5490ef255c668e8b54aa9334745a84741803631ac353801d0e81460ea789182aa873c5c59e549d827e025a9abc72f01913766a9f93568c172f940644305aa7e1fbc4fc8d7718d2540c3429542843b0c140fe845b0c160874309854b091a1b6c770959a99bb571c41d43d583e20d0212fcdd90d8d08761ea845b04be13cc27286db0b9252742f58c7b0c961924b0880cb19ba087481186371bfa5412a4ed53b07de0f84a4e934316a23c74a52cb4f000e2d529a1cddd1bfa032c9a1549d96ce53c45b792b7800e2daa12fd2b704bd0996a5d946f04ca1fba95bc63729761bc4854d53f1e26419c9f79431138e40d45b6426593f2579c41e425f891a01ec22d86f1215621341ea825f0c2238bc85485c10c0201ec717813300fa1bc42f986b90d6a12fca4e9549292e099495b8021027e006c14382e305fa41a4a5252b78282517c04e828503a109960e9826304ca4adc21b89c6aa9355c4aa5834304ca0d1a854c6110b9255dc2f680cd013e0274abe80970f42088436343d5891e1b6c279849100f655241ea845b2152586631b9617a4ea533aa5bd4bb2a7e49d4a5b55cb9bba0dc41b28257043e012406593aea98718dcafe54b9976a530c5dd50a98bd61844a9d94b1295e38bc1f783f307c237745198abb14f62d245a390a916994d5ea57959b0fde27e46bb8e510d0a52fa305c30503fa182c0054d158ae23dd2305cd150df6139427986f308b6182c30385c901de4d5c6f786b70aee0db41b287a1008e0cf483b5357938a57ca305cd150df6139427986f308b6543c9ab86130b86182cacb95cb0ee252e441c55f183da07441538346ab97565c36395f114e203441b095caabe3565c6f795cba8aa52e63f894b929a54d5e22d85c901e203bcaf98def0d6e0db471781192b9618426f7cea514a9345637993570d6e1dc42488def1a2a01ec1ea86fb09ca1bcc22d86112a1e38bca57836d2be14d5e00583d51bde1bec27284f30de6116c9ab96190042033406596110c2252c4b0b86371e26397467b94a722295866248807b01e94d5e37986fb09ca1b1c248807b07aa37bc22d9619004208b49ab96172c37192ca87561980fa1bec27286f32a7e116c0fd83470746552ca3296172a1e18dca5d883d1036283c7d18a80ac2f57c4a5753578d8e54fc52a814120ea00740e586110c920d1ca57935729610c164088304ac2b21c421d550181e203bc7a8807f2a02025ab09c3b1073d58462f780cb14b9583e1f78c06ac1b2d7c42a8b62ac1754b41a34e65862e3992b04d4d52c0f3c4c5b35605973e2ee4aec8d4e84530d9c1b280470452364a182c80f0609580e1f78b46ac032f548028bceabff364c1b355eb9e3a2102af3cd77150151f6117836c9337192432585ef1532364c8c28a5c860b0c1431b81fd08b6266c27984e50da61bb4a3e95fcab8f0fbc5a955678fde338c4fc85a11aee2e6c5d28ac9173d51f6303863708b651f424185c9001657aca82d5db0fde27e46bb883d10725764a78878315922f42a3ec63708b61244af3800b107a559c5e38bd517ba2ef45c9950528f9559e770883929ce33140e98dbd06de571cab395d8abcf01ec31b86490c9617bc0898cdd008e03d48c2883d00160dbcaa595db2bb253c41a381d32979266e31b845b091a123c03d852513361b54af395fdabae1fbcafac9f91aee57ec540883cabcf377431b95ed0bca)) (q (ReplayFast.packedGroup 6 0x1fbc4ff8f550f72349c7f1563b84ce06d483d809f1bca130c2f850b9a1721fbc4fc8c692b26563e5e8957b97b62dbcaa1c7791e9142e69d787f1102242e2953c84d0fde58ec4fc89ff06064ccc63489472af63b5c40e9543086e563c1ba92a7166158ee3f789f913fe31a44a3957b1dae0d1cac94a238a961a4c24386e7144558663f889f918d2564cab1560f96ba50145af55a9841e398aac9c9c71039563e1d8963aaaf72f445d28bdb177e3d4c5c1550d903a20647de871f1a5a2daa067c80f019d46be789917310710b3e02f818f9e922caa067c21d0d2620440c780cf0dbe1b2437082cf235e575c22d800b2a1a2f445e58b5116f62c7c5db8b030fde0fbc18e89f913fe27dc6348915128e300c8e3829322be2fe49b78d5b0b0655eaa86d50d29c61e0c24487ef107227fc31b8c25145a3f6c6289573092a408c2f8550dabae53963f789ff184a4b94a7187831c7e2fe441c950d21f14b0e08190fca35f0b3c10e80cf0d921b7c40892c3091601ecb278637235d538e590960f16a54b0e10e80cf0dbe0b3c36486e11022116c1e994e324fa1fbca6a89f913fe24ec61292cd1c7e080c96143d397aa2c945e78b9316ae2e8c18e8f8f0cde16848eb42cf843a033c370800b043a20440c783d303fa1a4c06786df0d921b84a7284892a2a0b3caed556590e6491c58442cf9022087406786df0d921b841e981fd0d26063ca7287ef09121a4ca8a86c913fe280c612887329fa54441678bd116ce491c58142cf89121a4ca8a8783145a38fc41c8495040618dc2f585f3288e170402395f103a20a1416d80a1059e5592a88cbb72bba2d8aa7ecbd717722da49238b04a9cb122ca7286490986002c03d8dbd06de180caa585ef02265532a72c48b00f65684a8886111c5e17cc1b684c3014208ca1e9c21d019e1b2437088110d260f4c244951729c75814b2587832c1152ae3c18cc919b151f61f08b5a87a7087406786c90dbe20440fe845b2b42122c03d927d0c6e531ca6a86110fde38bc4fc89ff127630941e992cca4fb51f4a7287ef17aa2e045c9927d174551f64fc893b10724b343c18bd1173a2e349e38bb6a59b2f5c5cf8bb9278e2e3a77fc63714b320e441e8237846e57621e9c7830cde296211bc7831a69033e0c78811043a033c11b83d3259a3bfc00586cf28ce4ef685c87eea5c715cc26150b9ab7a27fc7aa95fb107641861f794ac9dff418434984891dfe045c833863718a217b2830c69321724182968cbf916ad418600583871fb218dc1a285c120c14b361e9823725994b3e0648b38a59b122c03d9641235d48a680f8b54a35f56843088e2f0c0617b2862c71f0f6542e63678fb3ab7a3f6a1e9c2371f6642e4b1f82370d261be42d690c50622167c9718e4107a54316b208c512aee3dd42b695a887a73994ac795630622167c4fc89ff0eea31a46bd8f552c62454c1e94fb3846e42e411b848b0a4a5684349845b218a002c3f789f913fe27dc5008c69122a251c6018d6f2412419c31b8611026654b47d98346a18b2f545ec911116ad42e636790b8a0ef2f545ec937116d937be31b8fd8846f08dc36695d70d9a1b9cade87ef13fe3094ac388390c1b2fe4a8640cf831e204410e869303fa033c11b860d0df237bc1ba8a992c8e46149664def8df208ec1a5845b1bba044c02381b92b9656f4a3387ef107227fc4a38c25241220ecaec8d35030a38fc51680410592085c2ae90c48c1b1a4c0fe860d0226011c8d78f752a5241dc83a85e90bce55dca88460da8fa311c1b642378d9a5864a8740cf902208740fe8237019e1b3c306860f26864ef2307d5bd2c951836ad0848b00f656f441c84f18c6e13c2067c237031e204410e869303fa48a42448def019d167e02f8b3c87a71c7c80f8f370eea1ecc3d881570a624b42188c05f16750a2631b8610819f08740fe86931022063c11b922909121be42cf8289019e46bcb1193bc819f3dd432995290c2208bc96780cf008d0a263b4947d062254a4144809b06da0f4c35c86b701a2183c3068578a877326c4f252298df248a4005836f19ee564c1a286530ae650ecb11425f845e097a914c45b0f4b52bc3f789f92c3624ec5ed8ba117224f1c5dd423790220874349845b090e1b3437384852a2e59320c7c811043a1a4c0fe845b013e02747ba864f031e1b7c36486e1098633c4a559229046e1e94aeb87ef13fe251c612839d25874b0c972d4d52a914b0e71f878321f220e431d92e48f4b027410e818f0dc21b24408809f1eea193c36f84c319e207f434994ab24521e94a7e94e3109e1f7c15692c3001548a624486e10d2637bc04e86c90dc2027c7ba864f03fa0db411981cf04061e9436f87a702e219ec22d94fd29c60a2caed87f713fe359c4a38c25241248a4b02964b1c7e4dcc5298bd116f62edca6a9196a957027c7ba809d091601f42a28285295608dc0e88097027e184431b964f9a3a20e4aa4878316a552ae32794ab2afb33dc00554ab813a01f404f87a529c534d61f08b66831f204404f8f750c9e08740fe8d35090e063c36784c31bba33c485cca3d2bad193e0cb94aa831f204404f8f7503fa087469a848709121a4c37c864f1bde55f432586111bf604fc0c7807f012e17cc35c884d21720a9c0e8557d890e1be404f957d2b5356a43f789f71806419c57295f7969a543631d8b489bdf) (q (ReplayFast.packedGroup 6 0x2f745ea8bc7164a51bc392836f20ba4cbc59f5455aac25152b2ac6f7061210d41ba95b0a8d72db41f0946aaca7167c70d8310aca31c74b26c6690eea173ab20cb2f03be2c52b1fc1031ac558ee5ea8e1b17b157c641e95f11c36589ab0fcb910d6a50145d0561d96ae0f9c5b64e9b972a2e145b88e9b171958662d08e1eabe32da46a88b52abdf2cf45d08b910d6a2d5460b8b06aba32e6c5e287af176957365e59565173d1f7e18587dea1733b843f789f913fe28046bb8947184a266490494f710721a146628ac9059a1cec40b802f153e2e7c5be90b91771572e3248dd8ab232f545ee8e99178d561e5a983e716d135166a28880aacf15cc2bb86c6aacb2f4c3d78bb89e631c7c798901ea9d757445934dd99bb253aaa9cc77517b51ad635a8b90aa5326fc38453fd8776407a1cecadf153e2df45e58a57160a2c849fe839caa4f2d943928b68a9572f745e88ba517ae2e0c3f7866f2955540630b8b8e9bb352bc6ec87ef0cd227e449d92cc9d333a6456454f9a9d61a24662953917262f7430b8bbca9d757345e454db89323052a38cb9d16be2e7c7248b48a4fb2f1cab38b8a9ca3485ca6e927d0fde534c4fc893b18d2407c96640b1901e02c2248d4f129d502c615b80cf03fa02c424886d900161b5c855848d00f6152c03e86d10db2116ca3885c10ff21ffc1a28a711ca250a496d88112c8218440ad8141087a027418654718b9203bc408947125a2192c3248a5d0c6e54a411592db2225535e72b8bc2a8e31724408953f01de266c1be93431a5e415c83386370c2255dc0ad8133013a0c3421a83a31036283c5048fa318c651c29a1c64f0231266e4288d8b1335415e5ed8f1d247a2f5a4cdd06729a6266c5da8b1b16c62b645dc499ba9a618ec5cd8b1716be2b645cf4491819e02c415b81fd09221bac4cd800a9bdf028482b499b8dd256e403e86eb08b6266c425837d100a17042fb8343068a0e8c0e9942925b620446f78bd117062d6478e8ba516162efc25092f7863a50726f7d4f9141e3b8476986891c9626b464d839c9337152c03e807b2156552c4cd85c10ffe0d0a4cdc5c901de37bc968864b0c92130c2f7811706e6266a6f7c8111bde362c2794def90221fec1a0942925b613ceb2596051fb21e0ca6a4491819e02c415b81fd08b613cc855848d0a964bdc2488def0bee20447404def8dea172440893431bde3a06a6e8e8129ae536a248c8512a4e17dc24894dd29aa534ca8080071735549e37a85c9100a0de46f790250512124297bd0ab091a01ec2a586f508b60dfc72892f70b821fe4b0e8263087a41ec7ff8610a5ef1bd42e488112b965594a6e8e8125ee419ca80d4d50c76001c5da4e51aa9621441a185c1100913ce06786ef001639440588483019e1bbc15b837d1ea229c427985c3241a0d240f687418132026c04b874089e7394405884831ea2033c1be84f303fa1724078807f06820a9415584352a0206d2728c0cf0dde3944005533397a22f6c5b78b591b931de46e44e51819e13cc4288d8b102256f4b258fd90c6e543a330c05f166d1246408883d29e2575469a80071d0102c615b80cf091e1bbc00580cf056e123c36b86ef0dd213cc24881fd08b6149403e80b10cc22044a9f8ee12bf656f47289557103252fc0ab83b30d0a269462b8bf920ce20ecac38a33157629ec31f90de9da72d3c1f794ea9ca3283c7d18bf92bdd19861be92db285236f2058c8511b16204477095fb2a4e3944058456fa852552c1a042b7901e033c36586dd0d261984244856f1da6170c15b93b0a56b2f445ed914316b14a9e02f8b3d1672450c59442b7a54e0df415b52a790a2362c4088fb29bdf409499986108adf033c2b793b08c1f49d45ed456f8cc2122406786930ade0df495a456f8cc2033c36e86931bde15bc40892a70dc61b2c2e480f10c1e559696893338c96192481184c30bdd183e36e86cb0c1d15be06786dd0d961b8c330886910223dd42b792d50c1d4a9e2e087ff068937be1b983450b820b62330c0cf0d26198440893b100f61b8cad08df90dca1b2c36e86931bde0df41a29591254d4b46aca85eca54f03d406696410c2137be03d954b2a9a0d1c1a080cd06e637bc308519b97822c7c5b38a1716713c7e5b383dd16a13946770953f043a1ad478f8617164e2dbc5eb8e5105e61dcc6bb907793ba1eca78fcbbf176a2c6c5b18aa907560bcc78f4a55843a2e32511d62917491ad65ed861717750876b0f8bd0819f203c067854b043a1a4c51186c90d9a1b3c6fc85c30d6a466c40890768d6b087451180cf0d9a37e42e186cf1da6152c34981fd23361b3c3099619241a1b2430992a7068e0ab415386070bda17ac35c86b5097e0b8caf88a5502220252953cf050fde27e463488112a19288e067854b0c2608743498a230dbe1b846fc85c3254e2ef45ee800b2ae62db4696956514294a9e8cd800b0c260d1c1d187f113f2280c6348873103a2efc8e7cb6f20662c2a8cdd573001542e68e7919a9e0b2e945b78fa5177d288e067854b043a288c7828df90b861be45e78bd90ef23d245b693331022519a782cbcf17b21de434986e72b123d245b6951525a1288e0678ed30a96184c10e869303fa116c5118df90df218b42e1920d04760a2c42692a721721014181963b074638ac5558aeb17a22f6c5df8b830ef23c142c4863f0c82) (ReplayFast.packedGroup 6 0x1a4ca74825ea6eb283c6b3946ea3072c5c5ce8b9f1692083ca9050b9a17253fa88acf4916d942e69f4960ea1532e242c48b709edb2c541078b469d032cec70b8b689cf72f54a028b8e89e7548435884a116f9033e067825f0c5609942a5845b09e639ec94092d5102202c423c8e8089e7033c12f85c30b7a09942a586dd0dd656e4940802525aa20447b6800b14da0dcc2794f6d9f42002a067c25f0b7a09942a580cf1cf64a042f54eff8e4a2d92067c25f0c56184c22d8e7b1022033c23c94a329561fbc4fc89ff18d2309440c94f70e721c94ad295ec9cf712040584ce98d961b5c24949498dba1ba4249488b96f2535c5da46fb9a7212847b6464f88761fec21a44779e262d8a182cbe51bad0ab659f8bdd07625642133d53f2976383cb1d42658c0e097e0fe80b10046009422a845304ca2044407825f0c22099c1568477060a1bbc36b950f0f3a002c37d83d3013a2522182d551013e027432787a119e20c1436c87a5ac2e1beeaad94c0860b0c1437a447788aa008c34986cb08fe4ec488a87a50c9e34bc7d942ad84ce1154012802308a6116c240847925aa33a415643d3828254b450e807910150ab637a82ad013e027432787a1060b42e49ba42ad8c2254b450e95770ffe3bfa133c455004a1844011815b08a6116c36e86e90dd61b4415695510926027409d864f00fa08cc67881fb06da528436e86e90dd61b4442583d306fa0d14aa680d307463b84afd8ed3060a3a645cf8bb90c76099a1e9d49708721ffc1e942ad8da21bac22a80250c22008c0ad845325aa11f41568477013a193c119836d09e511de37586dd0c220504a968a1d00f2202c00542ad8dd61b7442586fb204a17243ff888b087210f4156807e84bf11dc31b80b110220994012802303fa42a412f946b1cf61b5cb0b4e7b8926460c03e807b0dea07ec73d94a1aa9655340054e51aa7e39445ed546b8d261b2c37293b120aa419aa2acee12b1939ee73d9066a57b0df41a0425fa1520274050863708a6008c24084790ca617dc2f7825f28aa4af44285455900a0de408b52bd813a3b9408b425f8dea097c83350a98c6e3fdc85492bd1292460e36c96169293460c01280231292515436b823325b6002aa2ac45b296254fc249800b00f601f40fd954d0746206c5078fa311de4b3470d905d17894af6324864b003d460e01286e50d9608cc4a492db276142a631b8453004a008c22d848108f242a4a6f8ff70dea4dd482990b99a5e002a854c64b0bee568a7fbc5770f413bfe1a1800a9d372d3430b8b469ca32f5c5c18b95179259345df4dd9aa022ee2674c6d91d012526229802526ea585a23bc80f08ed1bee7a8837d257a07ec1a0447784ca07f40588023004a204423b86d11dfd11de37586e90dba212c23b849307a61ffc03e81fb149a01eca4b907b087111de1e987ff0b8229b400543d39eba2012182ce9b171d099e2d085b912d234fc495883d227e0d3cb174265816207f422d82651022203c1e9826708f611e4a878dd884cf1154407884d0c2204cc408802302b6114c22d89490de21bec67485f30c9e287413381172862460c23b8305294219a45eb4ce98de21beca9f884d2152531ca6987ef13f2586c6bb8c6904ce3fdca81494988aa203c01288110c22008c0ad845308b61a4c240847f129217ccacc864f222a002c36793bd242d252642694af2c3e586c3d2800b0d9e099c1d18e508f4b3d4488a8347027603d223bd46b17b90f4e0588265101e20440fe845b07a61b7c23b84792a1e1b4c3768ee1001653e466690b903a6531ca8a94e487a71154407802510221844011845308b60f4c3d286d51292193c678800b1502333666694c72a0933363f78f0513f235dcb028ce9107a39e4a604a8199ee57ca4a4c14100f207ec88a800a8f4b116c40786110266056c37b94550c9e33c46ee94a329561fbcafa87a513f253546bb8915150233349ed8e6512922ceaa2ac45b02662874a9695510b9218042f98117265e52dcaed94550fdd52de1b88342a8ab280c43989f91aee460ca7e8ac919d2570ca88532f86120dd421a43d388aa0094408861108a6008c34984810d921b840059115013a193c1198cf106da53941e95115943a582a674d4f11cf257523d2c6f72bb652ac6ee87ef13f227fc6bb8c69122a3094ae994f684cb203c05881fd08b6204467487a5265e11e4ae58dd90c96007c88a86db0c6e5154132956125f144564088637296e4452997c6370de21bec854d0a929751e96408863708a6116c349848108fe585c367932f0f4a192432594c3003d54167898b6ca987097caf8532f8c6e594ca8a9066a44b2044b0b4ce9902218dc058845b2a2e33a4369950508b62044a8b86d30dda002c23b802503fa3d4491294c328ca058c83d50b99dc257f4a7c81d32a2933a605888112a2e07f485c845b19d253c4aea95d90cd21c94ab68684a173204431b84530046116c85c86d52b621924325932eab6318dc00595b120a633da85cc45b102218dc37b90b90c92192cb27801ea173116c31b8ce9294657b4a5587ef217227e4634881d0a72206ab27cee52bf9545e31b869308fe1b243708a592a2e593aa37c7ef2bb55156a5d953f2c761fbc4fc8d7718d2206c41e8fbd20ba53c2997c01f0f2e468cad852258c6e489499786d30dda002c1b795fca65f4894b2a86d528aa)))) (q (q (ReplayFast.packedGroup 6 0x1a741a283410ed600e40b4854328d62044adf961707b613c212bc7ef0512036c37380cf101e204491482372b7a27fc7aa8c252b7e0f6c6fe820304ae1d6c34e871b0f6258b4a5b85891c7e2dea06dc0cf101e0a24408800b046e51ac1b784f30df2036c906884d035e52ecadf83db19ee0d9408c939b27c1036e1448811101e002ca3582370df2132c3f7836f2b7a27fc61295bf2c2e0f6c0c28cf706ca03e410183f10eb6036c5e88bcb0e3e14c206dc9ff1eaa454c1f88185184a27e46348a03181e1aac3588a9f14ae2f5c5c787e50fce19c433989f322f614c439a80da8eb72f3471f8bd285131b7c37087a7046e203c40880cf0cf6002c90b836f09e61fbc14495690eb6420c906807f181617142e694bb03de4de471796230a2a18442f293428eb7204406782370dc21b7c00587a70fde0a244ff8d2b13f231a42028cff15b62a6c5298b1f16f62f2c5c6878b0f121d6c5db4cff90221e9c3f7828913fe34ac4fc8c69080a1e0c3c6878f15be2a7c52b8b2116fa2e3c5dc875b8c2e39d48e3934d103a1c6c04783b30d3a23e48a481d305f241f22c5d44306cd13ce03e93a8851319ec408880f0f4e485c1b78839107618dc1ed8cf706ca0a2484187671c5e1a740fb81ef241a01fc11994bb0c22145404c4289907627fc61283db06ca080c41c825f163e2dec6de943d1605097e1b282030c6e204471f86b109e612545cf86030bd508de4078811019e4dd411b825f03ea1a747d98267a6aa552cb21425f901e2044ade825f04ce2dbc5b38b690e3e19bc3f895bd13f23c8c4df8709071a56fa133c8112b7a3d2212fcf4916d508de9ba880f1022033c33d87a70dc21b7c90b825f0d3a1d6c3b3899b046d097e0fb81ef102208dc906899b0b9a01fc19e93791c5e588c28a828914b108de408858b2aea203c40887f1046e27e44ff8a03127631a44a3887319fe29646ad826717a22f2c1d593d3281a1cb412f841084cf356c3c1878f04ce2b7c54f8bd71f7a1744696861708224edc656458b90223d245888b6714fe2afc51b8b6916ba2d6c33787ef13f227fc6128787217628b441d8a59093627cc8d6858b10b1485e90b95faa6eb203c408800b0dc248a4a01871b2b7a4dd47a48b2b01922dbaa01c6e70dc2033c34e940304ae0d94a61c3db2b7d52ee07785cca96f2f4c5dc90ed0f6152be5fc8b54a957188430f8e30a947531cb0b54a198d226fc9de901ea84b0eaca12495b83ea334434e458b864a24b2298c9f918d245ec4ff8f5522a6206c40c87b10aae0ed429886550b1625644ad88891432304aa4cc6910e9e4aaaa4bc77916a151aeafd946b0fe151be2ab855d13be3ba4516546bab7a27e44ff8c69137e3d54b0b95bf17f22d4c53d8a3315762d545a894e10cde407c2ab93bc89d717cc27585ec983f1c6c60f52298fde56f44fc8c692bf659245fc922916a527b604b89ed01320dbcaff499b81e2266a0bcc18302f1512e1d88317073105e60bc812ea857069460a53bd87660ed41c6852d21bd4ece4a78158a4cb575c90bc7f1064e27e44ff89f71ace31a448a8c251806485c9328adb15362dec5e58b51063a0fbc9b78bf906aa0a4c9b98207119a079c9d9929110354ece5e589f716a22fe454d8adb063a485c601936f26e623d43c589f9122a31a41f7829313fe34ac1d582f920fa2c0a932d4e31f1e28b471f93db14662aec5a2849f09360fcc55c8325245602fc0628d7115e5033e34780cea42f2c7c59095f9161d42e69b98e309ce739945e78bd5164a2d5c7c7820f07de39ca791c9ff1eaa27e4634881b17a22c9c5b78bdb05e64eca72ec6372c7538de7aa8fc29c2319bc3b98f371072390c5078a110b4616947748f551c7e155c41d83f7184533a65c18ccd96e2185c5bb4a81970612845d2499ba41a173244bc01b112d251641e8839059a58ac54f8a5717ae2df45c78bb90c2e251473a49498c0217123eac78f11111e9644488f505f118ae24d8ab88927146400f42b780fa38da133c83d1ab620ec9ed878f15be2a7c52b8bd716fa2e7ca0684a10c8a49944448e31077a384c81a426595be2a7c52b925917ad097e9db959e82372f3c5168bd48163116c12f854b04ca033c05886cb0dae1b4436c8ce9250212342de85c30c564b54012811b001607f61be8a6c823720444cd800a8163203c067826504be152c30981fd08b6204430480b10046114c15b87d50926170c90682670daa33340058a812b5a046a249c45b09261b4c72e42b78046152c309845b0d261b243678481056e5554a62816d1e4642e215bc4530be61b243678613056e120436786cd0d921a4c229854b0c264d94a259573068e0e1c1d183610d8e1dc43d28b2517b22f745b6942b17a91e963f789f918d25434188d5d510750adeac495630b3e38441884267ab361f9c3f2959704ce534ca60949917ce2f5a067c80f04ca033c12f854b056e124c90b950f129220443d25217819e0adc12f854b09260994309845b1022543c77095b5019e097c2a582b709261bb44088ee104ca543c22d8635001653e40e9816c947b2db41dd8b3e856f203c15b825f0a96033c3498a3d0c693c8e7a8954c947b05b49d842b7901e0adc23d8453004a1a4c067826504be152c309845b102251ac90b8f2329fe56f47a4960f147a1fbca8a89f918d2561290bc5f3242e56649de546b819e) (ReplayFast.packedGroup 6 0x2044770847315ae2a5c5e094e716f21bdc5e144739022036c77082570dda08ec2398aab15d62f445eb8b832ad21bde3f789f913fe26fc6128e3f145a4f6c164855d13e6126c0c2888d129e327c72681c107de085a239c81101b6095c3f78ee113f231a423986f70e4a4b3c4fc872518d2392c4df878327b60e3438446f793f231a48c986f688e727e46348d7708e61c946eb8e4b03a60e8cb21942d06f637f2239c9f918d211cc8c9c73b23251bde4ff8c2513f231a456f8a9f14ae2f2c59d8e1909321bda6fed06927a650fa239c9ff184a27e46348adf153e295c5e58e19093211cc31f8641238e305237bc4730c7e19049aa4473976e2ee45258ad308e5182e0bf8cac89e334b45b344e59a5a2d6a12bc80f04ae036c5e38bcf0dee2f7440896010c6e182ca638dfd09ca13c26fecbd5298e06bc3098f3318d237f2305cb9301b62f1c5ee8bd50e4a2c945e794ef16da4f7c59f860b1df54f7e52f8aa715ce2f3c5ea940316ae0dbc22589b327be38faa01c7250cce3e3c4d98d7718d24bfc5648c391e66119c3108076884b0fa42124eab80d6304c4ae8eaaa7c31e3425286a89d572fa42c68eaaa7a30dbc1b253cb84060d929bad2510e764dd29dec73918724dd65f28e74a6d749445f28982a6ab40c460a53498fde3b644fc8a011072187430d8c6913321e343c78983126d4a964fc89ff18d23864612898309323be293ec3db086d499605480ab0829418e00d9062a457165c2a8522992b2163290bca01133227e46bb81ab0f5a19942978d0ea293163433250bb81f204aa791c36f096612bca218a9904513be631f864117d2304c73dc61d077e2072106c20d0f1e50ba739c5390d093976501887313f231a41df941b103938666348d770e724dac6874ddd8086010435742579022095a515c2ed279514de29b881887170f0ca05425781b61bdc3d3838b17862c8412b87f1101e2f5c5e588390f1e36e452b8a9f15be132c4fc8a011ace35dc634899924a22ee47ea893713ab186c39c8818926f01ac609895d17d216349db8662854b0a9477c4425a81a4f4212bc38b1796036c5e182571dc21bdc40787f113f22f5c59089370c6e2ee431d8b9f13fe30942128a0310e62c842fa89d516a613c4a8785ed095e17142e58113008e18a4a9794fc93ab27dc60189ff184a083c357835b092a03e42f84425906e1094ad249379aee2e3c4ff8c25093234ac928893b14ae2a7c56f87a7145624dc6ad8bb90c82275404781d7041223e495249d58c82386249bcb8f1aee4944634893b14ae2a7c56f8837126e275467fc62126922072515cd77171e30e44ff8c250932280c439925118d2503449b8a2a987311bc39c86849457356c634940d14ae2a7c56f8c1317d24edc1d58410926f2e3c52b8a9f15be20dc35489d525ae11bc30f8e7a8717036c1c58b1f178224dc66f8a2b14a62a6c56d8d7718d2375c5648f331c96077429a8157158320e441e878921bd24de5e087f113f224dc515c80f17a124de5298a9b15b635dc63489bf1bae2b247998e4b053614d40ab806b1c62254c1c88c3f26e619045db43918ab64d7a1c5c25701b61bdc3c18391071620e44078ab314562c9c3f7847393f227fc6bb8c69184a375c5648f331c9628b424c93db053614d40ab92d687173b84265838a889735dc634942c8717203c3f893db13fe309451689f91aee36d4634878310de083c1068839071624dc0c2855d137e0834020888d1902174c225892c871711cc0c2855d18d201044468c810ba60e2c49645d38aba174c22684a6926f2aec575836f2859112e19283951572112c61c44739e922afa1c5c38b1c9657521c8c80f01b62c743c18ee10dee0e443f8883913fe309421294c08723132c5c58bc9152e2b5c52787831dc21fc441c89f913fe24ec6128a2d0f0e42ec9ed855d13e6061449891ad111a24b4640839115820e2c0378cac87232e2c5e4800f017a129c2e88eaf24fa187c2394257901e558c06d86f704ae0e4467f492f926e11c2212c8391bba1aa21c8cee1072216b477084cb0f06198466f8d7718d226fc2128dd71b6a3ccc7258c3f0a6a0a6c0ab8445125e24dc4a6806b010a4d7a6fec783136628b441c8ddd892a18dc278425784ae33fe5e18b3b16421fc44fc8d7b14f127563f889ff184a27e449d88390d5242ec41d855d030a386465642579dc2095c1c8cb1f167253d45e0425799be1e0c7708d7718d226fc12b8725084a375c7998e4b0e1259041c885af2455095ea5f82568a63077c6eb44f18bea17aa12bc81d1e66550211bc0f9025d036e4078811019e036c5e78bd50f0608dc12b86e72bae017c59f8f4916da0dbc279828909e248340d794a289e32f745ea8bd90e3e2e4c73a8bbc85131e0c133ca0f1dd2097e3c2952084af203c06d8811046e033c37c94671cba07d434e95d706e2590c9d7826726aa13cc1e380390a861844717952d07f6377211bc0db101e2044067867b0f4e1b8436f82372b12095c1b784f304be420c90694bb00fe302c0f7937913aa38bc28a90ef0c2217a49a1425f9022203c06d86e10dbe19ec3d382372b12095c1b78bcf17aa2f745738aa714be2e4c5de86170f0619bc41c883b0c7e0f6c12f89b318d226fc9de881c84af2f3c4088bd50f06445211bcbdd24ca39ca06dc80f1022033c11b828901b6095c1bd81f509e6)) (q (ReplayFast.packedGroup 6 0x269462b825e8f0b00dc36e86eb0f0a25145278a9715ae2f0c5da94e71da60ddc133c2671cea1cac73a872d0dee40124a2c0370dba1bac3748785080a25145898a3b15062b0c5be8b770e4a39d4a01800b141e2d1488f8fa31b7a074c6eb4945806e1b7437586e90f0a3b8423687a70a4e295c54f8adf16422ee40059375277a0df45828ac916a636f40e98c55135a30744cc8a110dee2512564c04d07de3cea293c46d0e4a1e0c5648eb9134a26b460e8043093e126c62b89bd1936284471f8c3f0e1239d40e08b1b1496149c57f4785971e2e2c58a95db00160df422589b31f1e38fc3c28b469cd357f47349601abda57fea0588389cd33b847348b9b29ce53044654e6988da39a45cf8bb92a9a515631d8edc9cd31c943c194551cd2283c5118818abfb2e245c295db10a957e65ae95db1e9155d65ad95ed1e91163e5908b532aea2da2293d15f29ca149c4ac858eabeb008c08b53cba7964bf2af9c783173d57b63c18b7cabb71e0c5c74015802a0f528ebc31d23ae39f2aebc90b1835574e1ee919c9c8f185c7235469863a0eac9e983dd28d1572e0fb869ca30f2d748c38b2aab8715c429055b997962da45a995a9164156d65dc81ab160956c60fa93aeab5b0ac40af807e98c3318409b55a3968e2ca47138af29ce714d4739559f8aea15c422c809aab373cdc5e555998d6a33a45118a5520a255324adc37b12b541963379064ab2f1f5c40c881d0e5e0eac5b5442186f61082ac8cbcd17822954759558da7a62daa11fc27d047d55d6ad48c271cf93db67b68e61168d55b62d4863d184553a63338617103a283c7d18c391412318c477846d18aa171c2da85bb0e761fa42d1839b0732051c0de94e8aab72b6c9678ac2aa8355045bc55558b9a29b41a281ed241955366ec8bd6aa832f045c596191735543eae294bf1bb21c949e98b5d21362d8aa68c17927c3013417b53b3938e206a99acc5d2b81266e03c899a89cb2e0c67484e4a54b197c3514c75974a288c6968b5e8de72e645d2918d16bd1a8e6968b6282371df43d48c7517d1036e3f486a2806f203c01b40b58c2e2f9a01bc11b01b600dc5e28bc10ef202d4378d4c1107102d606d811b150a1fbc06d803702362f145e08779254a1bc437989f918d220e441d863707b602d42fa954c816b2f245da8b8b1cea2044552403781b6046c37884cb150a00dc05a94d1000e55549124937a9b236ea05acae314b62a8c5ed8bcd1776534c5d086670fde27e44ff8a011ace31a470c8c2513323f549d993e1093224da01bc11b254a036c54286f10de6174405a9335006e386c8ab80072a8100de26595550cce1de40038bbf16162d0431f86410fe621bc4fc89ff140230946b78dab1aee2bac555823b10760b2401b888d10f6320402984a70ba604b4221892d28eb0cac344533589964cd491240b586f602d4aad950f28ea17d439787ef17ce27e43098c690b92171440d80f109060e8cab0c3d500fd543eaad8dbb2a1d556e2658ae314b62a8c5ed8bcd1776199c58387ef13f227fc5008d6718d2386461289991faa4ecc24c8db91d5502d62659335016a55565e88bb70e5e18fc32087ef17ce27e44ff86550c3618746348f550f761ec440d82c1052e2ac205ac37b0ef2001c3f789ff184a368c10180b52aa32fe45ac533595c6296c5518bdb179a2eec58386670c7e19043f789f913fe28046348e19184a26649d9849911122564718858d0c3a4cd2aa6d5e70bd612bc1ba8a991db61d02aa0cbcd102249d2a8bcdbb17b500de1ed820301f20d4c01b8b58a80f2044aab5349902256f2952c11b01b62a1437892a5178a2f045b2877910721de45da8bc9152e2b5c52787ef13f227fc6348f55280e20ec1f491cb1df14a969528bcd17a22d9c5db93490fde1cbc4fc8c691306206441c8d19107a186c30e878107d62ac29a4cbb717a2294c54d8adb0fde1cbc4fc89ff18d23d544c188190caa186c3d887811df14a96abd800716d62eec3f780071546296c57184cb254a4d24583550f979a2f045e88b8d043a2f9aa82c16302ca0d0aa80c7791fb553fe57a8d2d161553e65c88007172953d65d08007174953be05f80e69dcb0fe477254e99c62539689d9489181922fe0cc88bea9c70c5c49554df92220d6aa6bc5a1168d53163af83cb1069302600f8c088b6735dc6bd85b31259528e01080f48237203c08d546b8656338aa33c3751db62a64b235463874a103aa1ec3171661506e18b8b34a8172dcc31d8b7695832b4c6564257815a02a4332411b82362044b0088110236036ca64811b1022541c06d82570dda046c4088ee128162b6c54d8a5316f62f2c3f789f91aee31a474293b31c960ed4560540b81b6046c4088ee11b721fbc4fc89ff1aee31a470c8c251b6a377441c883d0f062b7c2398bb8a7bf40145be53b38e763a9c14d881aa6ab0f6c1b552cf815a029c56584a109b946e60ec963498b33a143f2940882a3023c0a8946293e70cac2dc4473a3263162156c6212371046e06d82570dda11cc5538ae7179e2f1c5c08bdd0cce20445ea87250f0627cc59f82ad019211ac2308a0f14223ba44e1811b0e0e20ec2ae93b30a1137f63cf8be5080d27ce5e7878317ba3d245b6837b089626cc71f883b17f2080c1ed836516ad1f5618a8dc48def18fc32091c718b238c43ea883a88e7036c12b86ed0476) (q (ReplayFast.packedGroup 6 0x52ec2e287ff0ff213cc03f83890c22056c0a083d7013e0d042ce92c08713150c34e81ef0a2a27ac1f7838882b7056c3088141013a0644186843c892327a401b801504be13ac0678811241a13cc1be8fb2802b00dc248837f0dde13ac12f88110eca02c43a085f726322014314920d002a21423a0cee12ba25734a6e95bd2c023ae4a7a449189d600dc12f86f50bf627a44088765016217142e580ef09220df4afd862909223d449068ee10c120d040e981ed0e82116424a84af20a256f435489b31aee3554af34491892256f49998007295d4146a6994ce93d313ac01b837313d2033c372899b09e6483403f9319297641441eb834103de4de40238515268541461b984f3241a52ec98c899b00fe41440f7869d0a86426a828c37326f2384408c49e9806e13ac12f837310221d9405889e90bf64dec2e285cb1b1629c431488512a5e4de470881191e464b52708c09d07f6337611992da93d320443b280b10dea27a466e94dc93d327a466ec5f72632362c314920d10a207c4ad749e9aaa6574237bc01d277113ae40886f72bf6204437b8bd70cde097c5ed8779006e13ac3728b270dc62e0c82880cf06e64154585807103ee01349bc811313d22efc2c4850d092a4c1cabd46f7902200dc27586e304be1bdc554d5bd295e2aa451d8ac316e22df46668b450e3e0c747084aa9ab7a52bc66e95bd1552175c9d5cbf916992aa65fc8b468def097c40895bd006e13ac1b986e324e61bdc5be8ccd10d30a2479b46f784be00dc27586e30dca20441b990512b7a49cc03893790226011c82a81f7019e1bdc38f8289103620641d18613068603d40ae861110d24c1c55485d72ae91bde52b8a9f15be2c84aa68bb9160a3d24876804d16d249c439b8735260e125426e894318d21bdc41c530786e617ac22c87f90a321454a21807f1ea2541421c450d8a1a1aa2939cbd314b62a8c5718b9104ce2eea828c811006e13ac371825f20a22e545d28b8317ae4eac2d084a1137225842ef80f91fda2d645fd8b0aa0a3204401b84eb0dca1b8c12f86fb260e56f4ae6866f0e3e57fc7a390510bae2e128b5d1d307b6528496d89b322d541463379051136631a44df901f24e61c2237dd5bd260e57347f680f90df657fa7f6d3dd1a5d1bee38f95bd0df63cdc9388a0f0b1235247748fed17311bee33795bd1446566442a86fb1366292c5498ad30c8652849ed53079742546ca69930689d7097c01b940309d61bbc293c8111ca113aea018bc90cce097c5ed94df0ef200dc37a8b27102217e4275953f0bd603e424a8da9136626ec6bb89110d0e074c82a852716b1500ea6f803704be500c5e28b8b0ef2587c3778b7910222f0c2eb8bb4ac3f097c01b86f5102217e42758ed30bd63d2408a8f2316c9586eb118a6ca807097c01b94030dde2044a9f960f800e53e45bf85c71775500e12f88112c1e001c5e98a5b15462b8c5c88b2328062d52b07c25f1022554c01b53cb9a5e03e49e55271a4e22062b05cb15284a2d72a6fc25f29be24de49b8bda95532c6c5b18aa9284955d65c78b1516ba1dcca124e6b83a639aaa6fc25f006e2044ab894df2aa70dccaa95571978a2f0c5da8e411735554e0038f3b17a5537e0039295a9a655c212fc81104bd3516250804d261e269446e88fb12823bec12591291a6213742998d44a50b2fec08194df12fd477e2368ac89b3f11b41a1834101a6074c6cf51d7839601227a3cb1b17322e245a684a10b42475a3e4d285162d149e1078e348453510c114439d8dee495212fc0370dba097c425839d17822edc5e58bd116ce1c947a3439d806e097c42595e104be1f24058803710961fe436e85270b8a184c1ce51cd835604c21cec39d230758143c1964a873b4b5424a95c5141e28547748873145a53f212fc0370dba3b8437586e904be0e7458f8bc1176e2f2c5bd8bd10e4a460ca6a800b2a921c947898b6706fa460c5ce8adb1536294c581844b009a250c4bb89931d0648ec88c8d4f07b605642398367129e284407c85091386177438685a904fa21628c1c5f7100a460c59c8a8987622a228c1c37d16ce3d1e8698b02873b097c01b86dd0dd61ba41ce8bd714c62aac5758b8317922c9c5df95691e8e53645d295eb0942477c37d8b0b11f6250407c804d1086136c91d83db02b211ac69791cd16813d1e2fb8c4d25aa03e424a8a2d1376244487e955316b13ae666c858f889626ca1cec0370dd21b74375825f1d723b842c796011e8e2e7c5dc863b1b722e7c31d84a116422b7c54f8a57160a0e74987846b141211cc6a74f47806e1ba436e86eb04be3ae4770858f2c021e0cb2580370dba1bac12f8eb91dc2163c7a3509bab5e18a43089343028206446974f478f06002c1be844b1e7626cc7a391829e77112c4d98e3f27b6080c1ed92da8b1f17dc96a84951e76002c6c58fa10b1d3cee3928783145a31b44d9845b18d24a5498c4eb997863b4c0058d8b0bee5304802425f806e1b74374825f17822edc5e58b8d16f62f44392846d128b426c5f2905c84bf097caef8527806e1b7437495f91dc21bac3d3950f141e3e8c77488e31bba1e14aba852715be3ef45dc95d929d11e165e194f127b5097e01b86dd1dc21bac374878517ae55a412f48cb91962e9212fcb9517062f242368b2704be2d645648b0a84bf2f245c18b9506ee002c6de81d318aa) (ReplayFast.packedGroup 6 0x23a28b5c6b32b3256b440895bd2c1621545dc8bb70cde2b4c5498a4b22d654eaad6d5992b59583e0fa9642aba32e345c88779170a21545c44e878b523a1aae6c1ef251d56b6ae695ad0ef25742ad6d5c71775566600a951d19121aca8e0c54b0d2d1acead6951d002a0e74acc8377100e487c8e08b9d14462e845658a8b17322cc4b19831707621de45078a1311de23fc77489992a764d3441c8d2722ee05644468c811516290c5c285fd15f6132c0718e27066e1f942e991ad03761acaaffc3170b423c5c507953b10aa474c477895514962a4c569815923a219c43398858a38354741ce9599243e57fc59a91c110a957fea8e839d2b32487caff88112c3e56f4b07960aac3f29546d78b02ac1f16841d883172c0236bc6ec866f2612407a6d7cf171b5e38a2b05c8551775580657f8f63160957fe5c68b890f5e2e42ad6cbd129b240148ab5599ab322044ad655c78c76571c42a55adabfe56b45ce55cdab9a2edaaffd5bd2ba321549d555cd9ba62d42ad7cb891ba62d1aad6cb492be62fe2accc39d2a3a5646005884b209d55d60fa837f251d41461f09050aa3b460cb04551191ce279aa7cc1ef188953a6a888bb8a9732d7c6e98b42a50f4a1c5c44e49a836271c5258a9315a62d8c7248b34a8772bfc9bacaf526673e9457d5211ac422e245c28b5d168e2be48c68d691ed946ce1bb837d07024a9a8aac373100541461d583172aa53db618e885698c331845c64eb992164962724c3e12aa51e165ae962123191d065c69155176d198618e8b43231a2bca1cec7850e8237cca018df31c8e0e745ca8b6f2baa48441b99332873b37cc723839d0cc20de4828800720011d063c287411c8f52e45df4df386fa54723a0c7410f0a2f445c68bc114aa2f34ac88a0f11de35245098999002a37cc59c8317076223fc56d8a9b14a64d346938b0301c645dc19b8be903c207648d94df3979a37cc40385f916f635666ac87e5135137ce75c92e4990f0c5c7234741990e1e1400a88070bf21d02643c785190e13ac42a8b9a990f53d431d922498c353e45c54785990e1e14a018c61177e292c5498ad317122d8c1f083ab1be62cd4a0d955315fd37ce1b988111c9131863c28c8718c22e545b795d524220dcca1d4c618f0a321c1ce93f90c2e31821cec37306fe3db430b839d1a5a283c50a890b10e6491c57995a915dd0e76834861716ca28dc55f8a7f16862c443339375041e4ef47308909121e31a44cc91c707391e1664387851be653a2aa9c0e3092f125c92c4df38ba22efc5b183ab17122ed400a8807102237cc5dc846d1d3153a63c294e9176d552e18e892d1212215a8aacb6716720c5c8aa8b02a42348445a04785990e1e14a01ca5509e11e16643801529d2201c2fc88112bbe543c50788ef0f0a57e430b8d1f2a960eac1f08f4927b6500aaa5cb5b23422da2a95c0cd06860d14aa595aca9d3321c8c1c81123054a369468fdc990f53a4643951d8702002a643c015190d53a600a8c88819b03340ae80f4a9bf0e6c4aa817f0b4232b2a50d0fd161d51560d5906912462654819841522ee19949a68fdb074e0ea41608583182950ee40895faa80757b454f8adf29d130863f48c2106854fe640895f8a7bb2cc49d4cfa5165531869d4800b06f240043338c60a77336bc99d533596b62bd40718f7a95d3564c50789550b422ba45af44f197a22edc5b38d35160613c4415918c98c341a46308b0b16de46745a04c61a0d23994ac989c7141e282450a88ff12aa318c43985a527b64d3441d83990736382c99a878f051e231c63053a9972a2be45ae8b2f2b2620ac8ad534997922d645938b8323be2c2a7b6cb952c422be45ae8f6d260f35a49234e4996c62ee47248b4ca50f2e147d28b5ca4bf2d145a49455169d3d1e5da8b770cce3d1a5f5c4a10b122faa852d51d172100564078014a137044c9bc50519722589ca8e500196ca2cdc5c58bb516020f848ce40cfa50e16d200ac037002a414437280cf00be2ce2067d051006e005480080cf176e097c40895bd10aa2fe45ce8b5126320dcc31493a92419414612f801517a22f3401b8bc10e5e2edc8288b3900be03243778a1116f63d542c493490f61414600a8bd104be2f345e0872f006e4144377837f10222dec5e595bd0b12112c92f5051802a2f445e0825f179a1cbc01b90010dea2c7c40885fb179656f43b2942501622d9c2e285cb00aa184c31480ef24e215ec7208bf909f62e745a884af2a5e2972800c01517a22e3412f803720022ce44088bcb20a22f341d8901f141e3e8c934805f0dde2dea828cd391781400612f8015179a00dc4088bcb2b7a2f4438f8b8d176e295473a9271141e42942c48fa317822dec6eb8bf90dde074c82a8b509d732edc5ce953b21aa38de1ed93f893a34004b054015802a00dc9d889d09a731b9402f49e9a87613724e8c03713d2274462685f7002a097c40887650162172c065946093a300dc00a89d104be24dc00a825f102254fcae895cd2a5603245078ee9000e2e845bf95bd1a7127a612f803713d21bbc3a0c8110e821ad47288007297d27a612f80150cc3167cab180070cc11d06a9f8e511032583c5088bc516f22ed471b8bc289e71de45ed44eb8ef22f12248cb9507132efc5858b6f02b72d040a0d5d52339005601b84eb002a033c4cd86e50dc627a412f88110922))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21446d791ed2a6e1bec28395c716c51bee8aa86e310221beca6e45078cde478c3f390b716b2141c58550b78ce619c433387e50756185c40e8a0f142623bc6a48999278e34ec7579619248a44fc32e80b9269642da939c66702ba18dc6f78fc5223654dc36e927306e64b6cae69135046549ce78994b916c541160ae86372c0e21d48228daea4ab08cc0109052a44f203c4285045a08a057431b91aea0230dfc80852119d8a3b8c7b64ed7927631a44968ed71841460e6f08afaa2d306ac913504582ba203c6f78fc50c6e446c8b48d2f032e364c2b485771e0a34bc07c92db06e647b42d090450bba25dc63484e509424f2a822c5a101f21ba42ee8f7112ee072c6348233208a09447ac51698c6e50ec8f685a11a4a3c4c5a1511ba7ba2cd2822d3d3294e20626d7cb5d272a0572600d211172921d643a8bcf24aa21d48b44acd9c2a2c0243ad273159a203c43a8b9d171a587c5e84875901e199c8c188750c6e446c8c186670cde21d4600863723c6545c30b8daf2bfe1de45834875864e21d4374904490eb203c31b832710ea1b74822d01d001521d65e494bf2a820ec443a501d90960e0418490450ca6066480e4eb58fc22ba67dc87da959b49cc31b8acd15362edc5c68a53173a168418b90b512aa257c4c98a0f19b6467c407821d20da2f42566d2730c6e2ba45668eb5223736ec5d04eb59d6a2b3431b880f126e4fe46dd8bba9d6b2b34600c6371b762e42566c327101e212c31b9365159a30045cc8ba51446446c005857b06121bac75a4c01a43e0c5c31b85a1274e2a4c5698aff177e2ed407190b507621fac4958977120a25a489f8337180238a407e862104b54e9e18b884b0c6e4fe49d384a117061ba44ab4acd959a30b668e8b48959b30b457f8bbf169a0ec45664c2d862e4fe45318aeb15563c746168b58a7f31684724536590962e14ad7938300154d7e3b984f0a663006c00f801d1345312e3b98b8e95d349cc5748637101e49e2577c3a5062e385450b8aee95d32ba462553098a92166a8f6cf1316bd2ba618b8815064e47b42d08a2315d22e628f6c327138e0c5c4958e4911f647b2939c15d179e4954407815d17ba20440ae8b93062e2e8c2d0892b14122f3c5538ae714be2f541d8881b07164f6c8e9872d0e56437a92ac66f23ed45a68b48b92a33f039430c85b6a2ff1ccc0f08c52a2d32ef45d185a11c9245fa87bc40528a942c61dd955290ff1e2c43f50a5a2f64cc25f5c5a117d5426e010909a883312f420c506da17a495203acd3b00e93aae85e8eaa9f33347c7cc4077a0f201da82ad15322d140de05590b0958b0dbc562422986de08a2560ca9315811e9605587a4842319cc10849ed813627b2804c02529051e1e337878688170c5c2054e67862a399a623c22f188d3fb618b96129fd7153c8cf4c8b845e322a294c84929890e4629483909fc70dbc6f14fc38ae654d2518c52926bd11562e19364856b11545184039856a00e2790cc131c622fa41088c0c9c930c5c30b93091e2d1df605480ab082d08463be82110d5505ce0b9813682bb203c0ae4831a8fa2ddc5ad8b2d233a2bda415c831206e34ca3a0d51b17422c1ca6990f68d672d8c5b484f116b5173e5b583e1214913c638e85ce84cf1f8c821859882bb05746f98266873b34b41c4c82b248d099e00a839d071205741b988111c92500a0aec6b3073a0054403904d1006015c3a095cd04ce212c40884f117a22f5cafd8ac51fda415484d85e7008e07dc0ae88698d2e402422c44f18d660e7400a880304ce212c408904d2b7a13c452a8bb7179a2f2c5bd871f0b1249c2278c39d0d66413400a880304ce212c40887412b9a015c79084f117762ee45629055213607dc1448869203e184c1d18343019a03d4308807b2b421dac34b4f218d660e7400a880304ce212c3a095cd100e413402b95bd09e22b1482a9379213607dc2f3804724e63c8430b886921da49c438d869702bb568423f8f5100fe0d0c0ae8f3182d61842790caf916e22e3ca858b1521521c7c7e189df13ba3de44df944922bd2b160fa9643155310b413944f19006212c8268aa884cf2044af0881129d22044562861709e200541ce874110222b1430b8e4904ce2da479094fc84cf1e0c7a48a37157e29fc1334e49aaea557cadc8d6929f92b16afc8b8c8e831acc1ce80151006413402b8389080a212c40895bd0e822f445558aeb177e2f6c5c1800b17ae162456295fb1c9254841018271084e0d92724d5bd1dd2277cb0b934d1a4e1ee4b1c863f1fc51d06359839d002a200c1c4884b209a2044ade84050e8255ac7248a4b15262edca0d8bbb17720ec438f866f203e3cc45628feb141e09f413d827905ea25548d688f69c93185cab5958507620c5c5078a1111de23fc7aa906d01c60cdc88685ba8e8300541ce83890d66200c425904d171a2e245978b71076220445c88b8f292a56aa1c4cc4b10220e243a093f91c922bfa9fcc6172b26283c5088a091426285447789c3133221cc68f917714b253f4320866f0f06063c41d8f4929c60fc455f8a7f0b462fa44a791ad22d709f47264c4ba7f22e32474d3db171d1aceacc94dd002a0e74a8e86b306fa5664ae8916b1446201c5ce8ba10ef22e645458acb148619ec2fe881109962e7c38f866f1e6e284450989c313321c1c384953b22ee312c13e8159235a) (ReplayFast.packedGroup 6 0x2d04b1f8b58a5d31b9c97456a797ae2f6c8328bd08a0f141c5b256a58d9a171ab51c1ef0d3930f63838c3d2aad5a865ed83b1167931260d09102946311146248a30ad3f14d4297865cad3b2f5c3348bc8ad3712c422c51cd969a2bcc8e68b42ad331a6431181d302aa0cdab4bce8712595a5644491d8ad2744ac3ee4237892a134411b56919972137ab47c56d1eea1a5c93991a0ad1b1a3c0584e63969a398c5b1568b8e3a4bb2b44cbef003d5a1e35c8458a69f4d3c21a56858786188ab41cbd5178e1c945ee5681844a1b02161cb4d05862cd2b3fc1a9082159f622b86bcacc7598c5e442c3862a0eec1615391844e0c3a4e6c1df074a0c5c9c842c3939a0b0a85bc5891326277431c86630cca24d431e90b6a9071dcc7f453f9a9062bb49fc567b941e31a46a481d5210159e65cc8b4d15fe3db4505c3ab14162422b3bc5fb1ab959d67328a0f142a23fc43996752b8135a61ab8d6928b9141e5da8b01169e141c5cd567587760cc29d3c5fb274d0e5e3718396ace71d9405856719c3a12843f28bfa9c3b128410781031c3a39f2b37c4c12ba159b6622913303f201f4245566b844e0de46278fdeacd315b422b95d0a823504453656678e361a5ca9f56659cc22d52b31cb6f164e2e0c5df8865161557b61bf95ec89e319a42785661971258dc5c8565f89761af2b2ec84b12ad596e11786c0acb337fc00e565796923e642ed56558ae615dc35e565385aa0b4435f42db85ae0b6c35f55f9abf22e42b27cb7f0eea2df2b26d5d1012630ec35f564985c21e82b21cb8517122d746b08b46ac77012402586c2abb72ee45e995db178558ce25a908697df12ec5f7562f8702089417e826aac5b211c691561f977221545cf561996e62ddc5bf8e4116f9584e7138b30ac1736bc57f5609803e00744cf56078fca25b2affc6c30d7a0b7c3d055fd8db208943615459a8b241d2afcc775171d57b640384ed04e157861bc8fde8d672d945b486690d65576e6ea8b7caba31b0c57686bc8adb15c42b686bcab8f1afc2ba86c2ab7357b45bd55af8cde1c22ad6c44b13b9566e28a85509dff41fcac383e71dfd557e15981feaa2f009489954d787b6210a9efc34300fe4f760b1843ea693015c13951a18b8e1a5c2a1807e9f33535c5a44e379f322e726d7c3151c292b2671b8b6694ab4edc20845c78d360acc34b421d9ee62d420aec21d02ba18dc46588110b8e4e04b0b45c79022057431b88cb1b5e212c4078ffb2b364f749a4955f0b8e2954802954c8b8f552476985c72a2e4f7c8d0846d15922c829eec8cb1b5e0874425815d0c9619241bb8caf02ca17949ee559b919636bc7fd8c6700154d265ca934917a13c0659c8b411e022cdaaccc0e3066d059618083f902c955d6aed8b8caabf2e348028b8e93c7295c54f8adf1829268e5278a9715ae30524d0c54f0ed5267e02580470be525f64f7897d134626344f589e3133e557c4d0556b9dde2c2a7fdc38110963fea111c2ff044609c2952c61729fe06ac95255658fc61f6416a830aaabf0c5465253b98c2e4ee2aa9c7251675550608a8d92a007297408b9002aa6f185c59493b915e554d640e881b2a9a1c94a5f551d85fe09c22e3cb4f169a2d1483f85c6a7734ee470b551795ee2c148d08b00a9eb038c09850b1862a42c22cdc50109fe15142cd54e997122d8c57f8b35074a3852a62c6e506fe1beaa53cbb517762ddc9348bb8a94b2364597549598de024c697548381220c3a7fcc3791ff108de11b85f2a8ab2ee45e98b7d160a21945905449979a2c7ca1dc71d1d811ace5b586b316c91a7e0f9869ea807038c9bf53f985aa09c29eec09106d14f2e2fc93a78dde20029cac04700920da210ec7ed0439059621e843702ca06d26cfc6671b3d13ae2758854a6cb23bc714492987ce40ac6a88be91df2304c50a81a9077e24a29a5d5bd108135062d08d40a56f1d647f2527380f601e43b5525f80f207dc52052418d3a02c434c52258776448a175c3e305d610520edc5891aea1ee2028c8771c6201440ed824ea0b7128482d51f78dba071285bc61d0c3635d2822c619034e197a43cc8ef1e2223fc43c501d808600fc02092fc9f3353d45cd4f73a94a2d627a3c81116f939b61bf86e52269365e3928d969c6f4adc5b248cb82ba18dc4088a58843b08745d18bbd179e3d8c8fb48758c2e24ec6348f73278d1bee0fa95cd0cfb09cc13782d10471141e0d58f6d1cda00d210ec87502ba18dc28386fb0fca1f9c40788cb1e8e2edc5c68b9d043a2f4471b893b18d219f49e38e751782116c38d86970dba2044acd8bcc9c6f25dc86a95491c6e20f27a3c8750a0e1bec7a3866f1b2e2044ab24f4790ea141c37d8f47243e20447704f4790ea141c37d88cb0cce319c734cb9b169e374c5da48cb8df62ce433792408df7057431b86fb16725524912880f17a22e341be8b9d0b42212c90f895717821ba45bd8d9f08da0e8c74c91f08df71bec4658daf82ba18dc91248cb9096203c0ae86371b5e3d1c90f89570dd220447348b832ad2232a7a3c15d0c6e30b4407815d1b5e18dc2d0901d18ce36bc2d0815d0c6e322437586e91e8e185c92f831d12be24ac4fd895519b6326c50480432ab63e6280ecb591a4a2c2a6d7c8112bf91bee0ae86370df636ec59e46fb80161bac80e4507ac12411443a92732236203c0ae86670c6e)) (q (ReplayFast.packedGroup 6 0x17a4409949b0456184ca1a881f16de2d8c5ae90fd04ee39d240fc3e706b62424487890b18d235bc4919265103e2aac5c18b0b177e373487b481f8756207aa1acb4d16862d641ce8af29f5303442f6813d0ca13cb63688ddf1cda497c644809d02220c2c79685e3186244aca1a41938da258ec35f86c30ee21e5ca1181110bc61d9c74781928bc704e47d441938da21a5c25b8ddf1cda497c644912b2aca21142f18193234d178e08885f70ffa178c245807b036e54ac0cd4f2d82221aec118971b290934563c986d10d2e34543cb879525d6114c00f86c30462370c7968df7022a5c6e0cc8d2eae335b3c36887711912592a796cf2d08f617f2b3cc10f027e34bc068953301d6152c03f55f19f6e1efc975540984062e641a586d119122d8c012845309623d2c34b8b1b04621d5c3b382b9177e0f9ca04835b02062bfaa04c3e702862ddc5cc8ad31526292c484890b1276248c5158d511ab63f4c8488be91336304c5c485a1281148169d1880706fa2d8c6e1902ea1c32bfc5cc810316c60f9c5698a9314962e243628923141e28ac6ad8fd30d460eac30f84a8a05f2d346a89091176a2efc4088bb90e4a59e20c9d1591bbe07bc19e963b0326574400d84b70f2e594cb4941938222064c2f64d058dd6085234fcfd90c6e313407c90e12b26184c7d3920501a61a7cb968d05205d43865079731142942365df8b0b16b22d045b784d922b503ce2fb80f30b92172c2a5848d0046114c8468117032e17aa079c5f721c218dc96a8c4d01965184079845300f61232870c5f7100e0e047ec502f9cca57041d8833280c75c8c41380628d3f2d2c26cc92312163f641ead0e121f9018e34f83d52e4617dc40383792e5e018c10a88472e324c647d3882f08a6123403d80f309b218dc40695f0905f17bc2f581972e351a7e1ea97230bee1a7c2448481105e3e9c81781f303d601fc0768a5ca05f209434c482f94a220bc817571dae3a408ab98c90b10e65cb234fc3d52e464c64528882f0d3d5caeb958b4cae5f0f542fb880706f25c8c4239719101a3ecab96d72921fa5cae5948af322b62d0ab90c5f72e415ca659a8b631cce2d32b93d627167a23645aa57258c264c62b8fc83b10672d841f38b4a87ab5c8c1ea882726310f5636c97230ff61bbc37292b32e3e5c94b938a5110660f52b93c5f72e46211c37787fb0db24acc08981152e4e17ac7d380f12e5234ccab057298a9a11f405893950ca23b6c0508fc4ae4f114c6e3804b0142100476d57258dde1b6495986e52e3e044cb9292d5250201ec31780f31f4d5c9636c9723108e5c6431b883f901a56f441f90052bb2210241fcd35107d4ace2fb92b2ae4717dc9d39019100a1b9436c837f06f25c86971971f25674acc626571f8bee5c6cb8ec09f032e371c96a571ba046045c2e480230c5e1232b8cc6eb108a4062971c5cb28c2032c0118c4d25c617ba031c9c51956241c065811100c61944845857704ba4f02b8bc6eb100d509e3989426ae2b07dc03f57138d2e1fe441a5711844e3212b87c757228d5c360ef872f25bd5c2e24d849f17d935b64258d6cae13110c25344978776125aa34c6d9100550ae36c966a9bf72d24a348b5e845718446fd813d012a08acb1d4ebf88ae14862b685208953103c20882e72855003e449893f0b4244fc2ed8ebf001e12a2b83c27104de0c0c0ff57059b422f841fd8c3aae0712c423d84fc9fcb01fc3b08fe4ae03424432f56ff97662eac5d496fd800e2ebab7dcbd9179e303c5ea56f98b422e5ab7bc22505fa09c2b7ac2510d855bce25a859109f95bc66768bb2addf07a410f826ea91b12c4a4656ed9fbe089c62743df85ce0f7c89c56859aee1e7c63486691e66392c7399684add71b3434b56e986fa420a821c7e30d2e028416a96e90fb11f8e34b90430fc65ba6277912aa7130eec1f38e1724b24e2450a56e787ce3ae442b56e588162cfab71c6490bc657fab70c6cf22695af6b5e8b9298372d0c5b28af5063a306a4e8c9d117215b7e0fb86988def007c37b56dd8d9e4baab6dc9dd0f75272600f801b003a27229a8c73526a137066e08354adb31b6475849d193a22e52b6bc22d1d461fec1b256d1972a2e44854927098372d7c5b496d118355b567b492e6ada72e645a68bb916c62bfc5da831d1eda5b4633492f2ad9f1b2435e56cd96ce2dec9ce8b1ea94b52945a3562188b616eab04d6212d9552ae00d9608873f04dc0de839ea14b45eca5590a4839f073c11856cb97122d74597914f15f15b26107824c8473072c11c51d5970613c45e44723910238c442e91d5020a4b2a178c2f10e461ecab63c31524c15b16113947ea777010c01f93bb151547564448c0d020a4752b61c043007e3b2454556c18442571ab5fc46d19c55af65c0846d178d2fc65c48bf117695aee5df8b4d17722d8c5da872528d15ae65a683dd16c55ade5a1939d16895ad65db8bcd17a221f45e556b3948207cc03f535b8c7a4d6aa3cc8cf03c531fe63f9478ad630e9c60949fb8cd227eab57c6cb2ba1491601f8ebe82eb185c2d089f913ee28046b3893b1a7e26647ea8eaf236a44fc922865d0cbe15540ba811f03595ab6a718b2aacf359e45df56818db65a02854d0a91721529ea538b88ad572e247578b98ad530aac3ee5267956e499c55952038072480a6d4cbc91b522f42b1fcba51616) (ReplayFast.packedGroup 6 0x28e4246807d0a8a0c2ca7687dca4332d2c5cb92059ac22d828c0c6130aaa28ac3688c8902da37d47d3931901de03c452e89c51bfe28e4855848d1bbe01f42a2965906161f743b8971f214f192c968442b8da232240b68b63169a48141f38df51f4e4c640778a5d138a37fc51c848d00fa1514185842a94571b4464486130aaa0cec0b685f724ee28ac2fb8dbe945717dca5c85f70d4228ac7d2cfa5169128ae30d85fb0bee0f9c6b08acb1516290c58b920f16e620f432a863f2112248c5078a2b22720b9c77c5089809a06ac788890b1ef204bc95684dd22be260407d8443214d40be3b88fb898cb42446324fb98bee592a731c02521f536fe8178b6298cb20cc41e4c59804a30062299326867705b43688c891ce24e8c42285fb0ebe0f3c19d882d1a6655942a285cc8ebf211441a875f14921d7407885cd1016009424645558c2605b43688c890aaa300411b880f274621145d485f91bbe316441a83a3079e55942bd8b8715fa2d8458c8b75263640ca62ccfb90bc650e43b88a3597f22d2a2aad089046d082e6008237274617e40b6880f0da232245b08ba715fa2e1c8348a8f148e2d2c5d48acf16322dd418e90f708da23bc4858f790b6a3984956936922be46b41058dbe846f30042aa8a3517661b446448b6115fa5bc40b68b4b00aa2e1c1f381ab1aa2356c41d8a8f148e2ea45678b19046e19944c9899d18d221cc40c9301082a1ce41608928846f18dc5678a47151e06ac2bd8ef316ea01342368583046e284c49393011df20b9c20a42379ade326c11b84da946b15543688c8902da300451a881118b2283ca7f95c515d6298c5558b6f16b2354431b90f717e6139262cc90b1ef231645758a6315562c2c5938b6f16b22e54b4e92ad063a25541159369235a080c1058c6517d22e0c13b857f22bd31665fe890b11de3e8c83485d11cc62afc53f8af516ca2d0c588831d04560d5c10180fb18ca2d6c2368f7b232a31642da80e10b460902731d069075634b4a1a839d17f2282418e90fd14de2abc6318f130306356c8c04bfd96ba0e7457c4a358da23224834855502da28d44858f7917fa185c3c28b5d12420eac6348ce9902254d25fec55502da30045858b2716b22e54730820318ca33a413b804d09be195468e4a35a0d2248c3c28b59172a2c2c5938b6f07be2aac5318aeb239e40ac1d38d5b24ad1e1630b878515f115563688c8902da30042e887a714962a4c5698b6316362bfc5a68b89177e0f9c18e83ab2422187c2aa891712460e6c5158fd91ab605fc2544555969a0c7457f8ad31526242c7bc8e6326d2080c1058c6516ee2fc402684db09be28d42aa8bfca4232d3418e8b630d463c4c7a48a0f0ac2242c9b4902d158143865c48bf10b6941fe5b08c759ac22d2a600c16d0da232246008c75101e424457e907f17322d8c9088b4ca0ff2bf4834907f16862d7c60d831d225a1254a0e507fa12230b4837d211169531d63688c8920de31d49ba506f8da232240b68c0116362d345df96d30f26438263ad0691a9e2e94b14906e980341a47d4880f06be3cb463a8c010b42185c837c39d16bd3cb65cc85a1171131d67cc96430fd216842d28acb15162d7c63a8f491e26283c31f8641121642ba68ac7711e912bb65a183ab16b1207e83f8b588ffb2ea45d9872517590b6e5508b9684ef2e0c2368bc8832703d40b5883482db05b4b6786d1032600940f791590f7e5c6480c8fad188905b624a816d0da2064c0f7869b1cda37fc0128c891002138c6229019277e13043ca943882db064c0f791590eae1c6c36895cd06e629040b68c890ffa1efc7bb820304ee2ad40788fa684ef05b413b80f10b9109de73682db16362d348708bbe83271b440c980231e5a09dc6e1881f21d241bc25e85fc903f2bb40c987bf1a2909de0c98277097a064c13b845315da1b4434b87bf1eee080c38d8845092a3cb4644921905b70b6c40f521995da1b440c9827708a61a5c3df8f7728122d3240fcb59103e2e9216dcc010c2e39d4a1a82db141d09de36896cf2be209da7d4d6f9170d3cb657681930da2497c534848100fe1a5c54e80f10ffa173401c834295db064c3688c8922aa3ac46fa827708a612c425d86970ece2bb44cd912b0bc650e43b88deda12220e2576c1930da23ac48aa8277096220046fa85fc903f2c2c5ca95d50b424a1216dc90b045741a473041938da239b40c9822b22aa200413b881f0bf60b6a40fd3bf0982178c11895c685b71b44736822b22aa09dc4008193191217f427385e305b650e22f1d6531bd909de99296ce8457064c368963b1cda3224115809d04ee178c08782310d7e0b6e3b8964a84ef08ac04e809f108a064c368963b1cda497c3b3807f0d2e121429f84c1225a1b0c1189679102508ae0c986d12c7639b492f8c8904ee0b6c115876700fe1a5c242956f1f96147e050830a85b71afcae38797003509deb6787952d5d08ae368963b01d601ec42281931cda1aec11583730462047405082db01a204f428f9219102508ae35d80eb108a39b4368925f191234441a1815f21ca03441158121023a0b7497c422b89823f0c050856d0c220c2c40987451f95064e368963b1bbe064c79695d100362bb425b96532d261c6c3ab87670e8a1d6407585211d6a08ac3fe85e70686057c068422b8da203ac25b8aed1916080c6448fa901f2))) (q (q (ReplayFast.packedGroup 6 0x349c6ba88891c620e9c3998625082526a65c3846d17665bc4b0389a8923343a43c2cfe10d851d2e5f084bd044e1b3cae396c51f1a58ec3b48f892a811bce79787ee8d470de471c468b8fea30cc6eb4661a5be4bc2272d0e9097a30c43658ab50396094cb36442b8b3201f418543119aae241a153c04906fe0dcc40a8237054a1b4464482a7062210ac152816d0da2322440895c4885741a450a8c6910e6353c330842b15f6483c6e28af2885741a440a918d0de62d0c2fb8dc486231a8c57f8a0f2422242c21542a780920dcc3688c8920d2205415282a718ca0c443518b4d18d24932188cafd05630e745b042a780920dfc1b982370da232242fb8c6480931b446448e7100922ecc57e8a1d16c1012615888110da232241528e71054e05b48d384e5009217e43c287a714d62f2413b969d17ae0c445b78b0b035657545c18aab14c62bac31f86410f164dcc5f488f51232316c2dd858312de25cc60e88b510e61d2c11d868b0826246e1d496b08d170bdc14c82950d15246645c8b6f161606acaea8aab14c62bac06980d901c204dc48c85b512e621cc1a183a3239d24664a787e90b4646b413e83a1123226643328583182614241d3891a94d739c415888110da2322415282a702da469c27280490bf21e14ae28a0f1f4629ac5b28b5b16d211b473c4a719e6a2072535ce710da232240b682a5234e0a9c27280490c7e190415885f90f0a34b41f083ab141e282450988ef18c6266412b8a1d14de2c0457b846d0b6a16ec7a487e90b4a0e6c8a88398943b05b473882a70da20a946968a1510e632248d384e5248e01223c2cbfd17290ac673884e50da232240b682a5234e0a9c024863b234e0a9c73884e529b21b44644816d054a01245af839d15f5012631b8b63177e1a8c5078a09075623bc4858c63174e1e145cc96ab01a63d243b8842b068a54ac1a182b121ca5bb43088a6d004201223c2c8ef07c22e245698a930bf243843f287e91e92356c1cc82c729bd139673882a70da20a9464484e517122d745ca8af90356197c9f3899289cb1b4464484770da232241528e7124f2139449d88ef1326283c7ea92a514fe28dc836456fab6a2da2272c6d1191215bc8f686d1191205b415291a71ce20a9c93c85f90f0a28742368b5b15ee45a42724a1d96ca2c048b487d68f0b16ec069883d07b63f646978fdf25b62a6470394108adf1b4464484770da232240b682a51ce20a9c2b787851e2629fc51b8af516862d7450e865f208a25e4507906c945708b46278364943b264c634881d1a9e0e8c1ed83411fbe4b6c69781cb0a091e162e88b0b177e2dbc5ac8b950356197c4ca88ef1a923abc03691b501a603e424a8345068636647518a6a8adf0d2c7ec42a78da2469c738816d191217dc1538dbf0da2469c2fb8e71054a32242b794d90c762d7c1ce920e8adf1b446448fd9054f15bc1538ba70da232241538b610da232240b682a5234e286c2fb82a718ca42443c2865f03562bf23c2c9951e2220f41ed92db1a5e08b407c8a6d01a628aa305ce6b026110ae5b18b4d1eda2bfa153d1a70da205b4644842b0c161dc43ca87970f0a009400f8a710bee29b42df82a71fb51e1650d85f714e258ec87d822d1fb5182e53885f71436182c35f86bd23ae3f0c2608341013e0d1450e85bf0c21182e2fb80250d7a1afc22984bb0c16194c53895550b7e0f4c308460b94e217dc04e8231054e16fcaaa442ba34e17dc50d86d1085659f42b693ce8857469c3688c89205d0a960b686d11912184c19d8dc306e610ac2fb860b14e21e1415282a7205e012635f86bd045a115c024474b96162c9c5df8b6f1d2e2e0a153d3432a6634ba152c33b06e605b4215860b14e21b446e185f7143639c46449091172e3004627822d009229b40788813225a1e4c3a584570e320a9445982a7068130061b992db1a5e08b407c8a6d01a628ac4558d3f1e7928ae57e8fcd16c11e1619d837302da10ac3058a710da2370c2fb8119292a0da43ca822d2cbe0122305c33b0adf1b44b35442b86760dcc73896f10da2370c0b68c892dda15bc21585e50c96311c1b4456f8da2184c19d83731ce25bc4644952b2dda05b430888110ada182c1b4822d2822008c290807d0add182e1b9816d0da21414b2c822d032a4b6a282ca6d01965042215c3731bde3f1496d8d2f045a586c0119052867705b43688c8906760dfc10a8e71085617dc2aa8a2b1a3a52fcb7885d10c2618dca95861110221414aa6950f0cd21c945088a15138621cc61f870d0f0a158413d8a9315a6182cb5d4a2b86760dfc73886d1042a10ac2fb85552de20c74644906915d6298c5558b0b177e2dbc5ca86150c3220ec8158771110e080c1aa890b22ae248c819883b074e42e22aace9b16b110ae19d837f1ce205b43688c891b7e10ac283cfa5168510ae3688c8902da0cec1bf8e711b7e1b441bf8e7102da322421593331ac22e6c5d290d31b2e2e5a215cdd316bd0cee3098555067605b43688c89145610ac2838b6f16b230046fa8fa7263203bc0788a5d138a37fc8558ddf18d6429c5d94c0187ce46c2283c6d11912460463286130aaa28ac215918118021b44644816d0b92171406984790906204429090690a0e04cca7d45078a0e41a46a78b9f0e4a37ea600c6d10b92171492b80ef180258ea92bc16d0da232240128dff0b8a) (ReplayFast.packedGroup 6 0x1e5400d45d5965239942ea892a98f312d48394bff863a2d22566d069159a2dac91e9298959b2d0c63c87e917fe2d7c5a18abf14fe28dc83487f113fe27dc4a38c031fb634746ad822b21fa4dbc3b8902d0c6e080c07c80c5215e22342f9849519ca2d6c56686bf0daa2c44103804d10ba111c26d4ce5a3762d84408943e97ff2d0c6728bff0bab300c68e85d521f933965a18c7996c20c74834881116d2337c9ed892d16ce19a45b28c738d921fcc4fb8c031fb61dc46e04c6b99f243f2625c4c31b8e30ee011946098131d5c0014c07839608c2577d21316dd2b365b0881120d250fa52ecf8f184e27224f8c859235a110c2dc49efad8a1d2c1138be1187606541b449ed86f21b94b7649eb807e01046b18a7a859b20e4166883c933f1b6402f498d82ba2d2a48ecd2b128e3b3463c84da912f2c841bc8b528d4f0c9c1d283310d4e2bbcb20482396c2485458c46a7959a2e2a352cc4b172117c61be8cd68bb311b457b404b86e60d0a022cb9d16a235845db403b8bee12dc36b8907004f422c2cd401fa0fa31cc8af401d8356199200dc01b0122007400f8d93004e1a9c022804b0075090e30f82298e56206204ad3511825012e3b88094808b0114831801f003a006c02583db15ba0fbc8db89ed13d5012e00f801b003a009c353804b104620ea01dc6a51075009e00f801d0036364c048802713d6396401d40a3ad3e16d201dc01f003600749ed8dbe804f009c44b804520c608a412187f7140621cc4fb8c0313fe30944fc893b003a007c00d804b123a028c01d8d93041e0f9c956835b1d261f9c3f483211aa2263441d86af0c6e17640c1878f13e22fa444185f110b222a424d844302164cc42fa89ef181216d489c82ed227908a60229063004e225c00f801d00361fbc4fb8c03133e272411489ea9393083c059499fa36e011456e9062931b36e43c6855d0d61259e3f383190636217455c888d0f1e1aaa37bc7e90fca3bb441b8c068d4b0f6c1f38d96808b302402296450c6e18eca5589f0808b009c44b8c090036007c00e86a5260a31ac3f789f7133e463c8158c0313f231a41bd891d008a028c01d8091063a2fe43b8902d131a22244b3809523b200dc67286f68d4b46dc6048027112e007c00e801b0fe627e44fb8c691806259c4cf918f062a1a949b4801f003a006c48e80a30076203c4088c6b139221fc5fc46a5a36e302401388970fe627dc4cf918f062a300c9b783ef0d49267e604801f003a006cb2383db133d263600f801d00360114048878d0efe1a9ca4786f68d4b009c44b87f313ee300c1aa835713f2007c00e801b123a00ec41d8d4f1ab61dc48578095018a1a9c352892c92fb06b432f48238ee241d2201c3151ddd009e604801d0036007c201802712fa27c431d8823107125f600e801b003e012c52e898d0bf2395473c8f2f1ce25abc36c941112f93cbe00e801f0036297479e4e79931a007400d801f14ba1ffc79e4e71803a007c00d8a5d1cf1395600e801f00364e544c68fbf003a007c00d8a5d13de364c0488c6f236e038c6048403004e17e49988589123a028c1bb83790486418c0d582f3009a37ac4588f111eaa251c4918995126a4e7426e8e5525ce198c3d6829f059a0ee496b498d803e39c2201c01b003a007c7978a5d13e226341218403231e35846044f6d862a5b9a79ecfab003a007c00d804b01221b0c0ae498d8122007c00e801b008a339c8318403231e017c8db837d00923cf437486dd266226347b689f114ba50427b6c6a70cce083c2508da7137225847df8e1d0fd22fea79ec091003e007400d804519ce017c64491b699cf1bac6734ee3841e0c5408196711dc6358a79ac5fb1ad9100e79a8ffb1b2602442014f359b260244200836c94bb17dc52e4f2f803a007c00d804b1cf21b44a2c4e9787ce0c5424b4e7982ba3eaa738c01b003a2972703c6cd0d8137d62d386751259267e00f801d003620f46a78637133e27c26dfd3c51391365e1b689ea8c0b1714302845895ab37d4402433b9ef2352491d889517d90c461bf8048846f0c445d9815d09224cf41888bb3092205745df8b0b172a2b545b78b27046e2f6c428917519422e0c5e4827710c90c465df8ad516b236fc6cb8e070da2469c188833b0b91381e3508b270ba22dbc58583e7177e2aac5318bdb10a24b9c8ba8ca112462e0cb3185890c7e42226dfcdbf1bf70dfc68295469beb201c37588509b7f2efc8468ad49b2f47bcaf249c58b96152c7d34311977e2b542fb880716de2d646cb89c5070637d42e5816d0a960c442464d979ff60dfc8468d799ff6578a4e2c6d106760dfc7fd908c86772c2c0698b59164e0cec01180ef16820e0c18a884b203220045d285fb02062e0c026937f040643ea19dcb271616034c5758aab14c635e419d8c89177e2dbc56a81ab138a2e0c02681311e2243da6bccb59164e2c2c5a08383062a212c80c8801174a17ec0818b8329b20134096937f1156080c69f86c315d312548404239847209ca215ceb5085650e22f1c5e32ca61e5c57445e98bd2065cae84c47acaa57440cb85ee987f03842db4c0186fa4b6c67b822d0a0929ae02482a506e6082a50ec46d0b1235e493448658b1221948af894b1ef221cc4ef92e7106e4e72312c37f0db2201c7fa80490bee2dd45d78ba7170e59445d6880d1351104e1f08c93269a)) (q (ReplayFast.packedGroup 6 0x17dc401800b06e60df46324045908a200c4078429008a1f8c1b98fb714d6306e5d48b7516322bf45c38b4b23be2eaa3f1c845008a200c4078429183641bc1bb87e2a0df2ea48378ba716ea2c645998afd22b70c5c652506f965e2d745c48b1515f2348650b8d8922b5306e690938315fa41a45998b87174e46745b04045908a2004401880d101e10a42fc8fa921224a641b98fb706fa29ac8348c1b008a41bcb009470a0df3ea48379470a5332114407800b100217e4942cd212706319293cc0d1012d470e8e18b36a2db0c5c5994d25821e011a3f1ce650fc630265c38b3317522bf45ba8cf916311f8e5948b4f161e2d348b68b45194a2d1a277ce612e5510a636e884510021f8c36e87570d320aac0e9869708b62114407880d1812200c13081f9208600941bb84291cca20d430985bd1bf217e427790911f5249e469280cf199e2cec3378b389a4b2e145a3950b1a4949e657c8b05160619bc06747e38eae211436e87e31001410e3f190430d31495e2fc86d7096e2fcc2bb8cd082cb02740b2524d8dbe4ada90ac3671a86062469952118fba10b43ec4f4596421c9458e4d8f8fde363c48943cb87963d12907c301292119ce339892d03861aba2ecc5d915f13dfe96d8f7f18dd47b659193711641475e5bf8b7d28fa48f23c2c7850d79312632f8c490cb9473eb1084fc9e2b18ec598459b82063c5476242af86fe07d4b6e8273055e166a779c45b2ccd166e0fa9320804f009c2f5456b8bf21b8c77984b7186215ac2cd51b7804a53e20c9c33f032546c63728eb0a34f3c44098518f86fa4bd2524c3c914921f349ee83428eab05745d944ef8dba4564b758d8d09de138c3f187d90d861d54155906303f1410e82182ab06153026604875718ce211436e880124be1f8c821830aa3031e9c85492eca2d303ac04b47638ec65b7a8abce012ac94546270949ea20f0f6c6009602a1f71f3421f50f7908e413a69ec2f307560f8469e8ceaa1cb1d14883430d887210fc169830ca1c31b8c7f250b990c61c622b9c573032e006a853c3712dd942364259382a11717ec7cb5089900e2014374885081d304bc09880b901d141d6ae386c321f655bca8b5063804a00848eb86b70d31414e0c5818906d9411e36d83791e9f214440140959246283c7a7940d0129119642c8465182540be18e92f31cc13f863cc90469f9b12fcb2a92d4803f0bcc4db871b003d3f0e02486ef1b3250c41138f71032a07c420093b505c257b43604fbf96fe2e0c5bc800716f53e965d789a917513e761ed95e09f133fd402b4d03907a03e41bc8d029e7b42444b54f2f96be2cac5a18c1715e925ae5998b61174e25ac57e4e118b120072076c0ed012d23a60ae8baa8e2f1904b4a45438d2e1c6c1b995cd03ea33749bc81f71b86455408c80970bee179c0ae8459104a1c5c2a188690a46319c050823306ca0f6c5d3815d06e62eaca7988e91cea2854144887329f933761b99379013a065466e451b8ffe17dc03886cb02ba1fe484d8dbd1c224de404b81f70d26179c22c8d330a364b6c73cd39b087934cea8281b48a37510c1fc851b0a224f244098d3327bd39c63c783f1107539664088f950e313956187809d27f1371e24392e899a317bc2f485ea988f1a6434b81f7091201fa3b7c7751609189662385ea85675954ae841639022058c04c82b30e9e1b6438d87110d7a12545c38bb317522e9c3128747172d0ace6e3816306f60d0466882b30edd371e0b180990e360f1c3a888110db2342c20f94310746371c3128ba89b8f424493b881b141e352488e8d1d2cad370683c8a4e8eab098cb7a43ffa8be1af4acf95fe865f098c21f4163879202641bd871b104a058c6f1834101d6032c3aa8a4928a2370419783ff086e0bf41288cfb8d7e571c3d043ff831633ecb26432f887e10e4128931d0d7d058e1e4837b068620941e4809901ea058c4068dc7065e1b3c1ff4dc787920dec4068343226a03d41ff9505065d3706407854f03ea074c36d8bb10fde27e46bb95451d4e1a343348b7d08da2e3a3a9c5f30bda12dc301471583323e722a7c6d9141502661bd809b0a9a150c2a78f4b297602643ae875307920d040f480972d361164a2f87151292282e4238d0a8e2b0dec1e4834103a61b6440787148e931dd45ec471597621ab65d48bad0d5a2eba04cc09b0a9a153ca5d8f4b06f61c6c04c83a30e9208840f481d104d61d9438a8887141509ae36a830904d51d2604c83a3013615347a5854306f6025cb4d8749067e015c5548dc10daa4caa6e0c71b0eca282e4088a0a95530dec36c8aa91a15365ea21943094172ec43f789f918d2206c5d94099813615342a7854306f60d0c1a080ef03d2025cb4d845914161714a2f86d90c01025e04b809894170dec1a081e9068603bc04d854d1e96153c2a1969b08b21714a2f8d970eca282cb35881121222e5c6df8d1d169936fe6e98b4a9417026c2a68f4b06f6150cb4d854f0b8a0d0c077834103d21164a2f8d970eca5bb4408871117621afc10187ef13ee300c5058b969b2f0dec024860081370dec8418f512ac1026604d80990035282e5508e3516951d261bd8343084200e42a685cc8a7b1e4c03e87490fba14f46cb422b941608aa6cbc71911664aea6c9c2270daa4aea67cc0e303be0c54777806127b108e6375938300ae08e41384ce58f2e) (q (ReplayFast.packedGroup 6 0x38c5d78b750b721dcc2c4845b0d2e1c6c3d889df1e223ba409884cf1e0d0c3e03180d102ba2e9c49d899312e622d44b78f550dca018c87b804501a205747368bad17562ebc5238a8f159e2d8457e8b7516661dcc7dd81ab0b1238448ee86630e42376c30c855d030635d210fc41d06f20c3c10f809715320f6c406804501a256fa187c06301a2057487b86e5061e0f2c5d3430f808a0de47fa805704e20c3c16991851f1a025a1e5c06301a205745a590f701a20f341e5806302ba2d8459995d315f9107606890f7101a01147d943cda98a0dfc7c443cb80c60344142c15d170d083603180d1040305745d341939fee1e8404f8f8081a343dc3728063008a034436190e92bfa2f84101925700ae203415792131fee39940c98c4503a6203c10641939f02027caff40d1808a1b9425b80d1097e3d7c02b8e5506f253b2088cb5d165e0e94b048d891d59034625b80630dca12f462281f503a6402404b8203044e0894129942328d24f0c71c8111101e20a4413882520d2399490997130326122c6bd891500f603dc06882010266516c597420d832635ec5c3820195fa2ccc2018b4a832724244908e932e55011e4a1858919264342022c7a7108a10a402286eb0da21ba440783cb050a011c2028caf0326080440685f71dc242441068bc115362dec58f8b03173a2ce45e581df009a0c5c26290b529c627ec4b088df134a12749f9824f04961e7c15e87a4841b203c1428845008e32bc10085f721220114368880d08523b840c9840507961ba4375820d150628ec5bc8b13158643d45b98af7165a56e4a718f6f1086269447d84a5225234c477d872721bd08363688ee1079a08345cd94e722110f365988f5b2211083636886e90dd61e9c18b84c51256326c4b089a52ab6387c92d88e315f6077c02683170cce42d449588df1366269447d824f041a1a248948d3105f211ac6084193850a011c1bb8845101e01143758429083a0f2467083cd28523f5c0c94047850a011c4078845253217946c585f7170d179602286eb001514a6788812e898b0c5c4af443d89424bec70f4285850a0114368880f17550a164078b4b008a1b44214880d0796203c3758284883b211402286e908524ab2142cb19041e3b841f7902e840348bc023c80f008a1ba437584290b5a011c3f18045087a16b440786eb085221141be83c9149220d41a18341079a07ec0109416808f10f42d6880f008a1bac2148377079a011c10083c91fc60d04a8295cf01e9080602380450da210a44068ee1087a21141bb83cb101e1ba437584c504060d94829841d10e220d45d4916d0e363ec44794047901e16b421e83cd008a1bac214852907920804522880d108a0ddc90782850da232bc1e586e90bfa426c262820306ca0da40e8945307b617942f3804700363d94a0c44c5898a3b845d4916d125a26cc3558e3f2b723d6c5828b21194a2ee2262cbc1098a2dea294c845008a10f41bb862f195e16b437486d10dd620d4294816b0bfa426c07a4529887a0ddc42280450c5e20d4309880d0796203c37486d108523f8c77085288c5f20b487d457586ce49541b24529975245b47d880ce887b203c02286e916ea203c21e91df16c2203c02286d117561bac23685ad07961ba4214884515fa306c1b98dbd1b3e074c1d18ba7197652cc81944c596722c7c0198b02887b0f2c40780450dd610a45d48b19166600cc57e43cb887a0114374880f07961b443758429108a306a21ec0450da2203c1e58bab08521bac7d4843d16660dcc6de909b2822072c96d880d07b64f6c5d6443d901e2bf402286e916ea10a45d486eb16321fa43f281df087a31540308eee887b203c1e58b86879b01f403c86330a51064e7f18a49032629321e5c0450dd210a4422882f0aea32bc1e58fe307921d7a1e5c80f0aea20bc4228caf0bee42444068377008a1ba436886eb085210f45cd8b73162e2e7457d8b9f16620134af981df07960fec1b28203186a54821e5c575105e0ddc42280450da21bac1e684c5148a0f2c29485cd106a01fc3e693dc8797294443883ca898b1d7431788350b9a3d84010958a887b169c2d48ba916ea2c645238b3315fa2a3c5678bab03be35121e6c82f0aea21141bb81650036203c65785f70c9a424402286e90da210a42de90ab0f7a20d41e68a45036a11f42a284c50af21dc43e294d708791ef63e5875d0f7a4a042bc4575905e4a642fb88450852011437586d10dd2362c97185750bd618dc4068a588aeb312c94080a10aea159c03e875d0fbd4a6640780450da220348488a58a50b040455c482f808a1ba436884290dd61f94942880f25324a9440690690bee20bc24a92b716a24f6c5a952b7975641a43f487e5256e30649ed8b20a56f2434612906e905f17ac2f7882f032e408c2e552a596be2d2458b8b9d2b5224346128eed101a57ca942c80f008a1ba436886eb085221149429299254a2cc4956c37d1afa0f241a1875f8b7e1d7a952c0450dd21b4421485f71f425c8294cc7e90fca2dd458c8afd169638745d55285901a203c02286e90da210a419397211696203c02286e90da21bac8ef928516e62c5c5ce8b9f15f6077c026820f186a3e3a942cb7516322bf47718baaa4b72c4c58b8e1f163d477e214925aa0df39f458c47e398122d2a022c845101e200402285f7250a203c4228801008a) (ReplayFast.packedGroup 6 0x2afc5b48af516c62d7c31d967b1fa621fa132c5f7101e3a54484890b18d20eec40d8d5107ce099439294c0836f2d6440f8a3314f62aec5a98af3169a2ca45a78b4516922d0cafb86690f161e240d58bf50776283c5098a15107a23fc6a4899910e60fac96288952232197c20b9373111a1874718885d03c20a3418c8890833757dc41c419387ce2caa09fcb2b1662358459a40d181a21dc499c837903250346030933906f20e04407933d0db2200413680d105fa006c35f86bd0406088412c84b11002203c11b8851027e13843ee871b276641a45078a15121621cc277413f812e04fc2e285cb153a588c0db860707fa066a17ec4b50d820974280859510a109b603082fd01a209b217ed33906f24cf436c80f284db018436c880126720de41c0880f267a08dc42886bf0d7a0964136809f098255bc61d426d803659542b684bb1f961c6c51c95770b96184c0699593081628248e185d51661034611288868197495c6cd406180c23fec030815d01a20bf40658bf32782192c67240cb82ba032ca1590691cca203c13682e520021244a878a0f142a23bc47f887329d257049c28b5d0c2e4cd2136c05705fa032c0ae942b1cca1b64407826d03a61244a878a0f2cea23fc8c342fd82ba032ca1590691cca203c10184912a1e283c50a890b10e60d54b9541c9a58e380c15581fe81a3203c06580d081eb1afc12c87e081a34004248950f141e2824b0286690e4a034494380f517322d7c9dc8b3081eb23bc2d089552d5a506c99d93a881a32be457f8af1190e2bea030c0cb02ba203c03080d101ea411ca9f82fd07ae07241e943d7ad3a0d7c5d28b6f2a962d620e4c0f7039103d60688061101e54fc06580f503920f4c07b82fd85fa2c1a1e9cb5d2bf23d2217ec76f1e922bd20e4cb2b237e3d2207bc0e3081503d6a9f8bc92d3a2e54585835f168209dc71140d180c2032c407953f02ba21442e7849122ea543c5078a111f463d54a5380d10b121ec4afc91bf0ede4ee48b7406180c2057436c838101ea0bf40e480f704e658bc02b801b0c962fca07bc3810042032c0ae86d903fe01e407b8ff500ae5bdc761801a85fb0e040ae86d92dda10ba0e4c06102ba1b6432484bf17e6511c0e440f587020bf407a8433084e01840ae86d9285610bc99c8ff52dc60724aff801b0bce04fc0cd41c98bca057425f811191fa1af207acd2302b90186030815d022203d20c9c3811fb5044601286d928be127cafe86c3044e064a07ac06102ba1b6407a84b10bfa131421740f58d86089c217406182ba1b6404b96c10442310435f87a12c92027403084b702321da42174061901e057436c96c104421afc3d082d50ee2032c02b8e5104e209b4b35838103a6399408881c90b9e40040308dd88197057436c8311267a0dfc06580f52caa5b8caff85fd09da12c4767809681eb032c07a880f02ba0c4436c8eb110a20dfc1e98611282e129401296ed0842152c1ff842e81eb057418886d909160f5c03d80f509490f4e06580cd07a61296252809687a7032c0ae86d906fe0c4401296ed07a6027c217945f2bfd0f5e28a848a81970574319802107ae202c0658d99099e05741bf831116aa2d4c5a685e50eea3fd4306c8551691133e0ae863300420f5c40580cb1b32034c99e880f062254fc1bf84cf1fea15e44778d490e820fbc5fc923d2bf255347578b9e8af3283c8338bf929b257e473a8f56899f203ca9f85fd1ca2133c507881917f21ad43ba8dd8899f203c7288fa3294e23bc1f7954520ce2fe431b95f90be6185c2dd849508da133c5bf43d7901e057418886d91d6221441eb953f06fe0e8c19f842d083e50c42178ff500ae3944138881b0406283c504890b18c617947ee8e3502663ca2217d06729a610bc31d84f99eae4eaa217cb4922222e7a1ebc63302ba4cf436c8eb1101e0c443b2953f06fe532c7b883450746366406980cd02d20f5c03f8aa92c5e107c217805709da13e47fa84f520ce18dca6c819b1036006c507851311de15442bc86130ee21834b55463382ba1b647588311101e01f40f894cb1ea22142030c775106213c4934806129d118be5b98b9b17322e7cb288ba08bcb2d4c5a78b4716aa2d34b288b448baf48f4b0244cf9ef248f4aed44c586f24ce2252c37f17bd122e245967d0a41127e25e86bc891715c43d095c3013a59a2214c6631e4e3b1220ecb750bae2eb21e6c31527110f2e5fb83bb2e1a283a019c5891c4e24ec4c98665034e197431f864112de251c7aa896918ae2b3c5478a470066013426e915f1752110c22d8469079624fc79c877912ce1ec460f8cce879701ac44987812c710c3e372948085e32c6c0198bb4843f2b245b7420d96de2c2c5ac8b41177e574c5ca41c982221acc0e48bdb17ae47545df41c9acea5432068c83116e1008e10f8023101a0342011c02500463fd42fc84af06f217ac2f781972005034603180d102ba2e1c02280630dca43dc068815d043e39b45d58441175a08343f48afd16662dd45d78a47151e2b3c5b08ba701c616243b981ab061e185430c82f1116224044cb8fbb1dde198c07c81d30c6e072434d42f18ee619bc7aa8c251386376c1788c0f093e38c44a6913b03823932187c1ab0b12384462d8995132e3c446ed84cf02610836372806321ee0114068815d1cda2eb45d5830f041a2ccc57e8b610356))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc04b41178272025a089c113012d008601081168233008408c4831963e2c0c5bd8bcd19d62d9a352cb8d0d4a2742417cb1916ea457c57e482d964e4fec5c1482796162c9c6b88b8281d720443a687450e3603ac44882c315fa4244b788fa92aba20644138b911b762e32413d091141e20b447789792c250b0e448884510221d343a2871b2de22ecc16186a30bf220645088f55105d0b0e3a688111122211407587450e365bc440c8a111eaa0b0c1c0904d105d0b0eb78881914262664428882727962e1c161883116c2384457e4891908a1b943a2842110222e9c3a28811110f2ebc5d588718f5e2e5a422c81101d6210e02f8b32905f2ebc5d58ba714ca2dd2416ca131332197c5d3419383262ca2413ca5b15462b8c5ed8b3d160e2d5488b8b6b21622e42161cb3515fe2d8c07182c29017269c7608b5a8a871b8c84541d183de0742075c75101d65ba4408874d0e8a202c1b994991e9d03ae3a688110ea21d3c3a2871b1cda209ca4c92ab0d2a20b47a8834301a603ac2a192b52de220645078ee911de2e1c5a585b70fca2c645d58baf0ef23bb2416c8271e9d20a65d78b1915fa2d8469e8b74904f0df41b9880b975654045d747e38ef22eaa3afc43f0ebe10e23efd3d329511f5630b8e268f9b23bc47f85bb221a100a07bcb35177e2bfc07b8b888f971fbc6dd89f90c7e31a46938716827b04f404b47c5ab9a45a41a147bd8b42351a2d7c7e5103216bc342475f85a64f220bac2cd02e91d7614f90ac8e8334042cf470381325b72326c811175d08d60e582348c67199c107881d141e28547d18ee910e649447768da70822103c2af81a91df9183e75c8fae8bcb2ebc40786b48bab184c2e245cf8c2e4f1c47792b88b3b18ec4b4893b11de351c4c98fd51fa60b344be456f862a077c74544efa4b20eec81d44ed9c2e3a5c3098702899f009425e8918894b1b5c7b28d9a89175934ae3965509151246a2083fb0d860acc245c363284111761e3843488670664b26442f8dae032a216c81103e1108603183fe882f201c9d8815d100e5a342e2920d101e201436e8851078a07dc1a044018bf64222087c6a102ba10042fb85fb021e57ca200c80f0d4205743b881f1047208ec200837f06f208dc3508f5b0f062a7c56f8a57112e15bcac38b691d2e3584a2e80d3173e24847d38c690c263a02200d71703e10ef68638bb6830303443c18bb701a2539c40795690e4a1e0c3b881f10dd6018411c8b6703022e742fb81ff100e3d6c1bc8bf516a23c7c63487d484731bac1c0801910960c242fd823901423ad20c0c0d10f0601841de81812b710ef69bd8d6116a106060688783101e18ecab494e70e4a1e2c3c48181077a3d6c6fe83bb17ea20f474c8a1307d611ac2668999156206a433143bd8c760dfc581844b0356264c32f86632232353c30e84cd07d62ac41de8e98830318ec392818116720dfc2258d6112ee2d442f0930d1a9d06062028bf5107a283c1ed8f1f1a920de422e410f81a256e440794e72ad207c477087830f1a1e3c0878f5b08422c12087c0d12b7212843c7878d0f06203ca73956903e21bac770823b06fe015c58284171ff62da46b0898316a6088c0c086af04063dfc63792db021e10020c0c63b1dd23f540c04421894208ec20b9031080e060652b8adf153e18ec6a78181232e22247e983eb16a642345b441819f46352474285e10302278a20bc63b141e352477485e121021abc6a780f916a6225c101935484db17dc97181ff8bee34120f8c0d100c2203c3b2826d0dde02c44078e472a7e07c40ff8e372632184c40c8a0f14223ba47aa953f2b7a3efca5b89a7179a04fe802813f145909b6407806101a2391c1ff826c83e3203c723953f03e10ffe2fb901905fb201c1c0885084db38dc0ffc63b2c2d07c65e4880f0c1e53644078bdb17a255a45eb85ad0c6e51bc96a84951b5631b44d98ee9137e277cb5387b10b1228c209fc637092a4b52068c061101e1b6406885f70bf6015c09f83111d620dfc767953f0eca2144b7b81d503fe09cc0e981f1241a09b41d1833f0b9a116c82b957124461a32136cf8503e2025c1a18265a41a03c42e0807f17de1674acd41ff885a254467d41d59c06109ca18413f80c203442fd80570bee1b6409f8381036e089c36c806101a217dc2fd8057027e0e040db822104063fec202823b04da09cc0e981ff051617dc407953f29620bf42fd85f72c3209945e98b07178a534c5d08b551bae406c6bb81d484cb17dc132877507fe1bc2132c5f70bf62b7c52b8bb9160a2e7c5a9863b02062154b3d8d630f02206481882650c36405a1ffc7751bae269460e8d77137a28444ee883b1c364ddcaab8819218a1c843d89153058a055c32a8a4b202d09b603080d10bee1b642fd8057027e0e040db8203101e3fec172826d29610f5e5ed94d91c3509b62fb826d05fb46fc5988855166909b6407953f0b5a09b47ab8bbb1772292c5698bb52d0a41da136c5f7101e54fc2fd826d16a62d247208b5484db0c54648826507de0d52132c909121a31a47aa9619205624d45518ae317a6534c43f8838836f398cb83413f80c203442fd80570bee1b6409f8e63036e53b435f41c9aabe07fc03e8266836f1b641bc81c8827f03440308203044e17ec2fb880f1f7206dc09f880f0bee578c2fd8fb9036e0c54648826514fe) (ReplayFast.packedGroup 6 0x1b020d0c0930342549c11188151e8a1fc45008d6f0b1a0bfc2f9458d81f23c0c78341a184463a940498aa5102a163407c811502263c1c24f898f0d8e468c3688f4504060d841b1801b2d0601342a987f513fe28046958d6f049a04b409782e5033a053421a83a31ede38ac0d085390cae0b347c2458d844617cc40a82ffa3463f143fe422385fe2a9467282231eb6205408a858c85ff2a9467282231eb6045417f458d99e21ff2111caa5084e205455285d119ca05c43b8809309961a84b418fe30e4a1cec54f8adf107620e41ed864307e2223464f82232bb21b54113943106ea015c0db422387e22054b4187ef13fe34ac0b8834b154a1e9c7a28715080a1e94783804d2249024e5528f29012606563ca8c7881272a9479486d30b1a024c672965b0035024e783881504461ddc7dc9683012606547a287f313f235ec53c8f6f1eb618ec4ae4223954a20547d9968304460dbc3fb817101263d6c0ca8f450e2b27e463495c50a72205c50188732a4e3c4c1f086431cba197620782e71f09088e552822306ce0f6c41d877120e5163624a8f2901263d6c40a81951e8a3c1c7b784e92d061fdc4fb8a011ace34fc6b789991b9a3dfc6ce8fd50bc2176c2c6962b007e03143f285a70e761ce4120806b125e3312274c42715490bfe3b886bb1d1e0db2111c0931eb620545528223092a0bfcb4184279f660d767dc877685ff03e43fb89f71a7e3dfc2f0422381262a9436986bd0ee23d6c7bf883881272a9436984b71d46024c08a8fae8127205438d8aa50126065436984b700aa3c1c65585f30bde3ce431b85f91ede5a0c30b87f31db227e450095271276266467b865d0eee15ec07191ce81271b4c25b871519ca1b041ae80931de23bb42ca884f084e1f720cac1952e223d6a0cacaa505fe20543b8871b044605c40ca83752a4e0de4b4183710eee3c1c3fb8e2d140214e46b7883b10720f6c1f4864318823e1407c8e5a85ff263c5524223832a0dd41bc822724721b4c00d8ce505fe213c3ed4195844e48e43698fdf1a0e065400d8ce505a6088cb4084e90fb93f8e5e1872d15ae2a5c1a58f5b02e21a8455287a70fde27fc695883b10720f6c32194f1080a4fbc1f88f071e8a023c3d2804d28653f5e3928739153e2b7c52b84729fa33f5c3928a9f15be3f445e54fd7952e2b5c5e08fd19ce232b27e2c64b0c92006a7dccfb900bd3f0e5e0872517953ee655288150dd63ee47ad87fd00c23eee2fb93590d3d3ee67bf88150ffa03445528ffb14b13ece1b980489f6305740778061001525763f98d671ede28044cc849d0b1b2f0c395872d15ae293c55287a71faa01ac718895d1f6233d42c64fb195ae2a5c5e1866303424dcc42a4faf99ca127c0894f8d897a3e2625f81152cb2044a135c1e904d512767bf8f6f0fe628046b389991faa446424e91771f113dbe7b78bb4893b20547bf87f313f231a440b95350a72184c4ff89470fda132c2e8861d1f1233d424e84d508b625227c4c2cd269a3e167c08bc30e76278a7c0c72d0e4a268a7bfc5d10c7653047b7c72517713d96392873b15be307c5e54f618c8a503a7adcb9f0e4a2e6a79ccb8f0e4a2e2a794cb7d0e4a2de2793c3f907f6006a790c5ad1e1305743fe4777aaa62cda20dc3f907f6006c42590cf2b021ddc7848ce126c254546de841b0b2616fc2e094450aa13c260fd942918de04642fb815d10251dde42583c5060e34cc3bb4f07960a1c945804efd863a3d32776c6d30b2a1f62767c3ef14f53b0e9458a0e9d7354347bb95c49d63152c24648779b721e349c6415193fe309424c8a0310e605444fc404f88da1f946628e2503be07840ec913b10ee38c429c85330b76137c071804e9d331fbc677838a997f1e3465f4e938f1e4eb44374e8b822a3c8a740c6d71e1242fa731c37913dd39562fc84b7004e0154729c3812671389e826856b07020152711c875132513962728f5e9c3f384448e89969bd332f4b624ddb8d9617ec24384ff0a0612d46804dab83a637a2023c339106e011a6cfc37306ca31bc0ca8f7c9b370dcc1168d9a8833370c1b9804906ca31bc0ca8f7d097a106496a90590d8d366e1b28c6f1b13065408c4d698bf642fa6a2c1cb03f1076e2c48d7503b61eec3c08889284d025604a8be8923b0134695891d221a33aa682c1d3080534069848db0999f116c9714ca59a923ba42ed85e11b4e03149424c93941e260c648c63b232e30444444c879bde3f142ba4c6d86f22b5234fc5f71a0a3fec34f4c4b83b22b2419444d39ce6134a620c22706d930f62b082c1111130ee2fc8d5d00aa1b5c25b802698671fbc619905c986b08b469245378fe627e4634861f0a6e50120a8c151183f3864a6d47338e660edc0f092dc98230fac7e84c0f8f020fa441d4bf3835636125f7c641276e197a5efc6411ca52bd6367970527dd2b8618d80dd06692b263f287e90b6511968c586870d0a07642324aa98ea2311a54cc5f51f2d29ae2a6876a94cb11ecb4d4a4d81324baa524c1970f3528e66928a31822e49e24fdc3752dd9133626685b4887b199c21e49d1977e16245ed497d9bba3c82464c8c7119113661a584d892cf1bf461e495fa6f63f0a4a8c34b1fb5240618a8d6891e734ec57046f38c2e1bca105c3110415238ea0d94e8861f19a49af4163804a0c3a09cc31102c503be1888a6a812f)) (q (ReplayFast.packedGroup 6 0x3e8c47f8873258a0afc47b8d3108c909b65a780c306ba1bac1368b4d100e17dc2288b4884db030c5a7826d06bb2d0c5798b0f1dbe0d740248b2886bb2d445a9835d168a01345a18a3315763b7c5948b4d0356112c4568943136604bc098900f1c7e28b40d280b90c5511465a8841b9ec62d4a1aec6e90bf6201a136c0d11695030e78380c31e522a9440a81a12d061ba41368f390bf6106c40a81a12d0609b479c8f6f06ba549c228881f09b2378220dd37b0835114640a81a12d062a940618f2904da3ce47b7835d2a4e3d6c6b0881f26f61ba42fd841a84db20540d0968301263c820d0cf6f02f20d74a9387f127ca27e463481a11a36069473d8f84834b0fac8144151877e043e30e8e2a8187205408796830fde3c1c049835d2a4e030c1f5883b29ce1cec0bc93db1cba09b2061c17906ba549c9f280931dc227fc6128cbf1bba27e463480c30ba206847c28059077e207430e8cad034a3c1a061c81502a2132c049810f2d060d74a9381791dc237440d08f5b0fde128480e89f913fe27dc5f191d3128e309469f92cf0ce60b2ca7b8a2d18223d045f480c3129e2164285846108a10b2e35782cb0d51054624e815089a30fac52a415181262054087968306ba549c0bc8ee11ba22a943d38f5b0fde12842d385a913f227fc6348947184a4b3c6ee8cd90d5e539c65f8c110e762ae460f83bf02a2207224ec49d102e17441ae9527102a043cb4180930fe2280c4398ee102f227fc6128cbf14b20f848bc8a551fa1069640a810f2d060d74a93881701261fc450188730efa3b840bc89ff184a37745008d6f1ba22a943d38cbf10721e0ca73883d0e760fac1368151034a05546f5449d902a043cb418e2b102a043cb41835d2a4e05e46e881a1053e0efc78387f713fe30941368725145a4f6c8028ad7279909b60bc8093102a043cb418ee106ba549c3fb89ff184a32fc6ee8a0310e628046b789f91ba2068455287a715be2f0c6098c1f1d2623dc1f5819f107a534420a410f902a1ff4079c10f1eb6132c1ae952701262a940ae85f71ede03cc13685cb1e8a034c78381ab009a3dac09840f3821e3d6c7b7881506ba549c0bc8d1b1ba2068424e881f1dfe03cc9ed883b12462a7c56f878f1c2624a224ec09302ba17dc38d80b1102a0d74636841b9b86002a079c09302ba043c7ad84cb154a03cc1ae88151dfe207c774890b02f2043c7ad809302ba17dc7708f45041e39f4669835a81e71bac0ff80f2821f20543fe8f6f0c760d74a938179094237447839005153e2b7c5e1873b10aa36e43c7810f19223d147bc8ca5009a3a0a1aec81505ce5a0c1ae84d1102a0b9cb418aa506fa106c79485fb1011106e0bc8aa5102a0b9cb4184d10a663d6c24e884b034213a44bd8d49184a106c8aa881f1fa6474c1668f6f1faa3e1220dcaa5102a0b9cb4184d102f214cc7ad84a106fa024c770871b0dd61abc7a28203041e207c20d92da89d33c1c0bc8aa5102a0b9cb4184d10a663d6c250849d09d2420440f45338bee3e82274c81505ce5a0c1be84d1093a2a9442581790e364e0c6c5841b06ce17dc07c8d951eb5134640a82e72d06024c784449d902a0b9cb4180931e123dbc40a82e72d062a9442580930e3618ec3fe8f5b1f5a40642fb80b1084f3e8497142e79e0e0b9c7b78f290fde27fc61289f918d2109c24e84d11fae20f2268c17905ce20547b78f290fde27fc61284271402266424e80931dc237746b789f918d21fb46e88aa50e3619043fe8f65006e18740d3881d0cca054c2bd84d10ee21f741848deb1e89134635484d1026112760bc80931dc232fa213cf6f17861cb456b87ef13fe30944fc8c6902f237440d0842685cf1fbc7b7817901263b846e881a113f227fc5008d6718d230944cc8ddd05ce2f0c56b872d084f401471f93db145a0b248e392d685cf3dbc0bc8d1b18d2132c6e881a1154a1e9c392873b15be0b9c9db8c1f0c3a053c40e42e78932346c1738641183e222430e895922910b9e7ea8ca90cc5088e396900527b64b5c51641799f86024e40a8aa501265a0c7dc82a70eed024e40a8093103e0c741f78f6f0fe227e44fb8c6918064cfc6ad883d034219048e38f84812705e47ad8815012613a424e968283431ce43958bc282f306841738179022a0db41138f450d7212541118093154a109c08a836d04062a9438d88152d061fc44ff8d2b128e3c1c026824d27ae13720bcc17905ce068425f849501262a9440a8c8b00360db415c80f91f1a1b4436a8f072d063d1402687f11ae227fc50089471ade137409790d70a6633d432e417985ce068425f849501262a9440a858d1916006c1b682b901f23e3436886d51e0e5a0c7a2804d0fe235c44ff8a01128e35bc26e8d5b107a04bc29981790cbb05347c2458d954a109c40a968305ce04541b682271e8a1fc46ad81712afa280c43989f918d2549cae28e5d102e14e432e42e78342088c552881507b65104a9387150da21b5435c96831e8a16343f882e713f2280c63488731d72205c20747158342510440a84bf0e2a088c04984cb154a24bc113842b084e213a497c2230d7d1c560d0944107b6088c15c822f0d7e163655288150b1a1b44b41458daa4e088c3f889f91406397463488731d72356c40b853914aa3e120d0cf6f154a088c40a81a11b025a0a0d0caa50446068417fc6d5044e) (q (ReplayFast.packedGroup 6 0x1a1c29881d319c246fa20cc80f06e61d940f88807100a02c442885c52aaa18a4a9780972b7a17141b988070c125a1c20c44cf8d96133a2b8c7712b7a12f4874423f876236ba099c0f7054a057436596e3085e203cb4784cf047e20bcb3385c713421dac40c86110a4a28445048a13026603344298f5518c626642b884f9001646dca4e9423057217645a98e57168917661f7902b1fba45dc91e83b3076a278a11fc15d0d9603dc26782a52dc610bc407968f08b637e43088133019a15c42ec823f09f1176640e950d074656ecac2423f854a05742178a0f1422284c4778f791eaa270c4cc8635047d15c65838bbb0b3e2d541ce8b6b06fa0d0c1d1928d103903de152815d085e203c73180f701e60a8422d8a0f1422284c50a88ef1ef23d544e1899910e620a431a8b071722167c92385bb0ae22dac069870e81e70a9401985f7054228544398a13133228444e18f55141e3de44778fa302ba03dc40a85f901e6176436596e302ba1b2c417968f0b8e49cc4d085710c2244cc71787692a6650522b8c15d0d960dcc2b88f4e8bb3095c40a80c3111644dc11f85d917be28ecafc96d0947711b45be87750b0103ce0ae8815160e2e445bf859f17a6491c5b58571056e268441780f3178a263e236905c905f1b2c34b4829902a116c11f8b071722167c92385bb16d6034c2b8870fa916012a11fc2570e1e395c5418a3b16e22bdc5ef87750b6a16ec3f285a501c21c248bb8d2704f208fa387cb2121da56ca31ac8150e361c7ca9f8b2121da2df458286cb009a48fc34b42a18bee20542fc881d10320e8c38d88112a1a5614a9f85710096146c22a869680670a942fb8b87175e18d479b82a1175a265401946358bf22dd45d785f7170e03dc5088a131eaa266401995a717590a865d785f916ea2c6407b858915fa01347bc84df08b6238440a85f71f4a0a9440c8f370e362eb434e81d319d62d84150800a88bb034c4ae4033854a17e457e80f704ae2c645d78a47151e2dd42c48eeb0c7e00cc8af89431ef231a44ef89d70e2d00ce07b82a50bf22bf45d78b750b1219940d38e1116c220542fb8fa5151e2c6412b85d108b611a41508b3300662af400b42a1854a146c34b871b103203dc15285f70bf2283c5088a13142a23bc7bc899910e6095c5c38d1f15fa002c22e85a30b4a2c645ba934d22ee491c5d78a8f0b122d84693882f0cca146c4448be908b611a40d3869b0d2e38c442c81d30e360bbc1d982a088bb17e42fb82a5141e23bc5c3800b06e616dc2da80d308b6012c1a281d31052146c22e40f79776317c07b870f1ead03de38780f688bb1a5c1e3875081ef2eec2fb82a5103228447aa8b1b0f660b947608b63141e3e8c40a85f9294e2e9c1bb85f702ba1b2c07b95cd09224a3c2b88d2f03ee268408a81130d2e34cc23f845d0c6915c61bb8571013e04542c5457186ee057469985711e4e4be400d457186ee028432484bf0be63dc49e4898f28da15c430880cd1c5e0f1c025498f86ee300422e86cb2d1e5652152c5f70bf2205415286b514aa376438f877514fa263c6768a79163650945b1837715262b4c0ae85d10016349c91e8e1b07b60fcc69792f9022a006c2a98cac94fb2fe474d4a558bee2952152c5f719da057415285f9001629e6676815d0c261b64a158e9b14f2204406881631bbe44ac47e881101a2288436c8ddf00363f147bb849f156a527412886110fba1d642904a79902a33b40ae942b1d360fbc35a8a55247a376252ac81119d901864088060931f185c2fb8ced02ba17e4666942b00163ecc1b98b91131e52fc39788111bb2112c4ee8e56931f185c2fb8ced02ba17e47d98b912152184c40a88110d965b8c6ec968f2bf21c7c3088fe9019a25761d1804a92b31dd453e492f87921d7c1a04929862e0c9c5b58ae314b62a8c58383e100be414492c849706f22e444858b552e4e4b0c08f8ba109b238f2435c34503ee32341a1481f8f621eec14a82c1202d1dde24386e30bf6140c27f85671a0118c62509080879f29441e786308e2b35c46d293fa8c6329440fb834714a207dc31887610b861a72378d6b7161d1abe59991eb167919ce6138c188cbb21ac41096108c572f6c9bb8bd68c1b408cafa848d0b9517560038baa8b4f1cbc9e9458dadb246dc3c2450b95fa038c5c3435d8db23682136ca0f205621fa0b2c0772cba56047fd86d10bee09b40b28b1b163e2c847b18b1684db539c378416580ee5974ac085f70da23b8479a80c302ca2a7c56f8a5717962df45dc8b05173e18ec250930f134a28243438efb1036074c7278b3a82cb01dcb2e86d12b0217dc425837702ca3fec1bb826d29aa20f41ed8575002a2eaa136c3771e76002a03bc0c3169e2d4c136884b00ee1b446918d0b161e2a245944077969a212c03b8b0f0dd608e480c87710c1901de5a88b4d0a162d345a8835d00ee2d121aec5fb10120df4594850b1aee14c2136cb4f16a619a4061826d06ba0e0c5878b4d054e2d442c68b450bf6142c6bb8c690d0a206422d85d48b1b2d3403b850b936604fc7b18b4880ef2d343348a7b157635dc63484510d0a3a1440c8b492bee118430e80770b521e0c88444e9936604fa24ec63725a911466bb8c690d0a206422d972486bb09b45a18af314f628cc55d8b53169e1e9c061823b06fe2ca45a683bb035637f45fa8a0f142a) (ReplayFast.packedGroup 6 0x123e16e89e488330ddc843963309623c9c97c836506ce30d400d43eb8bf651da16ec04d035616246b78c9b133204c48af8e1104cb034c73f41358d7a1afc24a820309ba3274766413390a23282090c13301e604d45ed40f384ca57e409980f3237e2f4c0908b55160e0c5407188152d4255e411f83ef11fe4a42090c13301e62f4c29895bc81e704cc5e995bd0ee203cc0908f5f04060b748b78b552c4e599418e822b0756242c94842dd8ee256f402381211ebe080c09980f316aa09941be8f572b9a44d4118809d2ca60b746998435074656ac507831d07de242c1aa4121826603cc94a813317a604840c08634824345c413295f9026656f461d964f08da2c1c5e98669102a54fc02387711646013434289ad1936402c26d40f384ca2054ade80471b860484a9f83eb083217e4a15848f01e5106602395bd0ee21af409982651742048440a953f2bf212543a38bba87d704cc5e991710cd2011c1b995f92b7a1dc401286bd093e12c41ae951b2c9e29b40698e9c8243011c40a8121079721448aa4121ab7a1dc40238eb706e657346e1915504ca04cc7ab83cb07d656ec20f8cf70226349409085fc87d7588c67b83db0922353c5d043cbab7a1dc48748571096217f2132c815026656f40238771079645bc1f58ba129a610641be86b51a921d045aa8d9b2dd20994874928f188e07dc24a8695134217842e680f9012e12ec2c5426582661064ade83eb008e0f2c8b7837d0d6a35243a08b551b36286c02b8d0b03aa2c8c7d18807102a2f4c3b2953f22e251942ec8097078a0994409474182662c1c5d094d32b7a011c3b8900b21011ad609983eb29a6419c09988152b7a0f2c8b783eb29a620f41ed8f5708320df450d964f132a44645078bd30f122b8c52d8aa319ee02bc97c86b508e645c235ad6e92b7a011c1be877121d25a3c9478c470ae607dc4d086098c22204a20cc133008e56f45518a5b15c62c1c5e98f5707d62e84a6991bf08322d54298c771175e167cb62818088331dc41368103121635246b18dcb0bc10fae02395bd079645bc7ab881502662f4c3c4878b160e2b8c52d8aa31a1a17dc1ff837706fa2c8c5aa8e55237e09b418a964f11fe242c813936910fe22245098c691332371441b91191c620f0489343cb902a011c20283cb10a220021e5c3cb237e101440a8133008e17dc5d08f5710a235848aa8b548797101440a8133008e2144494880282671dd40998bb886770fac0cf945c82671dd409a8bd7026646fc19d899513263de463483cb01921dd409a8bd72b7a1dc438d80930f5220bc8748f1908b6125426a964e87972f5caa6958486771dd409a8bd7026646fc3b7877f0f0256f41e595f92a9a038c5ef833b28562d4c18a8d1708160f0c1e0873513c50ceeade80470ee21dd409a8bd70ede0f2cafc8133237e55341778b9f093e038c19d916f0816024c7138ab51ebe072cb3643cb826646fc3b78775026a2f5c1e58b2100aa10645469170883346fc3ba8b21026a2f5c56f8a57153e1dfc3c095bd0ee243a46ed84951ebe593c8768203009a13744a1894b18d2239c8189165049a2a443d586411032186c4f143cb826646fc3b7833b22de1dd409a8bd715be295c54f877f0f0256f402387710702108450d8b9f2c9e18ec5488bad22ca07c4b358a0f21d22d4c6a48ae882671dbc19d916f0eea56f40238771079604cc5908bad03e23d2c87481f508a6293462243cb808e0cec8b7837d100e1dd409a8bd70bf217ec5cf95f92a9a0bbc4ca899311de31a49668ef31ce90bbe31d83390cbe1ea44bc8a0f1ce904ce11d80470ede0cec8b7837d100e1dd409a8bd715be295c54f877f0f02593c02683cb1286251c7bc8c6913be0a844cb8a910c762eb45cf8d0d02650a861778737126904ceb278775026a2f5cafc954d0bfa356415081332a890f2e3ba90ed2c9e011cade87712016137219dc775026a2f5cade8047080a214419d8b21079646fc400915516a6561c6b092e7173e249c8ba82a5133243b400e43cb8eea0cec5908135080a21445eb83cb244a4ee48b88923124a57e41cb88e11ef23d54b2790ed003d0cee09a840510a21dd45eb95bd008e08ecb6c91bf277257e480c8803173e358444b4135901e18d2023c047101e2eb4023880f225d035690a892f07f634ca023d5bd0d9618d48b880472a7219a43b280b12a7e1b6430487750f161e245518a5b15c62c1c5bf8b23009a03545d081350a62375c82e8e85167a07742368b910bee3d5c2e5841908a2034c5aa88ad205604c444481a71c6104d6023877501aa2e84ade86cb0c6a54e43b280b12a7e307450888190c264c6435a40d5808e1dd4583860916fe1744ade86d9164601345718a5b15461e243c586cb22e254e4334859f1eae534c7898b6b06fa1da46eb8e8503ae0774a168a0f1a9e4d34833874121be0cec07c85a901aa0c9409a888e8ed326b460e89991422353c88c8472808f2ee45e986350efe1e04ade86cb22e22f5c36c8b210c122df456f8a57153e1d94058953f0d4243b402386131bb24c645cf85c50c761ffc3fc876f28aa45bc387881b07461da44cb8f55126a353c172927c8ed3198c548819d05160c32387ca1114263d544cc893505de2a42023cbd30f022c8456f8a9f1032284c63489990ede3bac5ef80468c6b2ebc3ba8bac8c131b5cade45d98cd2)))) (q (q (ReplayFast.packedGroup 6 0x32438d83370dba43cc2be464d96c2487c5a5433798d20ec440e8613019214e438d903108921e9c16f808d0bae24546bd831701861bf43268b651752293c425873d053a0a4c19b83ef01a62d3c2e680b112ad193622482df011a13045b0857d03a6077c3b18b188afb35ec62e44c198d2032440880c2889331a41d884490cf64d5c3269556889331a41d8881d019214e438d82df0b5a175c6bd83170892292c5da8bbb22ca017c3729698889311242be84c08e8304845fc457d85be2054193857d175e2f342cf86e507fe534c40894cc8afb0ec463482df203e15f4313d1f1175515f640a805f0dca0ffc44388110f5e2e7a260cc6907621302224cc6907621124260d407175111261d88c6901921c6c6bd844888af20445a542df9af631a41d8825905be115c26093930c4e15f45dd4627976a487cb058b4c89830964634867b07622054674445784b231a41d8881508ae19ec674445798d20ec4064871b02ba35ec5c584498d961a640e98eac85bf02345ae8d7b07620c5c22442599af60ec418b92b1170d023648a8c6917ea0f8470b871b289609d404686270cf6030c3a08259050a31a45fa86270cf6030c4088627080a0b7c33d8d7b10450b7e04682df0dd63eea12cc405102a1b443c992bb225a1c6440884571cb215b403e853d05a20c2c6c982592de21a7c50d84c08e8335ec1d883171c2a204457e462798d22fd418b891507c20a4c70b85390bae54940a58d7b1962221462e944b11a606f456e81e4811b31a470b891507c254940a58bf50a72512c18b82930bae35ec1d88333005a02ec4428e3111a623c445b86270e822fdc75681bd011a07923a0d2891721023670b814b064e08ec2cf93fd051e023409b462798d22fd470b8539122a0f84a92814b062e0a4c2eb83b11af6512c199802d110a234c71880d30c263e9c62e81bd15ba07942ea872f15465a5c5d045d78e822afc2eb8ac70c4e2b9c6bd8c6907620c5c1f08e170c26404c7d38acb1a9e2b4a3a0c5d7158e189c57380a7015235ec3a0884b18ba074c3b18ab303be2b5c36e921f20322aec5658aaf020639bc961476380321bac1c083090bf64d223a0cc6915c60ec480f86c5a40e2b3a35ac811159d189e567862718d2032440881a08c4f175c5638d7b18d20ec418b8acf0192207438d86130d6a173422d84870c4e1fca35ac0d3066e074c920467f9972556a313c9ff128e48222ebcd7b0bae038c55745d787623e2a2eac67f253d170e22391908b7b2044068459b9cde358a2bcc71b1c1d15ae2e185bd10d500de36a80368a93241c65581970041138e2fa81af0b962a7402a809700fe12bc41444198fde32643dd43fd8cda0f2e191892a829f053c0a9813084471cac11142cf9022048204ac119059e1b5c1e58c3b252a0ff4090881107fa1dfc3c08771059e30ec08c86d707962d845d98b87172e3044547883316960b6c3628a47159e02521fec2cf02321b5c1e58fda859f05745d7823502ba0b3a08cc23502321b5c0ae81fd2dfd0b3e5d485d5176507f61be8847086e0f2449783411a6602749e44119846a0df477881fd02ba0b3c08c92db100a34ba167d0912a3107f61be8ef1059e08d41be880714163bc41fe87710d7a1afc24a84e309ce397c20c81fd1022034c84896f1107a441c1f78d4116910ff63b78838859f048411a8a0b06fa0b3c68580550ad60f5c31b8bf92bee366c60094650a0a3c9c20f80cd18de12d41a0942918fe0adc30843d7824220e21e8c3db18010b3e0ae83fc846b0a0c005837d209a08d41e8856a846b1b8c005828306fa5734826823507a204840ae8d11059e246424a84e32cce587c1eb85490af21d1c57c960325ee2d1a2bccb4d15fe0c741f795d70af115265fc8b48859f1b8c1be928f03ee0b3cb7584190a921daa2b5c1211bd90ff6848961687a30a0c00586e306fa57341e888450d321a5c0fb848508f63d4435a807e87a31b8c1be95cd1a220f4448c84b109c61d04b7543d18dc60df494781f71a220b3cb75841909ce4c243cc90e8859f1b8c1be95cd090a11ec7a8807f22d2012a141c28307a2048416743d19022210c141c2350dc60f2c14181211fb50a0e371823507960154141856b1022319215ac4850a050a0e11a88450dc61a6434b81f703de0ad4242815d00aa0a0c834859b1a2a1c6472c85650a0217e416fd0911e250ad60ae82b507a20a0c38c877105be0b8496d8fda8507057413a88b305064b6cac790690b360ff45d7459ba2e620ea1fec3ab16320bcc31394971fb50f463d190b886271b8c66a42358016203c371880d0ec643841e8823519c21a641a0837d20d2209440085f90bae2eba11ac6e3046a11ec34b86e3101a04844128a0b22aa3f6a11ac6e30ec620340f7828721c20f448b495bb00960c4c1fe82351f5242445cb8b4b0b362bf211ac0550dc617e4013856b096608d43ce82e30036214e7a18a309053151c27d48059cbe141208cc37d07f620147be8118900b0df41b493791cbe072c2fd8ce1083e35f208cc1192c351ffe67587ab85ba23923b7c81121211d063a787511ea21ad68b495ba8c1b0ec468b45d986fa2142213c5f71f3e109a2b8c5f725aa17bc0cb860c8a631fa470e443f872e281c428838100aa1dda07ec10101fa2fb221bc84706fa0f24211c437087e062c21181b485ab0d7470182d52721) (ReplayFast.packedGroup 6 0x29c0938ae70fe227fc695824d041e2aec41d83db040628046b780a9155e298409742498792544a093d2a904922b2c0938ae30102020c02d808500b201741228ab10f5e2b4a124c59b11c209247bc812715c60204041805b010a016402e82451562029c0568779000e2b5c8268ac31072137431b8acf092a4b540ae424984922adc040808300b6021402c805d048a2ac405580a706e609341078aba8b37049c57180810106016c042805900ba091455880ab015a166a124c12715c60204041805b010a016402e8245156202ac05682490b37277c82f4249848a09242cd8f791e222b0c19380a9155e49ac5639209199e556a2cdcf791e22091405380a92ab617dc5578429a9ea2b1a124c815048a09242fc85fb04ae2b2c563815d155e5bc49b289948493049c571824915ae1b8c21481d30b36277c4f388e110e61ad455d8a0506ee2afc3bec3bb0ef9166e57180ab015a3cac3dd4429a33215f446f42498102020c02d808500b201741228ab1015602b40ef872f04923552093c127157e09142148ab70b361e8c904955b08b6109c26047a388522adc3cec03712851ad6040808300b6021402c805d048a2ac405580a72d91166e040808300b6021402c805d048a2ac405380a90dd24e04b2e8aaf15962aec081820f0b3510a61228127157e1e8c55d842918ce1ad2214c37d015202b49c0880915a62abc56585fb0c7605747d484288d6b0204041805b010a016402e82451562268c33387a31576083c0938abf15861e7435a47a3824e2afc42588150102020c02d808500b201741228ab112ae487c37489a31586199c3ce8acb259e1ad42508941040634fc63780f9159e178431b825e8f3b14cc26046b595964b3c2508d7f128113060ae8ace824f049c1d5877c824f130449188e11e222adc040808300b6021402c805d048a2ac405580a70152466412681d30406083c55d837318de0d1407c80d3024e2aba260c23b064e0eec3be892311c2499c2608adf07761df449188e121ca074c8cc44c187761df449188e10102020c042805900ba130438d8f810dba43cc8cc46439096433a1f5cf6908290d1e23c85c4849335dcb6d4245a552016c02e80810106021402c824513460d1c0e986b513c6375c4d788e7233109161a381d30d6a02ac05380ad07d62b0c3218ae70d96091457181210f3a092410186c3092a27a48a942458c862b9c1a381d302da2adc1f587a302da2adc0228aeb0d962b0c11d80ab014e02a412282031ebe41d43618495100a095c2fb8995158e2abc788926a900b05b455b804515d61b2c05380ad10023e7c3df8abf0d2e0eec22d877d12463de426b47a3808a2bac0b988de8c870d1c0e9864287d70fac11d83470f461b3436190730ee233943cb8c07100a2b2c42a8ad2900b04546788ace8f47074c57186cd0156029c36186bd04061dc4124879daa22454a1f5c34703a608ec1f5879d046a190c573479d87d61b3435a84871e32171c7f5879d22162b9a1f5c4b7159612c4366834704761e74573816d15a60fac65e86bf2262072c34a91512d5207e23cec4b715962b4c318c63b1ded175e3f885d713f10d1e1a38add156d13061dd90210ef90d1e35a84c115ce1e8c1a2834706fa0e8c55f877d0c6224945758f55054e2014571463189822b9c35a804510462b8c55f880513ce21cc932879d07ba18c2411c3c925791e8e2608ae70d6a1e8c4028ae3008a0a9c57548058f4e04848a947a3955e034c05380a9234e277a260c4c101a6029c05487ef140235bc0988aae8f3b0e8c1e4877d157d13063ce8aeb26a60d1c55f83a309811e7635a87f313f231a402d808500ba020c02c808113c60d1c1d19035203e1c6c061915915c5095e569962b04ae18ec1528aca8f371d1429f81c48ec71c4435f453f8f26204438c853f1f2a44b2321c7f1196e4662318cce1157513063f88d650ef910ce25e86c70bd629242f7439f8d8e1e6c1b442f5907620e40c282f5151e2b3c5f442f58c862e5a14ed1e705e90796ab48da8839300dc66f41bd81de2144b6c417d8702212c18486eb19ce3edc13981cb0391052e2508103180634fc6b18bfb259218c475e956c806f15f4017814b02e6175c48a8d7b18d20ec418b803717b22c1c56e80c9103a261481392c5053a14e4433888102fa188a01bc03718d20ec440a881d2de216b402f823b019214e42be829d005e175c48a8d7b062e2bf45d39027258a219c440817d82fa22f44688e4b037900de0b9805f18d2032438d857d03a600dc34c84c0837b07949a6839e82fb31a406483b1103a14e42be829d005e052c2eb89151af60c5c8138867110a188c39e88bd11e20764b1a934d026d052e63480c90e5e45941d8901f103a24542be8add02fa052c7f68763037a4e3c476417d805e31a4064872f0762207429c9165203e175c48a831710ce221421988bd11a623c449681e50ec6031c0de817c8ec70ec418b839b1fda0b1414745d5954e297c5f644498dc20c241ba827288670a74a1b85d4866f595421942df870238e20b9c2df011a35ec1d88449066e2d8c0b98bb51d5a074c0ef8763163505ce224808d066e2d8c4258a4b15260b7c48a8d7b07621b7490f839720322d345bb8aff17323f741f7810328963aa462e8d31258a06f448781d31ade25843b192c91636217402688bb02e604ba19bc44918d2)) (q (ReplayFast.packedGroup 6 0x10c086866f0cce2a7c54b82c309921ac43b8877915461b7487287db10062004130904318ce0c4c80c86970d3256844fe8718821b37744dd88e7099214a408685291bba132454b89bb122226e464d834f04ae066c54586b5200e19fc54146b586f227aa33fc19b15160d3c12b803d008619fa294cddd09922a5c4dc8c9b03362a2c1a78257007a010c53b852927960dfc541867f9a1246f45434529869e29dc6ee84c9152e26cc6bb89bb04ae066c54586a10cfe29ec1b98d8b0a5234242fc81d3150e3154541467f92220104318c03f1c6913264dd891111ce066c545834f04ae1a84020803d007e132453b91b114e6092c0e985290baf38d453d452986e634246de44c9937626e46b784c925362a1a264c91111ce0d3c12b819b1516010401e90191a121b743728aa314e627ac766837714fd130601e803f035619fa238c4cb0853325c89b435b8cde1e0c665435186f6330437081f5078e290212bc257069f2a9c02080430fe227fc6128d6b069b2a7c4088a8e85ab17d46d6425f81a60d3212bc19b1516010401e804304ae2a5c12f82d51546001c6d18aab137226ec4238c9b11ce244453f8a9324da3a545398a7b00c60de45438ff51baa2a0a16ac25f04ae2a5c022884b14fe2aac0cd8a8b008200f40218da7136626ec63488e71222385c9368e95054a29cc6368a7a84bf095c54b8041008629dc16a8aa3109629fc6d380451556066c54586a1008200fc4d989bb18d224447898d2d1c6a18dc54782a514f6097c6e142d584ae2a5c00387791556211c7a48a7e84af0b5412b800a85ab0b545558045108e2a8caa18a7e85ab2a4c0cd8a8b0d422a3c0ae85f714de0b543fd841685ab066c54585f7008200fc6868dc306fa29ec53f83e7260e0d6a12bc2571cda29da12bc19b15161a8412b815d151d095e0118aab007e17dc35182df14f627ac53f83151f0e24241dd86131af647d20cdca8f0082010c0cd897b184a35ac4088a9e83372a4c093c63b007e010c2f0410da4de29ca056c0191a7e44fc08287bd107a0b341a7927e8157176c5cb40a792d62e1a046cf15166902165d780451761020e5fc819a810335645a2405d8d36114c622405b8c3e427202cc019005600f460a4019815a2b9c0468acf02ba006456580810106016c042805900ba2ac40938ab315a618ecb1589951ef221543b8877915c608e455f8d6115764decaad4019811a02b45738127156600645758063098100660938ab3015a2b9c053837f156e0de455d8315155e006455f83bb0efa248c49088ff18d20ccc70a80d3158e3e9c3098e16814f00640568ae7024e2acc05380a980c617dc56a40a7811a02b42608ae6803348c45758127156602b45738381014e2b8c00c884b0bf2413c02b817c814f2b4c0568ae70102020c02d808500b201740468ab1024e2acc05580070ef22b5c8268e391586095c4f091dc811b049c55982d51596023455b8ad31a9e0f6ca1883ef157502360568ae7024e2acc0468abb05aa2b2c5698f9d1a9d023616a8acb021a2bac0938ab3015a2b9c05380a9011a2afc1c09339155e095c0818529132902360868aeb015a2b9c05483e728ba023449042d595a604345758127156602b457386d905aa2afc1c0942b1a1a2aec563861706a2095c2fc899513262abc56188ff18d239d438d8ffb15c6356456b92eb0d32341455b4351815a2b9c0938ab305aa394c55f42d5821a2bac0938ab3015a2b9c36c80a905aa131410a8abb156e0c541f3877d0776248c53888ff0c26185c8fa8ac685ab101457580ad15ce049c55985f7155e2b1c0de93b9156d04360938ab3015a2b9c36c80ab010a020c040805d0152016402d8045021a4f0c5698abf05aa2b1c1f08d4f1596008c7fa89a3158611b4904932908290b5655f8ad3024e2acc0568ae70db2108450d8acb00ae358416a8aba821b049c55980ad15ce02ac05380a906fe0e041bc8ab7155e2afc55d83e7062a10544918f111216215c5658063085102b63f889f7180602b4101810d01662aea122c0371b8902b656982450fe627fc4a38a011ade02b405489990cca184c904845b06a22b1c30b92a886a3029c05485cd09922aba122c1271566091456d8ad30c6232145654245821a2aec1f793db0d890436954810d0bae2ada086caaf0152029c0938ab3021a1ad456b410d955e0c9c1a580a7010202a402c8351158609143d185d10fea28046b78131025e03a405c8f9b02190d46557812715660dc41a580a7010a020c040805d0152016402d84cb100a202455887f508e227e44ff8a01159635dc6128d6f026204bc05c83509013049c5598371044e50c436d8c4e88e30c9c09380a70106017405480590fea199c4fc89ff140235dc6128d6f026203a4069889b11420d1446a893303a61a2423880110946085c6d3480595a62abc05380a90fe627e44ff8a011aee30946b78999026204bc06c8351159618ec85e43518102020c02d808500b201740938ab301f2366455883270696299c50f85d1021a0d4445288a90406233c8c5893d1b4e129c008844303c61a223d1c0a7015a11b4b4887f48d6b56c40698d72848b2abc0938ab3014e02a41228d9901f219fe6c3812e8b371c7ca4142458cfe1fba093c0810106016c042805900ba09145588127159e1e0c90341278102020c02d808500b201741228ab10156) (q (ReplayFast.packedGroup 6 0x2db2043c37b2269010e00c8009122a0c745fc8d1d07de43f499f936f0ac242bc04780c5018223c44968fdd07420a448f0404187320e840a4817a807f49ec5ac403d901e2d62004c03f007a00242608a971516490c555834914fe05e4553810d15360b9c3979337154500f6045810d1536002401f8a8b120e18dc26084b702f22a9c9218aab08e227fc69589f918d20d2453f8041007a2a3c7e2881b107220f41d187712d0229cc937856314ee074ca898ece807f2a4c238812713ed00260bc8aa70fe200645008d6f13ee300c4ff8d2b13f231a46bb8a83021a2a6c08b834914fe022c0438a77013229cc021871b24862aac0448041007a002401f8a19049609340e9829505f223dc46781e7036629ec1ac87e71d0a304c40c8157103506ce0438a77069229fc01e803f06de097c1a24043808629dc043c179154e490c0e48aaa80872a0c08b834914fe022c0868a9b013229cc537801902f22a9c1618349008200f4043803f1432010c6b887f527f627fc5008d2b128e35bc12684dd025e0a542c2814d0851045e541811705862a4a0cdc1f70ad61a720b7c03713f1045e5518a83022e2a4c54b8179154e490c55587ef007a010c4ff894709ba15ec26d845b1a5627e46348041036605bc0cd8a7303d6184c40c868309e107ae0458179154e00fc2e680d31ae229ba0d9d2431556043454d87710f2620e454f86551e6505be1a48a7f008200f43ee82e50612093453941179506043454d803d00861b248ac869708b62a4c08b8ce502de06cc2bd912b09ae377c4a08a8b024f34fc09341b38116043454d86c90d2e12048ac8a69069229fc0f587d90fba16f4184843100fe1f140fc41178bae022c0868a9b0d921a5c240915914d207ac0e9834914fe022c0b7834d14e607cc03f81b3022d07ae0868a9b011645640e98a6924862aac1a48a7f02f22a9c7a88a770fe615f44fc416f83a607ac294411781da045c0b745d78116043454d91590b7a483454745bd83a607cc294c34d14e513c69fd8a6e860f099c41a830714a113060458a8b021a2a6c3668a98869b05e45538041007a158a1a4ca6f02f20d24553408b82f22a9c537808b14fe0d262608a928117022c1a48a9681172a1c0bc8aa7011629cc0868a9b008200fc3f796c313fe27dc4a38c03069a2a0cb8885d68693022c5398a87021a2a6c23889f7180634fc1a493bb09930dd44f7447182f248ca1a6c03d008646f21a4c03f0082175a096cce527d9022e5438179154e5b0c0bc8aa70fe22a1c5008d6f01164a6c53b408b80320d3453d803d008227fc695824b03a6093414a8a011ade2a1c0bc8aa7010e00fc50c808b14fe0dbc1248aab14de04b409780e101a60d241d18f511c56149430b842990ce2312045c03d008227fc695824b049a0a545008d6f13f231a41f0883d0ba200645478a87011600f4043803f143229bc09680e115a2191c40789891556304c30f8d2c869b01044fb8c030c610b0e0bc8471154d066e0bc8aa7021a2a6c36a86db08522a8a0bcca93033634fc0bc81271515066e54982c314fe043454d819b15061b5c1a68a7706fa342c50d84c9150d0d360bc8a8b152618ec1618a7f021a2a6c0cd8a830dae010c1a68a87236a25fc48884f1190627aa278c019150e25a40bc8a8b0b42467c31d82c3132228240438a1900862aac30b93c70e8e1f5419c881d0cbe14bc3ae44c982f22a2c02182c314fe2644425884715462aac30b874710aa1ea419c434d82f22a2c549863b021a2a6c0cd8a830082010c6b48f350bf6211c7408a6f203629ea161c8ab007a00fc5498ad114dd066e0bc8a8b033618ec549419b9526010c0bc8a8b007e17844bd89470336132c89b419b803205e4545810d15362a8c54980451556022c044803f1432010c31d85e112ee35246348995223221540cd8a97054e3f5453b840718260ec44e98e4b0f21066e0228aab021a2a6c0b6817314ed05e60868a9b007a00fc021819b152e05e48ba8a8314de0b0c53f834d150e11b426d894b116a2b44549434d858629fc537834d14e6043454d817922ea2a0c020803d0bee36345518ecd0f562a4a1a6ca6f021a2a6c0bc8041007a00fcb6c86d9285629dc80c8a7b150e0c54a0142c3821a2a6c0bc8d2314de043454d817922ea2a0c0cd8a97007a010c53982c30bee2a4c543846d22b6136c53b894306fa01246bb8aa324d20d32161c10d153605e48ba8a8303362a5c5378d7d14ee49bc46f8d77058629ec1bb8d09150e038c9ec42c3833649bc46e8c03008200fc6b14179a486066c555810d15360b0c5518a8f02f216f45394179909629fc0cd8a97021a2a6c1538a77151e3b7c408817885871e9c555810d15360b0c53f834f15062a3c408819b152e1cbc3d38a93153e048472b866909e227742288a86869f1b5c72a42c38f4e095e202885083372a4c0cd825706ee29fc1b98a77021a2a6c5378e6314e61b2c0658a83007a00fc56888ad11622474551804502e62aaa12bca8f14f6066c0868a9b05860df412b89508587203c5558a7713d605cc484425782da0b3a0cdc10d1536010401f904d1526066c53b816d1546095c53d8e35238a243212bc10d1536066c53b816d0d9634345478d11102203dc8be419b821a2a6c3658d0d151e2a4c5378a8701c60c5c4078aab0c2e1832086c19b15160d3c12b86a10082) (ReplayFast.packedGroup 6 0x2e9cb789091074606ac787451b9e920114406812085eb146c5308bab12b6146c17a8a7311aa2e5a539ca73175e1b7417a8b611766200457e82a5073a2e9a539c2f516c229845d58dc90a35298628d82f516c229845cb8d61174d29be3f68a6e94c30bd45b0851b07ce1fb45308a6f810a299e406923d1759298617a8ba70d9640645c3831316ea4ffc57e8b6117665bc49dc8b33054e0dfc5d78e1f1631256e35087ed0bbe021228dc51b17660114406812105ea19367a48b608a372d2c7fc851b0c9a00cc6c588428c9b2d2c28d864d06e64ffc35ac887174d19365a58ff91085146e7fc86dd22aa2bf45998ba70dba200458c82f516c21fb452393b9170e3c9480c8b972122146c5fa871b2085146e1dd81ab1e1e187430d8a0f142623fc6a48999258a225416681a50c721ad4161439785ce23b217ac4050fda0e5c5d780850dba32243268b3312b60e5c5d786dd15fa322459984050c9a29845d5904f16321fb45ba82f51dc640645cb439794c22eac8278b190fda291c3d3839716ea0bd457e8a7306fa34245d38b972122128482d867f12810e5e1cb823485eb0bd45338baa85eb2dd45d8904f0d4229bc6858d7d18ce2ebc17a851b1696177e1f7928285eb319c5d7877906fa01c45c38afd0d422c645238fa9172e12840a58b4b19ba4de47be80f92c46177c1a18de312ee3d445d9893b18d2149467f917b1a4e052417a4a73a09e210a537cbb1209e002a4adc39706262e1cb78895b15f9299e5d88a61a09e1b2c685800a92b72e5c8488c169167097c64f8216860f5c3c183479b8d921e6a38cc95b0912026a35bc8b30e321adc9b148219042173252bc897024d29168dd890719561b4c3ca85e8860f1d5c4248a690d9229141834a5583562b44a0f8130886f24c416142638c6e184484840d5808a0dcc1248847086e098c06a467387de19ca2ecc5f71a2617646504a4dae3a4aca524cc8104bd28ee02684dd1463250450fcc0307ab0f5468e4a198bda31bc69785ef03323a7a09fc9df1dd204fa505c11326f127c604b8cdd1ef927be2a592810ae127ae7d3931901a642ec95949e98c6e4b54a69494d929a049a339c6731de9279e04b85c893c72bec5af8ea116e5274e4e98b2a93c30cfc2e649d39652358459849c195fe2e645a681032e5126ee4a782c28a3f12f48774267aaca099c28f859893731dc4b6249898702281c02b904f12fe2b14a62497f83ea4cf41bf8f4b0b820d124bec6e106e244d24bdd7152a2925e624a925c92d703c4ae5807e92c3377c6728eb70035255e2a686952a290016002877928de20e2002ce1b000a357c4e0400591ca31dc0c281f312a60b0c3bc90652b5e383440d881902ae0a442958149000a1422472c66f0ef248f48f382c511ca43124a8c8110e9304843a4493d82ae135a499c0c310311d263a48bd489270dbc67b836525f20454645822d1f8a17ac08984932d120d0ca9685c11e622832497ca39191524a640c891ba38e23b6396872b024d2396a9489dc91bb260ca06812691ab48145d342399756199c5d38b7509422bf4840885512f61dc4612823920dd234e21f823491a30d2412f48c9877259fa462c6e51f7d22ee14a87a4916f0b9c09348a983f2049a056c0ad164d052e250820f02062fec97e897f0fce4d72056cba517062c2c7718b408013002405640198032052a2eac0190ba91cf600c873c809f002400c804e914b006497040fd8012006407e481f8032207a111c019044522860048019194d1da600c80090ed11c3e00480190e1d09b6004801904d91f2e00480190f95076e004801903b5119600c800908c9225e00c80091879224e00c80091925223e00c8009183d183e00480190c1d13be00c800909dd0f360048019079918ce00c80090c651676004859c89db002400c84ec911b00244f8488b8032246a444c019284d22160048c488e2f002400c87169107002400c970a882700640048412801f002400c800e9103002400c930a90ff002400c8e96892f002400c84968953002400c84a890f300640048f6c8e47002400c872290cf002400c91aa90c30064852485d8032002485b48598032491242bc0091d0d211600c897c9053006480b405180320142412c009003221e2411c009003235d2404c00900324142402c00929c911ce00c800908e5046e004801902351e9600487a48fab002475544258012006421247ab8032002477c47a98032002470447a38032002492c477d80124c8a3aec00900324dca362c009003245022c0c0190012160235ac0190012469233fc01900124c3a318c009206d01d6004801900e9090600480190481096e004801904b5188e00c91d88baf002400c8a908b7b00248d64585801244ea2bec019227915ae004918a8ac3006400488c88a53002482a44f1801200644304159801200640ac44db8032002486f44d78032188a260c009003247a20d6c009035911c600491028863002483644298012006485740138012004a1a6c00910b10d26004885c85cf002460642c3801200645f4425f8012006444641f98032002444441f38012006444941eb80120064441408f8012006404741b380322212035c01900d505e600c8880829300646094127803238c208bc019184504365b1863b16bd024e0498e0e8183375c5e48b952d3a09dc344408b86d236241b24089959a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40652384c526722d2c1c0887f16c103665d383030db22eac06c8b8704ae09645d7810116c20e046848870820303645c3825715fa4e9c5ba83030db22eac12c8baf0202012c70881ab132a3c4443886d9274e17dc68492e313d60de44f7430381b22e1c12b901910062e5c1c0837920fe2e9a12cc0d9170e095c3758ffb27064064632425782022ccc06c8b8704ae0114375884b17662d845d383bb1c2e284c50a899910e62bf40d5904910660de4686970084af03645c38baf04ae2ecc0318847174e2e5c5b08d6116961ebca158baa84af2e9c06c8b8706062eac36c8259142626645d7825716c20e041408d0d21223baa12bc81504ad0c0e5d782f58096001c5d442818fda2dd47928ff2820303645c3804b17520dfc140806303fe17dc5d98101175d0a0617a8281109613ba140cb9705ea0a045d9884709dd0a065d780d9170e59dc5ba8ba70b12012c5d4872f05020ce217ac0d9170e0dfc68494691f6e1ad2177cba70f5e2eba06cc0d915f904060039339175503665d382ef16660bd45d987ed010a0dfc0258ba9148e036499c854f16c204045ba85f912be31d45cb4101835611b42c48e1118b6264c070885f0e62104a06cc2ef16660bd45d987ed010a0dfc0258ba9175603645cb8ff516ea0c3c85140d981b2174484840d997560bbc59982f5176601143f6808500962ea406c8b9717d62dd48088847235d03665d580d9132a0bd45d987ed010a0bbc599837f1fea3bac5ba40d98fda0bd45d9808500962ea41778b3306fe3e8c06c8b971fea0c0c5ba40d99dd235244778fa30cce291c2d08ebb1d5e44fc84f8c9508ce034c06c80e102020d1442281d313690bd61778b3305ea2dd46ae85f9172e2e9c0258ba9212210745d58311175e10963978965103110761778b3305ea2dd46ae85f9212216b47d48ba706fe012c5d48667000e3b5c5d789931ff63b2c5b042f585de2ccc0258ba9148e0bd45d78ffb06222d845d58ba70cce15649de873b083a26544c98ee918d221dc46e8425034a20ec3c781f8883b156439d8667277a06ac2368bdf1d96433420e85bb01c2049c9f281f8883b23bc50787ab084a4f8a17ac04b175220542d689a885df038c0258ba90fda0bd45ba8f7b12de30741778bb3010a0c0e93490a285eb1bbc17a8bb306060e049e1430385ea2ecc07183270b5a012c5d48b61060625cc49d890510e6264c988841d1f523cf220ecb610fda02145238ff5174e2f7c1bc81ab169620cc1758665119211c2181cb610fda0bd45d980850996012c5d4823b148e38a45cb8ff5174e0de441281ab1066248c4ca86651f0620ea17ac0e305de38a42db8b970fd23fd41c08d1707762d82177c8ef141e09647fd8e1716c109660258ba91d662eba075c99305dd012e17a84ed16c203ac12c804b02730df4826884b108e1b940fa8057158a09cc37d83031e964bac09c8a6a80970bd42768b61174e1074320863f00962e1c075837d04b241345ba884b175e162442396f11766291c58c8d270e2e07e41618a0f1422284c4a788ef1eaa266433284630542049c0d38afc88c73d542c4873508c611a429d8e570a1d107602582f509da2d845d380eb06fa09648268b75108e5bc44258baf17663bac4c98c69103a34741d18b4b19c207d40198d1121b1096617a84ed16c2012c425909104b20464371867903ea3d4441c904b0241096617a84ed16c242445cb884700965bc45c38ba710962ebc5d98b75110e3bac3658e2281d70bd42768b61108e012cb788b87174e2ecc5998f1704b2283c504897711de03ac5cb90911f5238a486a8dd3059a351c7b091d110b103ae599804b170e0bd42768b61174e212c5d788471766210c16f85410bf22eac075841c8a830bd42768b61108e2ecc02596f11e2e283c47f8b871cc62bf411f8b4a81d7150417a84ed16c2211c5d9804b2de22ccc78b8a0f11fe0c5c1d88b8701d61a640e9959915f9150637288428097012c372884305ea13b45b08ba71096211c02586cb110e1fec3fc886b01e22eac3728baf0bbe2d2c4bd8a19102601f43a78489022a1a7498c81ef0a8236ec35b863725b60fe4abf404b85ea13b45b0884b174e2ebc4fe85f7172e28a47208bad15520f1c078804b1b7d28a617a84ed16c22e9c42589fd0bee221c5cb909110862e9c41c8dd30ee25b145a549fd89da2d8416f880706fa210a27fc5c70d2e140c27f8e010ed513fe34b850309fe1d3c8e4416382c6015c137495b924e0b745ba451b84061dc47bb42838a860a0a276c4ed0a36101417a885112b627f43a2881293fb05b48ac89fd0f36204a4adc95b15fa13b40058bab080a0bd428d88510dba2e9c0d584ed14522d2c2768b1914c2242cad44a618a363d9c5d94a2997562c643f68a4706e6370c68695cd26f23c945cb909101f20134250812f0cfe22aa4adc51b15fa2e9c5d996f1073919f66128787044513b62768e6d166509be0fa86e506fe09bc13982d1055e28a4670867c89db13b45c3851b1766291c4048afc89db1b9420284ed06f23434277cb9722022e9a276c4ef00ae146c5d984ed166625fca6244ed95fa2d2c2028833148e0c5443c8b970bee360c27644ef8a362ecc2028a4712b62ccc5308b4b10660c5443f84ef1b56142a530c95b16662bf428d8bb326f62e1c9dc8ba692b72bf4372851b17660dfcb3b8ef11982) (ReplayFast.packedGroup 6 0x6ce17c81b311f106de453825e823312d42ca8500814f49245d2408583be0e4a025c019174d00d63979262803300640058afd00962ea43f68035010a2ecc5d782a71756006458c8a47014e2d84789936b27ca0e7431f864101ab186c30e88a8814f012c5d487ed006a02145d98baf054e2eac00c8b190cce009c5c38a471e6a14cc5ba8b97212212846dc867f0ed228249288e85238e136c41e4035804e2e1c0258ba90f4e00d45d98007175603544288d69014d035600c884300962ea401a8bb3000e2eac0138b8706fa286c053cb750032012c5d4803517661cbc0138b871632291c0538b9721222154693877f15fa1c3c06a410193ba31a406ac623269a07e2053c58900962ea439780191632291c2fb8afd009a011c634881922f6471c309861b0292349c2e2845b09be3de44ef934d134e01663bf82c2808f01342c489431326277426e89a70542275c24a855f093a175a01ac027170e011c423880d175a00d46be85f71c822e5a023c04716962d8402c909500322c645b082f300962ea405389cd1665029e0138b8700322c641b98afd1436256c973404796c20f9c5334027808e009c5a583ef14dd011e0138b4b00962ea42d6801916322eccb788047172e3ea484880d5175e029c3978b330e8e3b7c2b78839182e157c2ce88f281ab011c5cb90910b5a5bc40138b4b01aa2ccc60b8afc81ab011c5cb90910b5a3ea4b7880271696006458c804b1752082c5d5820f087a35445ba8b610dd23222023cbb30b5a5bc40138b4b00962ea400c8b19148e011c5b08833079a2ccc053820b1756199c9de83ab0c65029e5d985ad2de200640258ba9175e02546ac8b74808f2ecc2d696f100962ea40538baf000e356402340a7804e16b4b788b4b0032012c9c0884b1812082c60d404796ea0d3c5d540278b5a009c0238bb315fa5bc40258ba900322c64053837701aa4e043218b75175611b48ad8b331b7a074c65d89ad183a336c50885bb08ba207206acbb30032012c5d48baf00663e94003880716ea1b5c5d540a78b5a011c5d98afd2de20ac203ac03305b1011e013803506e601143f68085008e2d8406a93c2808f2bf400c8b1900962ea40238b7518760166aa18baa808f11b443240358032210a013c7ed172e42440138b75006a4534042403580962ea423685ad17665bc476e85cf1f4a2eac0778b32804f42445cb804b1752009c5d580351766001c5d78d4f0dd2597484a40358032011401a81fd108500d6022883e804f2e5c84885ad1f52012c5d4801916321fb436b8afd006a0ddc1b98b611666029c013850b03be1854b7880f9010a011c1ed836d04064c7c46f8d77127635ec03a404780322c649738101123d00d636b90910b5a200c01a8c83212d00d68488fa900325bc401a885101de029a01ac84b0232002a013cafd172e42442d68a4721aa25dc6a48c69132a41140138bb32de210c2013cb970fda021472090a280330164a15803500322dd45d380590db2011c5b08045169635845cb85f91fea12dc2f780270bd6065c12e86510aee4f0200cc0590db259ac0238b61174e00d457e81ab0fda021400c8b8701b2185430c804b1752291c41981b70c7e190441183eb03b506de023883316c22e9c02c86d9006a2bf40d58019170e1fb4042858900962ea433189951ef237548068840820334fc420900d236901665d587ed006a02143bc864d008f00d402287ed010a00645c380d90476012c5d48a47080a0e0442393c3101a51a43778bad008e3b845ba92690e3a26946bb89bd13ba1c1c6218ba70a5609ec13c85890c3220a43da403580325bc406c401995fa04040db8bab00320dfc7db8034803306dc5d5810100320de49c180359a122ebc17a8b968033012c5998ba902024e9c5ba81b71756199c5d380d90c2608ec5238b4b03aa2ebc2c482ef172e006402c89a513b623ec45589411ce63d4c22d81c7062a00d419a81a70d06207a02cc1ab0b122d2c3338a47154200644d28991123e22ac8bf8e730c72198c1758e5b025e18f402c41d5836e2eac5a5804b175204049d38b75174e036452380450dd63fec5d9901916c2186c30e8b9705b606ac00c89011412264445583e307ca260c31c8059025d06de0808ba70db2348ca159019243104060808b3306fe59dc02b81b704720c4436c943103aa380c1699390847306dc5d3810116660dfc14080d90c26012c5d48bab0cce08e45cb84a104ae4ebc0e985cd08b61a244d289ad18ae34fc64d8da709aa080c32a8db718dd095e5d58ba702022cccb3b805706fe0a040db8239172e09645d984a100962ea452383030dd6212cb778b612122025c42a8db91b3e1e3c12b4303974e040459988870473012c5d48bab00c607fcb7e8bb2836f0404599967701b2184c0db8239172e0bbe98c8a4d1f4d08e60808b33036e2d2c5d396770ba2012c5d4909111aa08e444342598fda0bd404241b796960404599837f174e1b646868dd3172d0406025832704b22eaca158b4b0db204045cb8ba718ea2d841c08a1b2122015c0db885504061dc4805901a84b304045cb825905dd0bd63d78ba684b304045cb804b17522e9c523804510962ecc5b0909110f22d2c6a7837907b60fa41408365094236e412bc20311263ba46d3410181b2184c52380630bee3e9c5d980d302022eac17a8baf10962d84636887f1695)) (q (ReplayFast.packedGroup 6 0x2c413d802100771b641ff402184f617dc0588055004200ec11b8b6f17b6006459385f716162f245c18bbf10a21ffc6c594ea804309ec058802106ee343414094410d720d92140c019016209ec01082d906ee34342fb8caf1616015401d8b8313a22f242f585ef032e0b7cb6b81130502006c328822f0c0a10ccb394281964e0134ab390710406116c6a9828085bf0fe4a3682eb1e4d0b661bb85f71432045469982d90bd60b7c1fc946d28860bae3cc8ff685bf17dc08a82d90bd65ba41bb8d0d195e4be4b6b801b022641c423e95151ea201fc155864e85b3510464592da8043006413d80b100aa00ec5c189d1164e17dc5858b592ac60df40108495147500862f585ef032e008213dd4d90fda20e43a4820d9022012a058c0b10095057e2fd8ff2816300640af8fbf0bf602c49d386ef05f902c6ab188110032057c7df95fb0eca17ec6e180b10b8a181c00a415f8032391c2658bd1003224dc2fb815f085a1bd4785415f89962f4449b8b0b17b6162400c8bc90cce432417786290ae21254286804d085a2c9a0adc42d009502b68f79506803302b400c8f04815b012c00c8ba5177e02b44088bdb1c822f5a056c0ad17a2057c5858019174a056ca6c921f1ff632245ac8b4120ea080c80d849521d21dc4af540ad82be00640ad8937243e3fec64480ac82bf006436e86cb29b900660ad815f0dba083413d8ddf0032487c7cf884b099e17dc2f18c45180e3ddc3b895508033057c13d816d16162d0436e8bbf003205042fb82371ffa25820a0cb6f02822e5213dc15f0dba2efc13d884b20320b6213dcbd100322044aef401980322efa106c15f0dba2efc7fd820d04f60de468682d9972a0574013427b846e17dc3aa420d82be3fec0b68e63046e17dc106415f84f61d540af8e6305b23c743f6895110750b6613d8bbf004e2e520afcbdb176646241ed8bdb04f62c9c58582d90d963c74408968f02be0adc4d0882f0a96558c7a8849282bf1b2c1bb880710225b8c3088fff06ce179c71790e900f2057c9a742d98d96056c5c18bbf16de247449295d525cd0abe0ae804a84f72f6c1758bd1055e36ec5d9863704f50abe0ad8b830bee0abc16f8d0d06ee0df416c42eb82b62e0c2fb82af05be1b2c2ec8d1306ee0b665ac8b270bee4a9c7e68cd1092a28c4a3942af8bee2dbc4288ca121923d220adc15b0bf20acc2a18bb301971b8c06588ca82b749dc0ad837306f2002a0adc2af05b22dbc58586e31436200c5ca8851177e05b40ad42d986ee487c57a8a1b04690abe17582af06ee281c3aa42af85b253645df8b6f05d62c2c5d286e31b862d047cb815d172a0abc98942ebabc60acc16cc5fb0ea90ace6b682df11a50abe309910b2de1073e16b81ce8467072c11940ad815a2d62010c0212bea586a140cb2729d6092a12cc759238105ae03f8f5102d60d0a118c0f504620a0412c909102ba1b2c157808d06fa201c73682350bf90ac604e8c0719f50abe118909102ba1dbc14094d32b4a4444afb82a1a856017a12cc259050308c43b780f52122057415395911f6108c63b795a501ea0a841be823110963edc3218c67050253540b294c10b1e3e3a118c2a10ede03d440a86372122096421f837d04f6201cae689892dd2311c15780970b7e17042e391a110d21844057952d013e02742c584c7046233ea157c37d2b760d1401c86950b9909663b78258854302343b795a501ea002c1c08ffb29a61c7c06491112bee50ac14494d484b30964a60425d9ff6002a12cd4d3000e535484880d12b4a19a4090872f01ea205400582a106fa096422582e513ba155c9498083247a05641ed894f25b634bc116961b04ba025485485a10c5d0a86a69800729aa424406895a50cd2048439780f5102a002c693874106fa096422595f7247a0b944ee83db030a155c94992db1a5e07cc116895314da586c069825d012a42a474e940a84bb1104a69855701ea0df450d8f7d2816062439084350a120e8c4b34259a9a603d41be95a5024256b43d94257890e17ec27f40f581ea012a0b1c1f50db20854157869b12fe13d40b1418181ba039445b40f581ea043440a885104ae57dc12c86eb04ba0a9c046817312123a5404182030ee24aeca3f81812b49097612b95f7021a09740468173121224844e0863b2305097612c815d04ae0434b3b8057298a2044ad281811e91096612b95f7021a0f8407a881510a20a0400582a729aa56a441d890b124620443c194fc84af095c40895a484af04341f082a104ae03d440a88511f66017c046425784ae50ac0ae425781ea2054428810d07c220449bd80572b4a0a841bc86eb1c061f1c1ae40f584b2095cafb825d021a0f9c07a808d054e0a869ed94d481eb03d402f425784ae455400580f5821a012c1f0825d0dfa095c150815d1f6232849ff85fd10761dc4b6784e701e90a86025810d07c2097437e8257274e200c41d93db0ee20604a6a8a692d9e439c07a4281963618ec58b425d84b21bf40908f49021909663b795a484af18dc12b909104b2534c12e872f298209ee365801484bb534c31d9091021a18dc00a86d90dae2c5c5b982f32629096684886370da200520dbc04d07be06dc52a4257821a18dc84880150da2534c9b891e28473202c4d38b1284171f8c5d741fd88d6049a0edc4b91fdd075648384b70c960aca0e3cfc71775) (q (ReplayFast.packedGroup 6 0x21cc2b08e0a810316b406c80810182009c408815d0d96185c40a8121020220bcb338ec7107628441f78f55168a2d5472b8b528203030401388110242185c22d81012b0a283c47785bb17f2521c57941018182050431f82310c6e16b406c8081004e2044090815d0d962054b478e6d236e133c48c8df9097e1844a4e801b057252bc5fc8a33168a2d4ca7081011cad05060609113004d020602580d9018216b430b815d029605040778811024252bc5fc8080828305040a581b101b2030430b825d037a2d146ac8b54837b03049c98a0f11fe185c11f8b071ab22bda0d8c0d90182185c5968d5900163fec59e414b969e16b4060814b166e4e4c50788ff047e2c020a5c15d01de2044aa2414181b2030430b80270282285443981b102962d3c5b28de1160106c65a28b5b1bc22bda0a5c0c10c2e009c0a08a13133228246318a0f11de41a46ac846d22ee3f6c9a685b50b761fa42d2814b07560e6c1cc8147058e04de09b816d91720b0a0a5c0c10b5a009c834883d1fb6185c0a08a0918c6283c47f815d16d603bc4e38561165505062d6881d02ba271c077959681b316b415785ad01b2050440a814a828303642d680ef0015036606085ad01b2050401340eb83fa546206cc0c101b24e4c50788ef0b5a0c9c30b82311a3a3e64ad140d981b216b4060804b02ba10bc11880eb1ff603bc4e940eb985a41ac30b8d1d16aa10945a740d9818216b406c8ffb01d6012c065c0cb02ba05b44e940eb8b5a03ac065804a81d70c9c0608617046203aa06cc8150182185c06c88510626404411889d301d73cbc9dc95371ac22bea06cc6ef0182205415983810bf208c4a8c84050b5a205409c95ef01b203aa09cccc11e9612147a840eb95e22cc4594887512ee4e9206cc61701b22bcc5a4887501d6215206cc61701b2038c0728afb10ea215481582cd13261dfc0d6865e81b3185c06c8afb0b42167475740d9862a185c60b87cd1486345c4ca8fd507820b3444240c18b5a205452580d9027206c437181e5166a2bfc61581bd169a0c5443f8b63056608047138df104623cb40608d3f274906f60d880d9027216b411a88151ff206f442841e58362036437181390b5a205404a91b103ea0dfc6608851207a3d420decaf5040106c60258139102a16b40f280d8827303642d68139028b012c0a0c42f02b904e610085ad1e5a08c45cc80d901de2cd40b9897708ee1ba457f8ec52cba2d3206cc5ad03622eec02581bd1e5a2044090813901b24eaa09cc1b10282051459a804b0b5a05740de8f2d1022034458d8bb90fca2eec57f8b77176a2fc4a53896d1c3626b41528637193625e42f540d1adb204e406841bd809620440d88bbb037a2ed43978b770b5a051459a8bb9294e19a460e8e9d1422034c27c895d103506f62d6804b036205745dd8141028a2cd41be8d110bfa036440884f8836305040a28b3506fa16b40b1c049055d051602b85ad15fe05045bb8327037a012c0ae941b076205cc4568909028a2d3490f942b176a058c58d87e51dcd0516193941b01c610146d7936921fa0fbc73088fb0406318c6738fdd163637ac0a2817b036222e446141bd97760c9c57f8201283605cc484817d05422d320bed2c307de4da469388a082c7015c57f8b7702fa0bc20a0ca4b16c6050459a880915fd05065b18b770b5a20540de820102da058c3658bbb163621440a08aff00ba074c69e41bd8b5a0abc2d68bf1176a2d8c40a80ef037a2eec58d8ad923c6012a100c5ad055d03662d682011636398c53c815d01b108065bb85ad15fe1e9c11d82010d9600cc5b1891d14222054428880122aa0a94ac9403386ee3444019881101ed08062d68200846f0ed426d4205973e2e845a48b170ce62e720a0d1550b1903064b488fb221d02b600c8021901e012a00ccb0b00322efc11b8021015a03bc0a08b40803308dc01080ad01de2d0406086e9172a00645e4884b161645d40718ba506be536413d94eb062e0cd447d8d3f1256176c102969c84f73fec11bc0c1004209ec3aa81fd869e21448ba41e580c2052e04a800a8183012c0108b9500322f240a58b41062e0184a75881117ae03044d789052ad5052e0a5802102ba3ecc00c8526829700645e48b8300422e545ac814b164e2c2c67c8b410096057440880ef1ca1052e00c802100c22eca058c56b058502b61578021816202b401085fb1e6a08da058c0191706052c056802101620bbc0f285f71096109c4f7880083cb02b45c1814b0bee08da0a5c0ad16b200645e480b117a2199c5858ba503ca2c9c298814a83cb02b46bc8020815b2efc0568ba503ca17dc010958118da1ba46e1956283cb02b45d285f7004256046368b2716de2c2c5c1804d03fa18dc5d992d5189a03e456888b1184a12540588019102207920fec0ad174a20f401085f72b025752056c0b10c7602b2058c1fd01622c9a175c75d024d07f60108ffb285607f2140ccf505010b7e3be8688850307e491440b1961600845df80b116b21b44b2e8b6f00323ecc5e48d21168102c601086d1069607f464480b1168107f611b85f72bc502c600c8bc903be0c5458580210da2298c4258f3520322e0c5d2804d020633cc9058203040e037c95d8bd72d3a02c44d787eb0d121e7c42b81fc81632c2c5d28103062a0c9c1a588b511ce2414488812f049e0cc471095308043) (ReplayFast.packedGroup 6 0x5a404486cd066e121c09f8f4b1b625a9410e8feb014a40948d08fe50c1108a609f86cd090e1a6c258822904aa1b02044c13f0d9a36c424396a5043a3fac0528dc7011205a603d927301da203c0b4969a81131b347cb8487027e3d2c6d896a5043a3fac05290250bf62a6434d91a11fca4a5c1ec8c41011108fe21c8261087502264098263109a18446f7907b1e2633ec0448253087108e631690b2843b1b346d8813f0ece1d5c6e3821d096203b4052862d1025087609f86cd090e1a6c6d896cf28ae1f0481f41698ada148a01cc1690072029209fc6cd090e1a6c09f816183de002a09fc13f0d9a121c8998db10ece266c3a28757102504fe3668db1027e1d8424396a514a21734078800a827f1b347cb8055045217ec24396a50d3636c409f81ef043a2aa4388884d01e2173401c816702c20d0c93c86bf06c251ec9cd843b070d08a624386cd1b625c0cb4d85652611087636684870d3607bcb528db11fd649cc2e691a12d36025a09fc6cd090e5a9434d8db11a8a44cc09f8feb24e6208209fc6cd0ec636c209ac6cd096e0454089847b2cd2116203bc7930fb9011e184853d013500f63338da7059622ca010cb4b007a011c5a88021102a3dcc114845700ed0086114804716a208745878af31466150c5a280211692128409a8b29169a57dc3d7937d0cfe250492e845b23ee106a09ac21d008e08a42a18b4515e600845a48b5109422c3c0268a33026a2d5436e8c89169a57dc5a181ab0cfe264445589410cbe4734132925c826b011c0108b4916a21ebc5a64021808e2d4409a86dd16aa1de47ed8229008e0084448823f0a860bbc1be819b047100860238b51026a1b740108b590452150c5a9813f295908fe09a86dd008e08749534135843a002c11480470a8604d41778455047e480cb6f423f845208e69068b4a826b34342fb92e30b960cf434d4047969a087c5a38135168a0874587828516aa011c5a18af305ba249c83492e6843f009c0564135808e04d410e86d71de20e0c10f8045054e2d6210fc047043a1b5c09a8ef118760e0a023c135008e1b5c9c08e54808f04d45a6821d161e2bcc5a2804d043e211c4258b5916aa009c2c48b470bee011c594879d09be137422d84950b962a7432e421f826a087c02286d116b2406411c421f826a087c04e809f047e2d3c36593ff2032342c2728b47004e2d6440687a0847f04d45a68b55168a08745878af3047e011c5a38027143a43045ac423f843a2c3c5948b55151a02b209ac03f047e1e9cafb8b4d1692087c10e8027026a2d1c12b8b4f0e5e09ec5a28f5d143509ee0b8821d161e2bcc51988550efe1e0438781f90c45095e0138b47047e1e9c09a8b4d16921b2c7208b5304ae5ba45544257843a002a11fc21d047e2d5210fc229043e087412b8a1b06fa017c5944257850a2d1412b80ad043a2c3c5948b5504f62a345a7427b850a2d1412b80ad16522d5410e8b0f15e601343658b4d0b1209ec2fb8fcd19a212543ce84dc84f70a145aa8b4504ae2d342c48af30d9602b410e8b0f1652013451995f720ea080c898845b0902137cb3789431296251c2a98c6911ce265c8b2824d05d2175a12bc28516aa087c023827b1691011e5a6837d043a2c3c5798a330bee344c66b8b4f16b21cbc023804b0896436a10fc285007e04d65a6821d16862d5402a8b0f15e620540138b47043e1b2c12b8b45009a162409a8771091e1bc210fc027168e20545a68b55169e087c4288d68850b087411fc04516b20a9c005421d969a08745a4823f16aa3fec981427b969a2154127c2cf009508fe3d3821d00960b3c041421d843a2d540228b59004e1a7c5a3421d843a1b643d38421045108765a68b51047e3fec10e8b550f5e2d2211fc507047e184c4c6806305de26342fb827b16b108fe5a8823f1ff62d5410e95f71b7508761c0898d0bee0874686423fa4f62d644c6823f046217dc099824e84f759dc0998b28849f37ec594423f95e62d0c0d5927b16b22bb47874239804e2d1a10ec6eb0dca0e0466b821c84532d1c013803e843f19ec40a87a7043a2d1439787a71686009c5a388151466214457981ab043e2c3cb6c86d9165210845fa8b4918d2217210fc58905ba27944db420d932a283c7ea8430805700ac017824e8403160c32c888b082107f610d8c9f02f1079618a92ca837b023c47c41b1940226645f7417393ee300c4fc80b3040e010a0a5c4350f9e10e2099c815064e009c6368285029604cc31b82310bd64b8c17784530a961234372869f07fd052e0a582310265052e40a86ef10022144636869e8283186c1144133902a0c9c0058c6d1fb103ce5b3802716ba0c9c5ad80f30bee08c45af84a1001605cc4bb85e11a063f62079c05f102a31b40138b5d01e6040634f80f784623f62079cb6b102a009c5ae8b6716c6087c42887af16be34e480c40ef804e2e1a06cc0270509030658092c3169d020605c835680c31b64365812112663f9c36580c30471009e06c8081018216b4013815d01de002c4f6806081b303641188839041a03ca06cc5ad055e02042d6881503fa0364a1580c1004e20440198121010216b47a486b307a220ea019c0f70065036606c800a80672054019813281b302042d6942b055d02062d680c1004e057430b808101de002c7fd8fd92b26271c8348a0f1412285441d88ff18c6)))) (q (q (ReplayFast.packedGroup 6 0x91c37e8a470fee27e44ff894715fa013492e84dd08b615fc2c4852f175e06645d9810f03da2ea43fe868b03ba0bf409341ed83de4e820ccc24703220bc45d4419180962ec43fb89f718060d2c2e8846d08c228d43c590fd1dfa07cc11f418d80962ec437e8187175205a433483c90682074c0f68cc30d5a3a9c5c388490e3651320c3c1ef03a24c5c1a040b7897a2dd437e82551632012c5d88495097a1fdc4ff8d2b128e204c7a18ba7079202dc57e804d24ba13742c48baf1092061c9a98c71012e2ea42368b86830f074c19e907d24f20b940c88187087502de1e48f430096378c1a0809703a61d4c57e907d0332063405b425586f65b845d481690cd20ae20b4c04b17622ecc3f989f908962ea2048c495048e012c5d88169097e12f435d84b70d722dd414a809104aa2c641bd8221226a2ea433487ef13f20ae42258bb28573012c5d883c91bc60d0404b81d319862e1a12acb750406012c5d8824702e22e9c20287f713f227fc4fb89bf1a56251c6018afd071e013412a82e509ba0b041749015057615ec5d787e71eb21c2214acba700962ec45ba8203080a0ae41128b190fee27fc4fb8d2b128e300c73083ed15fa09569fd838f009a0a5426e857f0b121e920b4c203092a2eac6b58c2502d108be1b784bf097a08b411794231a4a162a123c1db0dfa2d2c12a8227045e204c12483c9048e4f245d78e9106de33dc21a81151a65091e5a581db044e2c6410188490492074c1e4836f014a27fc695824705ca108a12acbab03b6080c12a80a4836706cc5d441db96960dbc9e88f2707b60da441d877103b62eb49ed8bab097e51b20edcb4b174e4f441ed836f014a20f431b934d13fe30944a3820b175e3c9ca29836906062eac16b880d17660b745d481b306de012c11d814f0bd601c4301811308f6076a16bc55315fa2d2c24a84b90966044c5ba81b905ae2e1c0388ba9249600f2105c36f27a23c9c1ed94530f4e48f441d8bad04160c0e25f839e85fb35dc0258bb1148e19a482e846105ce0c8457e892d01f602fc6b842f183de31c216ec04b17622e9c523883d0fe2190431f89f913fe31a461291c705e90b5e16e8bab174e012c5d88a47101a2ecc17887f113f227fc4fb8a0318d230946018873238e4d3468d8e7103f2188c5d782f5175207bc3a2869d0912000c58c89c91696545416b42f598d2464c44742f1901a095c5d942dd8d421bf45d3804b17620b741ed880d17661fcc5018873107620f43b89091059e2d2c57e8ea5248e51045b042dd80962ec45d386a10dfa20345d987f3059e27e45018b4b006e21cc1168b3306ca0dbc16bcb61248e2bf2167c31d07de012c5d88ba7148e347476187f30c8218fc4fb8c03267e1c5c3d442c78e8a1e4c7bb879b05ae218c8ac42bd822a17ca14cc04d01d10a16406863484f719a47444265892a012c1ad8bb084c70d1c4f3423d8776183c18a823c822f43f49b480fb022d098618a933e84af2ccc01b89f9014909566648e3e84a71c2438586750a56156c4a68508847f03ec44c42398e7205220fec557158104e61bd813883670d4458c41a180962ec43f98d67102a291c5d396f10419053e57e8ba7163206845ba823f03a6053c7a8938701a608e20a7c04b17622e9c58c81a116ea013411f81d30ac6043c3f989ff1a5641f415e836f069610145238525029e06cc715861309121734069871483670b941d18297031205242a9934d0585053e292807d057a074c0258bb10fe627e46bb8a47175207ec0dc814f206a314c14b81fc829f0a6439781b2821f1fcc5008d6f029e043a11fc04d00962ec43f98a011ade27fc4a389f918d20dbc5238341068a54541d180d30a4a206c40e81310e36196c32b915f08b620f441c91db08e61a745d441a180962ec43f989f918d20dbc11f8341068a54541d184831036207438d8613035e094c04b869d0e36012c5d88ba903421cbc28b922b175d094e5cb804b17622e9c3f989f918d20dbc8e395150a4a27dc04581b90e36012c5d88a47040608b45d5869d17521cec7e08667024e05e4251885729120d2211fc04b17621fcc4fc8c69047e4e1c1d18f51103a120c436423f974e0dbc11f81cb06ca0f6c7938d4f107a2e5c31b9040847f0cfc1b79083012e11e411f897b03ee493427182531e4e06249e4939b013a3df41b54253895a353211fc47903a6012c5d88ba903f61a2c1558bad031212b47f7418986de3c9c21a8d330312162a11cc04b17620dbc38a42299a52279a10ecd2703f22182037c3a300dd05fe3338877111d05a64ff80a482cf4e2c12f414d944a0c7c1aa413f8dce2a6209bc3a5062e101484a8f491e26356c05d8411081e4edc44b82c1113607ac4c580a513f204fc6bd89150c8e0ccc2b0945b035206ac91a40bb874a0c5c491892111fe2454199839928b60b1c0bf80bb028e04da09fcf13062e0e944fc8d7b0666280c4398915080a4254322840f0822516c0a686310176323a052c04b21e102263f989f71a8e14dc45440398d9a36c454c813f1b8e02243a8821d01da029401c83db047100e610e81690d9a36c409f80890ea200e43a2874d090e3e5c2fd8a990d3621340b3421d8d9a36c40448745090e5a6c389822882cf371c07680a502ce08e411f906882d3022409f86cd1b621c44b624089827e1b346d884872d4a08747f580a51b8e) (ReplayFast.packedGroup 6 0x280450181b1133221cc7a48f13003a04dc57e41d787c218c420688b902920a3492941378ee201bc5b083e1174e291c0d59033082a19941d383a905ca0b0444b857b08e2049c5d785830eae2dd436f87dc803b012c5d8806f16c22e9c00e87f31e263d245018873140226640e681b113f22e1c1f08a4717522bf40d59033082a0e9c1d48897024e11bc3d6885e801b356c18e8043001a10a200ec1cd03722ecc0378b6100962ec45d383e10fe6280450181b1133221cc7a48f131ab6424400e8ba915fa01bc5b08ba71e26424431b8f49140621cc500899907c2291c0d59033082a19941d383a90582225c16181270402485c871401d80de2d845d381371666291c1e7832d16ea2bf40d5801d082a080416082c2839b06e45d9806f16c20f8441e806f16c2012c5d88ba703760ea41d38613026e0f845238637212218ec320863f0cae1fcc4fc89ff1402280c6bb89471ade21cc7a484150582225c161825f113623d4093857d190214e429a8b8715fa03a40e68ba91a1e2eac4838b751ce64d9c33584aa839b20341968bad16ea48f49f041bb87c2448478941b980de2d841f0804b17622e9c0dac3ab22f220f20d9c7e50d02338a0c8c27f0081004e0098898829f0c6c1a4406f80de053c5d9418d9a9e05a61ed93ee80df0634037914d175d01be0c88169175601bc0d0d44f00150646849818d82d22eac31b909100de06344838b7503222ea40d08b4b00ae002c0b48bab174e012c5d8817306ea089c5d6948f175e18d42c4968a8343012c5d8806f166605a43f989f7180627e448a8ba70c7e190418a805f07de02cc87e933f04760b0c12f88b9193e06661c28040832306340c8816917560c1c1428a34832305a45d5909100de1324421418d80de05a45d5863721222e9c31f8641101a2eb40c68191175206645a5874b001506665c3804b176201bc59987f313ee300c4fc8d7b12762e9c31f8641148e0c5499f82c303321f9433b8675233e13c41a680dd15c20a6c199419980de2ccc18a8b871af618dc523892d0b7a2e1c0b48bab00de2ccc0258afd0ea6100c07c81bb1ac506465c3804b176201bc59987f313ee300c4fc8d7b148e19a40c88b4b062a4cfc49682c30b7a142c039419180962ec40378b330fe627fc4a389f91af624ec6bb816917562e9c523866903222c64b888b75118e013c85a41918cd235ec49d8d7703be2b243448ae118961e7c8cf8880831b2eb40258bb100de2ccc0b48bab0fe627dc60189f9122a0f6c41d87710c6a1e2c161825f1172327c0c684bf03222d2c17f800a832327dc6018e3b11b106361ed816900de2ccc7938b4b1cca23641aa805f008208ec1c24173844e3f8479393ee82e31aac3588671094d05a60a78bb300de2ccc18b804b17622e9c0b4880d175a1e0c3378be319964014738934d1a3629242e9416980de053c5d9880d175a012c5d88ba70fde27fc61289f9137e19bc0058cbf0f0638fc51693db1ce24d3411d815917f222cc0e0849b129e39320a7c06f04ad046e1e087370de502e63bd811a814b161c3db409187ea4f8a037c091175601bc5a58ba72056346c8a18baf01222eac05c8bb300962ec403787f313ee300c4ff8c2513f231a45a58ba7148e471c4e482f50365024604886a101722ecc03782cf169501be05c8bb300de02945d78169029e089ca18820b07b642ca0b4c0b9014a2ebc5d3804b17622ecc3f88d1913f231a45238b872de206c410e40a580de0d2c05c8bb301222eb40258d93029e068431b9091266e076c301822f0bd501be05c8bb3174e291c5d580a513f2359c634806f172e424485991d3034236ec106814f175e186c1a88473175101be5d5806f02d22eba037c0b9176602945d58ba71a360d2c0ed89ff184a27e4634836f00962ec452391c7269a0bd45d48351029e36f41198b8701420b44037818882d302e45d9804b17622e9c52387ca8173024485140ab81720d32048c04b176202445cb8ba7148e02ac5d487ef13f227dc6bb8c69180634fc0b88bb31c96375c08783a303a6544c16d8b4b063a37d41ac81bb02d105c60258bb101562ea404887ef140226643348b970dfa2e9c1e481710492074c3568ea710921c6c41a90910c26353c32f83db033a350a0b8c171169502ae0b88b4b01222e5c37e8ba7211e02ac5d98855034218d44be814e815702445d3908f172e02944fb8d3f1c823d8c41c8baf17561dc436483070d7a3ea424a80aa82e302445cb8dd3174d05a68e380b7024e0c7442b935b238e02dc391410f8c361cac70740b78e5a0ecc81a409180962ec412387ef13ee300c04880b71c7643f205bc6371a3902461238171021e2ecc0258bb1174e02dc05289f918d205044ff8c251aee1bf40488495048e291c5168bab096e1e5c7bb8b7517521ff449981692b06375c30e837b05362c6409381d705f9043e05280b7021e0b8416983db174e1bf40508091092a091c2e889ff128e40ac41d8d5b27b618d45d58849096e3ddc5ba8eb517521b5458c817303224972087c6fd016e0244123818d021e212431a8bf8821f1bf447e810e831b0c040b8d111175d043e1e4809d05c6585421d8835036a0aa44d88287039a4d4a05bc49500962ec405b84b706b62eaa05bc0b704ca2eaa05bcb75012212fc7d580b7021e2c641bd818c821f06e425f8fab02e22e9c0258bb1092a)) (q (ReplayFast.packedGroup 6 0xf7408080350bee328400e80d9244d00d606c806101022ce401a80cb8db2108201ac061166e036459e8b0d015a007c01083dd00c2271c01a40818152018400f8e65074a032c0db80f50666034c04040f5803e008450f88fa810317dc054801f004202042e5848d097a355c96a40cb803e00841ee85f700c239940318245003102a6030800b01520364377842081530abc00f90690949007e10f80f501b201840be80a901ee032c5978b5d171a0c5c1d2942b085e2be4b1b8b1516e242a4491892511c223fc7bc8f55003e1a9a080c06116720364a8f8923124223fc01b801900c601540db8777233503de05480d900c22f34a15859e815301d41bc80f50d4202a415740f581960abc15080612235032e03a942b017a032a06cc0610016011400c802700c203645978b5d006e0f8449096ca81b30364a1580450202006206cc045003201840be82af00ea032c01080f70bee13640998e0a8197018400c8c6d26f617dc11891f91e2603ca03ac00b00c3082c065806100ea04da030c0f50196018402281ff01b2006207ac20b00c203bc52c407581960dfc03a80570dca573413740ef82fa03d4100908e819701841058075017a0064065812504622962065c0bd0032009c105806102421a9442880cb0bee362c7ed40cb817a2144030801901ee0dcc00e9155190e005203ac06100ea03bc0658373140e05740cf8045046903be03a86e300c20dfcb3b9011198207d40ae882b033d032e03a832702fa07c40228543019603ba0f8c28300eb082c030817d00ea2d9c5e08b0303e23c7c1158b1f045e011400c80c321a508be5e58121179a5b54a1d422bacee23a20f8c06100ea2c0c0f89677055d07c61b98061178207c400c802708022e320f8c061163e082c5e58b6702fa01140908bcd03e2512203ac01d041601840ae880f08020dcc010906900ea13649ed94fc83e33da40f8419f80325bc40138b5d075634b450a8873033e3fd477886e92cc1067e0138b5d1a5a284c4cc817d15f206ac118865e80eb03dc00c4061817a067c0be8019004e08ac0308b8516be08c412683ab15f62e844f18993133a31a443985a722462e6c4bf8b1680c308ac125823f0db208bc1b98019004e05f403a88511b1634241528b9110220182117c24b045d08fe125823e81df03bc00c423f8032009c0be8851100240641528bfc845708ac1268c3a84570064013819f170a35a412688508403203c00c419f849a00742e888110242592a0becb63048e080457f8b6302fa2c6c52580450032009c1d58b89047e0f841278bb7024a002c1b980210a8643e44fa84d9176a20ec176841104561e340cf87390951093e5b1817d008a00640138b89047e0f841008b1b0da20934a0d8b350706093c42086371bee4b547c48c4c849f1b44022801907561dc424f824f11fe285c1998c5d176a034c0e98f772d9e2904116892e849f1b441f080450032009c5c483ab122e283c1cc8bf51c2e09d4380871b0c262ee429f9318849b0114125c2a7003108fe022823e849308c454a8018848f2eec1f088c0842b29b44f89378840308045db8b6307c200749ed91e2840305f41008049001508065b1817d16362eec10a86cb176a091c406801907560802123cbbb1772048438e9425015908565b1817d16362eec17982151772048405e80190756548a10ac85b100505f6123817d0152087c5c4417d95fe0dfc12382150032018c47188fb180601145dd941b06f205f4010421586f2091c0138b890d3e0dfc59a8037124224241bc8021042a2ed457f8b6317761cbc71e82490815085612380230dca00640138b890bee1a8c10a80212d72506c1228b348493047c7334247817a08fe00c823108ed06de0928b67176e2c7c5e681b7160607c61f092e6836f04945e68bb7124624844928f552d9a04840db8b39006e203400c41b791c23c440db8b7b163e2edc5b3812506e62c0c41881ab009a182a0dbcb1f16ce008478f8125179a0bcc5db81b722722c0a0dbc4d9055d04960228019004e08fc36e812516ce2edc5c68d35036e008426c8de1160506de0138b8d0bee370c59c951f006e2482092c0450032049411f86dd1a1a07c40054125804e17445ae8b89162a05745b881251a5a283c5098a151e22242c7bc899910e656a457c804d201e524c0db423f808a0064013823f16ba2e2458a815d171a2dc45c581251a5a283c78888ff1216285cad48b2f00420dcc0378af901f23c0a11fc045003208fc5b38bb7160606ac923839d1246184c78889ea847f011411f892109d2082ca7e423f803235dc634823f29e20f84a3e86671b6a2d8c7428d1b08e508fe00c820b01863b84228953c83e30dcc0f88020845f41a4127883a8417204400e420187c200d20f8c045063a17dc1f78dc518d20d2c177861329fe1e9c1f7831d03e22d8c5ad8b11041e3064026883b121a243c3c7878d1a562664125824d17be22ea0f8c0451a5a00620f6c5f71a1240641bf82ef0dca27bc97141e5806e24220edc3151ac64da40f2820711a10736136885483830e0466b41b9865e1d7a09bc1f10039042e316801c81cf03b442940bd901e0072025cb5d165e5294464804b2092039c7cd810a810317dc4e2407580ea0062037c3691cbe4de2008ce3f042e07040088e4c809702f4040401d839a01bc5b0804b17622e9c0dc8bb30fe6) (q (ReplayFast.packedGroup 6 0x283430b8c212c4623bc1b3806f041a0fec364848b03950ace0f78097188e09bc3e992c0855f18dc0db42a99ab60b0a153c1a5054b1d7441d42a1843e1e5c75b429d8c3230fa0afc67b017a057a14acba1173e1c7c5d2424d849a2c2a148c0ef0e3e0362146cba5015a36745ca42878ee230c2108c4a7127224fc1a6821103e50a1614e82fa82eb18ec0ba40058e3e001200ed49d003904f609e801c8507146400e42758c52007209dc13b003909be28a801c84db192c00e42698c920072132c5130039035628e801c80a31c7c3b985890f6227744df88e51072190468d89df1ef234dcad7859b052203549384025804a12f43c2402b8056014212ed07908c9095e8c0806084ab02842f1424f93aa11ca023c6ed008d08de1d9823683ab0754875424d905a02b2125c82701590926392894483031b84b5940fd805a0602000c00101f9091e018888082331b4c08c42458db627ea11fc36f0b1508d665a80f68467331c07b423188a64542117c611003908ae2f9821f9f8a007210ac5f30ace379c261420581b204048ee80a884031f743ec8301019507fe1b281f186de0dd40054007800e486a0f6c00721b9072e00394c68383001cb1241b7800e1d4a0d1c0070ba9067e0039160831b001c88a417d800e5bea0b2c0072dc9058e00396bc82bf001cb41415d800e58720adc007147905160038948826f001c5424133800e09a2092c0072b1104860038b248203001c5de40f7800e297a07ac00716d903ce00385fe81df001c5ea40eb800e2d5a06cc00717b10346003884c8197001c42740ad800e2f72054c0071701025600386008103001c5d14063800e180a030c0071725012e0038b3e8093001c5844045800e1be201dc007179d00d60038bc6806726ac1fc957c8047168430b881d1e1e283c50481ab034623bc6a48d470b6e17749108d51059a2162010c09713ce3ac42e5401f98d224ca00cc545210a166200ac1f313b1001e00e881100320f5c00c8007003e008c1be86370492343400e801505b220443a08020804f353c58d4019800e009c1f7801f004614cc022804b0031009e00e80450032007c0118c67000e20440b24007843e007c011837d02c6001c9178018800f00740ae8007099642a45c88b89003e008c1be8027102203440908b8f17f21c7c0108e5724e200cc4ee844b297d009e00f802306fa001c26582310bfa347441e933d1a220f440104023817a00d401d8019004e2e440118231170e386c8fd4023803200ec0138b2f006e264c4848317171200d400384cb2152008c024942b14f22be4010866521fa047c30640498076006401391a8806b00ec0228019004e2cbc011801f0c8600d400f403b8076008c00f800b285658b40248020807702b440a80230016007c2fb8f9f0075012e118883c8047007c12e801d1022585c00e801f101e00640ae863704620054686842106ee4a9a003c0070046087c5b84049803208c468e4023800e008c157801f06ee1b5c97a804b0092429c04a404b803e0ddc97a8019004e2e240a28b85031a002a011c007028a008415780230032001c0138b851ba62e22011c01f2c5a463c0054007803e008c0258f350bf601840318081015217c421f80550196036407592db1a5e001c08a8f2325aa27a407794ce81d7020400f80550bf635f4793841f208212cc2b495bb18f630dc55695e8800f007c2fd85f10032001c69781151e464b5431b820b2991036605480cb0102007c02a85fb0be23cd421f80631c8e294c5e68bc1163e03ac1ed92db1a5e045479192d501b23b84077c8110ca202842b48233186e545206cc3f3003e17ec2f880190e5e114406c89dd183a28444ea917b238e11cc3bf852881d7007c79a806301520df4686801d002a204431b934a81b3007c04080550bf635f4343868503a6116ca8a8ce1035e151c20f84fb1d1634ba065c01f01523cd403185fb0be210fc00c8021063a0fbc0658bcd17821cbc6e2845104163b82065c02107de31dc01083ef063a007c79a80a90bf617c421f808116462f141078c19121a30946d380eb092a27a2054c00b0103007c1c0815e80c70d3c00f4061803e01842fd801f1e6a02042f880628103007c1598e3680c750f400f880d2ab20704102404b80462dcc2fb801f00c614cc2f8804b1f7e00742fb801f06fa105a025c02316e6007c031837d0a6617dc2f880190bb22de416c8021063a0fbc0258dc480eb18fc38b406380462dcc00f8b2d00c6211c42580751a1a017c4cf88c480eb2cb400f8063108e006401b890900462dcc20283d5223d018e596802316e6007c68480358702017a011c02316ee007c01a80619be6286a01ac01f1e6a17ec8d9801f140a335c72340238ba2008c01a801d003e17ec1bb8a0502be286c657800b100e005410a8def0aea022c0e5841f19c100d605e8035003e008c1bb86430ba2082cb0c404b88963d1c00e40358032007c011834b006a3efc1058164806b007c011921f16fe1ebc5bd40239ba6008200fc01f004603ba00fc01f1fb1008e03a803500320364011815a806b007c0109069006a17440308e6502fa009c4e38b2f16ba28fc01b8497121224849b7804a806b036401a806316ce032c030803500be2caa031c0a9006a018459586a101e60064031800a806b02a400f80d9006a1a8403a806310a207b201ac01f0042) (ReplayFast.packedGroup 6 0x16f48cf4305a2de5832181c317074a4a8471943018f3e049a17fc26f0aa10bf699f87a885f7300c7ed851b06a9085e16181f9029222242378d0e8387070c10b42f59aee24ec49689f318a902ae69f85a1112a44fcb5f83fd01550b862d08008820f1914083929c802b00543c842898d9e5b143a582e10511053e18c814e85e74cdc59c42f187c22d8a177c1cb1c350bb6789916f10710ba61b38c7d022a006c76d82e78452025c2e085e71a950b961378096811708b404541c79772071c5da42e388f25a6a16ec6cd096e1e1216dc0c3020200d407783051ce90b6638687090f12142216bd5050ecd0b4e105800685a327545f28e8480ef44b429e90e700ed0ae67aa81bc80b31e0402c41ada7ee40ac41c877f03590ade1fa83f709810ad614b8829050a3a1423588f70cda51e434642a18b120a843f784190f022f9c4fc861d0c3631a4414829710350a9e10580ee85431fbc64c89a6837b190431f88370f7258e48f381bd050908463bc87ef19962f8c6dd89ff0b4616842d2855d0c8230941084231817a15520afc9ff1eaa27e44df8d770b5a132c3ba883b1c3618dc0c28907298219a438e868512b2310c2ab8445058a10da04ecbcd0e3e2f42014d2f9005101ae00d8ce52345017e1e58804805300a400d400382be00d438d809d00be012c00181ef00d5033e3648c590d2d000e0af809d00be012c38d8035000607dc035d159056d000e15b815f000603bc0358061013a017c02582b50e3600d406786c90d2e116c05e823103960a9a118c6c90d2e377c7ba82a105720aec25b82311bf2056c00ec26d003a08ba15dc7852ba2045411f42b98d92377c34b80cb2aca410c1188cd0854f02042d08ebb054e25a215ac1010c2e0aca150c025054237da153c92b0dfe20e202fc05f019f033c15b4289844e33ea067c15f006a0274144806b00c2000c07782a7056a02042d080350e361b3c080869708b602f40568617019e1bfc42a42b587b61d2c1f780ea854f0a9c0e5883c854f0c2401a871b0d9e377c41d87710fba30c48954289813a057c38d806b006a5b74025806101ea04041f0919d009106ae0ae883a813b001c0c6815f006a01ac04e80ef007619bc0038061020202f405682910c2e0d4402581331c9228442d285a3107220ec4e186410c7e068e1f881f30346254c8b5409d800e039c05e800700d6018408080ef015a002c395818d06de0272076c48508f63d443e2897a813b00ec07b8d1b0512185c40e823727b501ae001815f006a0404077871b00d602f405682910e5a1cac04e800701da1b8442a800b01022fe4075836f210605864bd848904ea5a8c2e682bb141503b601d81010d2e122407681210016311c841816106de03aa0b0c3ef185103b601d80f70302050c0a493db1a36056204ec101007229a43648131013a0c240c08fb501da05840408fcb1ba62f8407541618d923ed46ef8a212256006c3ee8a390ee2039e5fc80ea813b45640b086c9026229a4080809d0102002c04b8f51270e374c075409d8d9204c434b80e712c2007404e40e780721b246ef912b02621e14005815b01ce311a04ec6c912c2044c04e92790b82087c2f6415b99ca0804a11413189021a5a035c2b301ea057c01a85ad0006040407780f70e362054148872d0e56032c0358613102e187409380490356056c025813100764f6c0ae897d02420a9c15a415b81ea0404077815b01a6173424380a905720cc40e991592bba00ea15cc1ab120635ec4cc8921219a0cec82483e903f1056e07a8101066635ec490924680d70124077872b0e5a0a440af80350006040438d815b00d50ad68a380a8854f1cb43958179113e0134074867d1161056e40a80cb05a604c601c96dd057101ae07a81ab01ee012c0ad8f0f14e2345c320863f07d2037c45440038006012403580f502020e74159406b85ae0c9c15a85ad0092000c07a82d10242057c01a810101de03dc29c83e100d604c402693db015200e401d406b8356373c973918d08220ea403541318356248c7888131054e055444d80e88573456453486c905710b5e168800a856b0b4400582b702be00d403082d1000603d4080804903561fa438d82d703ee0ad4364869708b602f405680cb0c2e55942da857b1b210ad6077803b27b6000c15a42d782be00d400180ef0e364564169c03b056a4f6a168c15f006a0acc14882cf83820c5c4be804a857307dc13342b785220aca15ac3e101e90ace05e80ac80d701ac4e787428007000c0e0419ba9464faa070c5970569000e00183170095000e07080bd015a0a440af80350e360dbc00181210566066c13a816a8567184c05680490fd21f9c08080ef01ee018415b816b249a096476b8325064602a43648993136600ec0038bdf0d521e1c44140e1817a02b414880490fd2057c01a810101de03dc18b804b05660e8c1e28f51078e4934192832301520ae40308617103a283c47785b70b6a038422f8396857312244f08c0a856702f4056829102be00d4077836f270e0d040f782b30e36000c1b780f7064a0c8c15c897b0576588c04b823f00de164c3ca86c90fb10aee926847f141a09bc8fe814514d211642f393788567057c01a836f068207bc9c380bd015a0a4407780f70e360c9419182b30573050c8b488ed08820b9a159c36f068207bc0019387020203dc4bd82b300c2))))) (q (q (q (ReplayFast.packedGroup 6 0x40f689f9177e2f6c53180b5005a0c1c5b7402d817a000405a81ed13f2312c6bd893b177e2f6c5318d19005a2d6418a902b27ee0b0c2de909f233e24b410890ca805b02f40168001016a013cb889562805b000405a802f005902d605e8b41166a02d459e40b1817a1fc44fc8d77194627fc6128d7b21922f6c5e8883b1b5220e48bf8499030a1574463821680db082c061404f805a003c05e80010fe227e46258d7b127635dc7288b8304ee05cc121402d817a00043f889f91aee35ec01689f71a7e24ec0078b8304ee2f6c1af8ba50b720bd43de8f611a4e0374058402f80021fcc26586a1005e003c05e89f912760c3c4fb8bdb174a2d643de8104805f003c05e82452ac5008e05e8101015a072c011808080030004004c061009602f405683170596082c05e80ad0202185c01a800301de067c16d82491c86169412d4001817a016c05e800117922ed478d8b36800302f4000806d0fe627e44ff8d77127635ec4a38c25005e0394004846d005a003c5e88bbf0cce126417a87e9009e0c4c30c81b0805f003c05e87f313fe251c4fc8d7b127635dc5318b8304ee2efc5b7802f1896013cb5f909f05ea1f9c335934101f90396000806d01ca003e3f989f9127635ec6348407001e35dc016829e801f1f9c00740e5817a00043f989f713f201b41b5807316b2021606d80bd177e40ac53194d905c22e92039c3090daa0c92036c0bd168228bc59a8b2d0c2e1fcc457846d280227e44ff89f7140206c4061873b0e7238ac3f287e90b4a168c49d8c251806266466185bb22ee054c447814904822ce41618b0d267e364c594405b86ca2cba000c001165e082c1b04001817a0bcc000802b97923c6c5da400185e6132c00080098f4e1fcc4fc893b18d235ec0048407005658c4007829e80571fcc4fc87e70fd2091a004c0bd0fe628044cc89ff184a27e46bd8d7714c62f445df8667189612640048313125a493c32093b7036216148ff8619024d002605e8bbf1a361fa418a830106ee1bf42e881c31615000605e82f30fe627e449d8c691af60df4b18802b00020b2c203800f125a002499b971112663a6caa685b100e5003e3f2866d00b5002605e8c6924c2288c1058932800302f41be802b0fe627e46bd96310d420bcc26580012e22036c5ac4001817a2efc3f989f71a7e27e4a6c835f174a01b414682cd065224b400487bd1ec2113c000800e80571fcc4fc8d7b2c620bcc265802b010a4cdc06182df06f102163f989f918d2101c6bd893b18960dc41ad805b8cd6016c07e81b3066900ae05e87f313f235ecb1889ff1a5624ec5df8b2729d6312c04283310b663bbc5648ae101ca19ac84f877d00560a5c07e437d85e61e9c1bb933706010de64578b1a860302f43f487e70fe627e46bd893b1aee00b41238bbf06022f5a1bbc0bd0fe627e449d830f062a1fa43f38a01133227dc12394d9177e2e9408fc7bd023d0bce05e8b41145e2cd459b88af0c2e1fcc0d880c30e7627e44ff8a0118d230944cc881d22ee0ddc1df9397111e0bcc5984377817a2d0430b8a01133245dc4fc8c6913fe309459b873b018606c4517817516624cdc59c91c7111d0dce071804885970f0c31080e51a2d091e6bb893b18d2312c496840707160c6c12394750b710a7e3fa89f918960dc20e1c0bd0fea27fc61289f9189635ec49d8d770cce038c5318be309a616e418d8467029e0d344e588d712725c246d382cb03864cb476a829f0e7d0dc63f789f918d2101c6bb8e991872049c2c28be30636091ca358cc486db435c41e42df83be1fc44fc8d7718d235ec625840707164db45708127048e0b7a1b5c0bd1af624ec6bb8bc9170609dc6258243817a2c9ca7593d9218631548ca93d525b214e414f80fc81131fcc4fb8d3f1ec20222039c31518d235ec97f892d048601cc2d188b686c302f41b0436583922e521b0cb8b171e2e54392934484b30c2436a8e0482d709640b540cf819e37e479f435d96362d345dc8a5d176d0c068cf830086b71f240ef8ac886af18fc3c48838869f34745a943498c7644746ce43439bca22fc0db432586ea015c70142118ad6052406b81e1066906fe18b832506861fcc4c295bf13f20eb41d7838d07e60fc46bd89bf1dde32cc68c84f109b606fc108852d17950d0e5138b0506862c0a192c317171e2e343f995bf064a36ec4ff83f307e218ec31f8c2503d654841a3d1f311650d0e3378210867f00e404a851f0a220cf6793802881571ef4055815882d305a441e433b871a48f219bc589037900262d0902b001106668a180b321fa0c741f7819886672d348a18bb6865f1fcc5c88b4722862e3406dcd1d0c6e036a083d0fd01f6010a082c315020e49849fb8c4b0cd6097c640834923ca0414764432b978a30cc5e94325971a4b4c5c7432386e25b8218cc1a907521042189c6670fe627e468d8c4b17c616f416140a38c2a028a188c2031eed0c066bb83010f3e24ec3348c4b0b0a24b418d82470b720caca5e41dd8cd21ca40ee411f859a34fc49d85a11ec243548da892d213e0b0c1928323015621644468281023e198a0eec1dd0d0d0c0673b830081b727dc60190fd01f206da018c729255e1a1a017c0db233d00b6018802d005e4e7c5174235846a28ba187cd3b14850bb6b02937129a60bb2183cd771af61ccc49d8c0f034a346462582c309e2) (ReplayFast.packedGroup 6 0x1204243946700ae3c9c224827104d21a541b185f3042a3f2205fc34b020a1b8411d81c5023619bc3f989f913fe26fc612934d1ce20042056c10b04ea01fa000c03d0202000407a804b00cf0acc01b83e11242453c0244001807a02fc01a8001026e036404081cb0202012c1598125006e34744bb80eb269a349c41c9347044e0b0c12f87710d8e03144538a74800300f405f81cb020200d400080ad00cd076603682b2815b3474005944f01d5019e2d6803b00960acc03387250f0602b20adc75d27ea07e205fc5d1007a082c00180ef033e00f40258035056603dc00085ad02ca0c5c1d880c90cc2283c0ec8fa312aa417405f8447002502f605e815a813b02f404e4245817a0932121c0bd0519090605e8294847302f4aae4201817a080210cc0bd1501085e05e9538842302f486441ed817a092a0f0c0bd2b39077e05e89d0839b02f413b41c3817a5a720d9c0bd2d6906c605e968e835302f493941a1817a55320cec0bd2af5064605e94d882ff02f4ab44173817a07b209bc0bd026d059e05e963c82a702f478e4151817a4b320a7c0bd29f9051e05e95d4825702f43b5411b817a2f5a068c0bd01a1032e05e80ca820b02f45e840fd817a2e0a06fc0bd1791035e05e8764815b199c18b803707622fe47c889b30cc221dc71f8499269a07644594067817a199c02580ad01ee0c5c01b83b1136621dc24c934d04be023c161889f11e20314033881b02ca19845078a09051e25546318fed028e53ba033c3b1062e1cec03390310c3a282468b897518c6051c8dc40c5817a02b402583b101ee0194033881b02ca198450780d703c23e8c12e40678e7608e2032c3b1062e187406f8d16807b02f401e8bc90fe205bc59b403d817a00b401e8f010fe227e4032803717a1019605e802d007a1fc44ff8c250cce21dc24c8e47000216b478081c909e620e432081eb0c761aac41d800b047603f41f78346807b00b401e8065167202f45e88b670776294c5db87f101ca38ac4fc8a011ace187463489990f46101c0d283e915622fcc5814065807a00b400087f113f235dc65180bd0fe227fc61289f918d235dc333806516822cd459580bb034a05440bf4065817a1e9c0e48bbf16de03143f889ff184a12643338877034a07e447a82c312c6097c501887313f235ec6bb806500ce0ee40d482bf03be3bec65d83310e7e053c2218a2c818b1fc44ff8c250932199c43b81a505862274501887313f235ec6bb85ad018a0edc0f0924f26223b4418d8db31b9d03163f889ff184a12643338877034a0b0c4fc8d77029239cc90b90ca816b02f4aea93db016900f601e81c90189039639c861b1c1d031659a80c5005a1fc44fc8d77194631a401e91c7166a199c3f889f91aee31a405d89ff184a031e9a6817e818b00f401681c9167100f605e802d00022d045e8800b01ca02f45e887f113f235dc6bd80fd0fd2493c4ff8c2513ee12643338877180624545df934d03d6023c45e88f1007a2d6478e80b321fa4f6c1098190807b02f45e887f10cce27fc612887709322efc9a6808f11e207ac4fc8d771af603f43f4924f0ba208ec5008d6f137e24542d6834b00221bf48f9803d04fe11342d58b0b017e031c06292c502560e841d1819d07b64cba008c0bd17a221dc12f8c9f03e6254c5eb9569002103f605e8bd10fe227e433390b481cb02f45df8ba51ec6480205dc73b10360a6c343402d805a0724004402d805a02e63f889f91aee26fc10580bd17921e9c5eb95030c56256470d923d058a156c1c88185137502d605e8b6f2baa0c0a058cc0307de31ac41e402d805a02c44e3820b018640d2058c00b047600b40048077817a2dbc53195d5062e0e947a48f131ab602eca3184d108220b0444b88f505ee01940349399246e075a02dc3e7047900b605e80090002002c02d8bc9178a1b541848077148a00b49a24077817a2f145da944f169e2f2452784050d422e6ca6088550fe601b44fc89f71402359c81a8c69180634fc7e98999039a3f541e088191a9e098400a861b056e157c977405b8012072405e8009001608ec5ed8bbf289e2d643f989f913ee016c6bb8c0304c240ac35083ef0166356c0a6816680b702f4005800917b6016ca278b59177e27e44fb8c03017a40ac2e88a630d4209846bd8d7717f20fbc6ad87a9001a07e43cf87271a62049a02dc0bd289e49da027c0bd174a2d64585963f1b964202016c71b00ee030a004c00b005a08ec05e8b29166e28bc5a086a10fe227e463480091032206c0ab8b350c36464c3f889f7180627e46bb814911ae0c741f780b3267e053410c402f87de4dbc17e402d817a2cdc5a080010b5a00b43978be70fe227e44ff8d7718d23d5440d800b138e02f45a0872f103628bc693802f00ea3464127883c805f02f46938b410766101411d81570e5e28bc45287bb048a0ad4596402d817a1fc44fc8c69005a2d0400493b2805b068459e402b82ae1a1c739829b09ad002605e806d168100060008008801f0dcc0b24001817a00040158c61017a0004015800f179252fc5da8b37178a2f043f7811b1d3227e46349351017a2f145008999179227e46348819149e052405c893913fe30947aa84eb036231dc68c89a30592479c8ee8170801f00040078001016a02c4015c0bd00b600b459b80bd005500b60168001001f003c05a402d817a)) (q (ReplayFast.packedGroup 6 0x1a84075815d10fe1e8c47f890b047a39144908c6917ea385c8b29347181e0292005c0010016002403286cf1b421dc4046403d801e002406c802d01ea012c07b82b300ca1a8401e80eb02ba000418a887f0f4619ec47f890b00b624846348bf51c2e45946078d5b26de029639a8155115100f60048001024a019400780a480131fc45018873007a0024586803d001e2cf40168b2b1f9e47e40c789c7106e4412004c00f007a00b4032800901c6064c35740e3805a00f403296c50ee2063a062d23d018900f603281c901c600fc016803d0fe227dc6018aef07ce3a5441d82030ee251fc87f40e3839200f40168aef00ca43fc4dc8f48814b082c144406580ca003c06c803b0ef20236016818c80cb003c016816f00c902265dc871f177501960ce8104806f082c148402d805a0494016804b000200dc03281cb020202046f48d1d01d5019626480eb17f20acc3b8947f040607940594037805a0494016800f01b200ec3bc8101006e014e42a8080806f00b4080804b056600dc03086170092038c18b860c806f00b401d800f01b2000409f80a90202162411d8779009603dc15984050092019401b89dd040a58e40528d271051013e67f8088805b014c0b4802d011a00fc007921d21323f3c67e84050276029c0c887f313ee28046018d3f1fa6266468c93f71072097c3b88c8102ca03f44898895214206b40818ec5009e16a436781db185d059605386a1099600e4951824323ca5b1a09dc00f011a3f3c0b4803f062a014c016921d21321a8420285d1219605cc4ff89f71eaa251c6018d1927ee40ac12f81f9190223d40b280fd03be26044518c2f02761dc4a3f82031ac60d5409183371b1d05960b989f7180600b47e7803f062a059487f4169811a014c0bb819102d243fa0bbc00f011a487484c90cb0fe634645008d6f13fe251c7aa8053005a1a842e884c9185e060407e81df009a05dc4c0893f03e619041b64181986245140d1408d8302003c0298405005a1fcc4fc89ff1402359c6348f55133207245178b35167a02345988fd5059a05d45978039165a244c9db81710e6e206c14b8934836f2d240ba8b468303060400541a3896e1b3475181350be5060611d8053001e101401684c903922cd459e8b290fe627e44ff89f7127631a47aa8c03205634649fb81f911ea0604596858922c604ea0c0cb35001e40ac5788b3d145e00e40b28b2f0fd20c7c1908e75053a1cdc43341719a320b0c8e5814882cb00e46428c3104061dc41ac883901f20aba09dd639050a1ee207fc8a50f6102765e59275013a07f206ac64507e620f2029c00f02de33f47e79099020a432c90e87ef13ee300c06a803f062a014c617820f1ac603fc07d87ef13ee27fc6128dbb1a361bdc362405382de035401f90cb080a08ec0078105243a1fbc5008d6f13fe30947aa9099042207840b28dbb07ee0fd468d81bd0c76097c32c887b1902014c0c0817081ab002c11d834b02de3f3c01e800f243a041484c8405042207840b28dbb07b603f40c89467027604cc06a81be83030d4c097416f801e07245178b3516721f2c59e4165820a003c90e90990fde077c0f08239057227fa0a0cb99176e2ddc5dc83bd094219bc665413b827617d42f58ee5043d04ee25784b31e4e519a063cc69238e031a099c4af207104263f88e0f1c5627fc1da8c251ce2088a03bc311016501ce112951c80cf2df46b88b0480472fe49b7902d1141005e07a82d31e9100460118060801f005c00880610416000c025800f0565004600b81010096019c00b80110016000401c8073041603ac00180770396347203bc00114d2060408582b30d92377c510821f003604ec1178f750b9a034c0b24017801608ec00b87a7021201dc7e74109802e1fcc4fc8c69006e042200bc247002e0004008813300161fcc36492a302820d24053414181b62bd401f4133802e00443f989f71806002c000803914d21b240c080730416042c01f81331ba6029a099cddf1442087c00d813b045e3afc57240dd971e05d45cf40b5822a06da00bc00b0022000410587f313f231a48e38af50fe627e4634823502de2ca459d934d17f202dc0a082ea8023002c05a801100c2040415986170076012c00086e102660c5c1d88017141e284468b81d3138603749a68d1b130e03bc003866f27b6459c0d140118022091e59a81c92131004605a820b002228bc5978fcf16722cec113c7f30c2e22bc4fc8d67041a02dc3958c690c7e471c064c4db27b5004611d81c9020a046c0bf866f0fe627e44ff89bf184a4d347388bf9002102d605a80010096002c08080c900cf019c07a40c98076040406480811ec60a9a064c2b3269a00ec68d83b1059e16b42e8820b01de000c003866f27b603245fc83db07e2283c075804903e623fc4aa9467258a110444c40b5816a002a05fc1050322401408d40b5817e02d43f789f918d204265958b351f9e271c0dd9592816b02fc0e49099020a2bbc3f789f91af6245468d93e5034a023c47880b4817f02fc0848b388433084c13f4109966a3f3c51787ef13f231a48e38d1b269a39c41618109042b02dc0878148817f0c2400086e10392041405f81910fe627fc4a390051072046c3b88745038a1f748a3845b0af603f410c84d4817f07240828001017e00fc1f793db018b082c08d40bfa1320c243708375017e) (q (ReplayFast.packedGroup 6 0xf6c0a9806f81a2010c0c84045800a01b490e8105001601140a98c76808b0004068821100f225ec41c81910176016c02280c680db002c0028001020a0d44617817313fe27dc6128c03139200fc082820b02fe046c41d804b1c7d0056036808c800b01bc00a953b07de0014afb9518800b000400a87f313f224ec03780d1001601e44bd80bf016e082cb0b94d529a600143e58bb8817f14943f9953b07e20fcc5008d6f13f231a42d6848904ea05146e680bf0e361d4440d9617076a0ecca69817109ae206205fc001091209d42e685c51b625a8c27b82ff012d02de1878a3e814b000424484810d260192048c83b17f2136c05b8b5280df000400a87f101224b945008d6f00160d44037409d8aa20b942e640918002002c1a88015080a0234034820b0fe227e449d8091061e05040ba861701ba04245ce40698dbe03cc02a80e10002015436f836f1ea225ec3e2847b0a061db4034869681232e145c4957510a90236000836f21061d9c4bd848904ea451c0a2407b8766049c39e8067846e0a92021c00106de01e44bd807d27a233dc08a8f711a6607d473c401580861fc45008d6f13fe30947aa89f918d2002c00a80d100ce0cbc6e6820b13f231a427c95bd03661f2ca574067800217441b78dcd00e201e4033820b00c656fcade961707b60fcc1f8863727a217ac10184950eb61ac403a809c80f300041b78079078e5414b07830c80cf00041b7897b041656fc1ed8367022609bc099401580861fc44fb8c0313f231a400587a700ce01ec5298bb7171a55245a891c7269a22bc31f831d17f24cfc0fc88ed002901ee00080430016019c1a887f1140235bc037cdcd04161fc44fb8e71180627e4634835d238e4d3468d82c3117223ac10a809113922d4a033c00106a20dbc046806716f62edc5c68b1f0c2e38ac1d193870682034c0e987151605019e000808d06de0d443f889ff184a019c03d8071141611fc1378a0d041611649c38495074628b4ae4406780021fc4738836f140235bc4ff8c2513f226fc6348f5112f64e1c0a180d300de373407c820b00ce04243c1900527b602dc1118253071a206a033c06716410236000836f06a21b7cae68055141611ec2578133249a1a5c27e82831ea201a63e881888087002c3f88a01133235bc4fc8c69005a010c6e68b0316f62edc0348bcd22f6349c68c80750bad01a63f889f70016010c5db934d13f231a48e38c03122a1e9c036954916a218fc18e83ef17f24cfc1498015021e2ac2021c00b005a16b43f88a011ade27dc60189f90ba2101433d8dcd014a02fc02280c70086023403487cb066501a60348bba818f00041b790832b9a25ec505937904ea47f413785e721dd02fe4ff8f55017602fc83095be817f1c6400040bb80020dec0fa83452a2a1c6413a94c305d1029600087f1140235bc0168dcd0b5a27dc60189f90ba2101433d87a706a201b4021808d00d2008c5a6406980121fc47388a011ade27fc4a38d2b13f231a48e3934d1a360b0c0fc88b9113a233c4758931042a23d4048804d229603a410480a500d20ecc23a865b1c55029600481e7245902464fb8c0313f2245463494a1161e05ec18e83ef01660e841498218811b2c4c4e48b4480db00041a8836f21061d9c0b04065812e55ca016c001090e0cb416a805b12d6184c2bc400b8016017c005802d17822d9452794f1007b31dc3f893e913f2280c0328c6910e64f4c9ed8e130a721cf2016c00b005a294c5b38d3507561fc49f4803d13f201940dd8c6923264f4c39c84d680cb0f8472e400b8016019410580be80cb002c032806d17362d3c6028b0080db019400592e500161fcc04189f918d2464c4ff8c2504661e0c10580c717710196032800b17362ed442a820b29cd0196016800106de1fc44fc844b0c4d00b63f889f91aee328c3f889f918d235dc33380bb13fe3094063802c809f2e645c48f2d009d008e1f7831d1806008a021caf30086084c059405f95de01947a4403d87561fc49f489f91406397430f8c6910e6464c7898f4909a2295c207402d9c3201b43f889f91aee199c63480bb13ee383c40d8d0f076a24f423381270b5e017a006d4bf0fad002e2e8802d001a002c3f889f91aee328c4fb8c0313fe309401e8bc1163a27245a7403d98d2464c01e8bb716a2552407291c7269a0c7499f863f115100f66349193018e2c6c4e48b4c801b33f408280df213200fc0a98667063a02443f889f913ee2454601883b1ab64f6c9a680b321fa023c0f5800d022e23c445e85c300820a3c662400b80160eac016840520d21fc49f489f9140639746bb8c6910e6328c9e9840f0822384c29c81490c61002e01e800a80b709d495f403d80020dec01687f113f227fc612820b1aee328c770803d1da500b60168cfd020a037c84c86670fe227e44ff8a031aee3094439887709324d3416190cb00b640cc4458e73242d016e08280df15de016c032c20b02fd016e437883b0097080c1ed81fe805b012c3f8802d13f1012e3f889f913fe309400580011aee328c634836f0416030c7708933007a206c5e08bb517860ed41d988770c36032201ec00118d235dc2258bcb177202ec063402d98d2003e03693d280172d9c51b8b6516c61fbc4fc89ff18d230948c980c680130c9c000c00b000219ec004803d0102003c06c802d01ea012c07b82b300ca) (ReplayFast.packedGroup 6 0x82c0618e0f0c26002c1d18005028a116ca5a81c70c76353c83383db27de011a011c20b018600ac00685ad0fe227e46bb8c691b8227dc601800b0746013c023802320ce13e46938074809f00ac10580c3001a383c30985ad0fe227e46bb84051b82002c1d180050476013c033806d2a89019e00094511b2e544c9c3809b03d20b9a027c0c317862f4c5be82a1177100f60618d7718d2206c7de83ab16b62d944c78b5c805700ac10580c31c1e1fc44fc8c691036055c7de8d771b824f4c1d98b6516c62754027402b800a0034105803d0126030c3f889f918d2206c1d983b51aee3704a5f8ccd034219a4712802b1ce6013e1ab934d00ce049a01ec7a7007a003410580c30fea27e46bb8dc113ee300c2d690350746011c011c20b0186383c00286a1009e008c03680c080470ecc10580c30fe227e46bb8dc113ee300c0ab80050d42013c0368b4f2bce008c81587890f16186c4d1406d87661fc44fc8d7702ae19a40158e73269a0d5c093875d0121013e0078b52808f00041b79513270e074c06980471bae2de458e87151601011e5be8b050e2a2c8201ec001001a015c002837b0daa0c2412c948f04e6080c0e987f313f227dc6bb8c03041602cc5a98dd7169d00be103827e801f0c74017400d801a003c01e820b009d0036002800d007a003c10586cd096e57fc6188577034653b2006c047001e00f43f889f918d2565c00687df0e5e1792023c00f007a1fc44fc8c692b2e184c10580c300163ef4023804f85da0c12023c005041606bc0af845b065500f6000803d0e36003c2028005008e082c06b81a9027201b43f9903513f20e8c6348819011a0b74027408d83360002036c00101ae04e436681a90e360dbc4ab8a2b12f606c453287f113f231a440d83a3270e588c02a96f3047d013e3f9962901d201b2023c03d001e001401c820b01ad00f6000803d041610140078005008e013c36681392dd61a64242847b03ee07bc03f9169027a49e416e82b10239013e070808c808f0004002836f009e0014007820b007a1fcc4fc8c69137e03545008d6f1b9a24ec49995570766011a06ac0d101061b342488042810724ccaab94bf0bca376419d9376807b082c00280390186003c01e8083000217d42a482630c26383a01ec0010416001401c800f06de035404580dd28ca002c04b83a305c6544c141803c81bb00046cb809b04ca120c2c882750aa10356000836f2106241c02d81d501a241ec7a881b92a2902363f98a011ade3734079806c81071fc44fc8c69252a020c707881b02ae1fc45008d6f1b9a27e4634806d011a45ec69380d5180a05c45a640838e5e39a2027c6cd01da5baa023c5e52c5237646938e41009d00b692f8000801f000400286d3008e00b4834808301ba1fcc4fc8a03127631a443980b70fbe1c6c00796dd1e7e497c926810308b601fc0b3815102863f646ad83ab11da57dc268815a81bb020c023802d000a4cdc06e94ed18610376706950e8107011c0168083000a00e4007c7f313f231a47ec800f0219020e5228004805b000402380cb000a1b4c01680830fe627e463487df0e360374a8783231e7e497cab284e12c961dc4b6740dd8da61e4c6c9912d1d6e1f6c3ec830b0b2e0a8c72c4083805a011c06580050da612dc99b87f313f231a4a8787df17c21c6c8218624805b011c06580050f4e132c01c8a450fe627e45008c691ade26640168dcd01065714061881b1f7a055c9e983b316c60434b25861b059a1e243ea408380021b4c3c98d93257644b475b822d096250e404b84e709c2172a023c001000a101402380dd0fe627e44fb8a0118d2300c6b78dcd01c601b4079813902060394074831d173258a45cf808326d21d7449441038da61e4c3cd915d0e8a07140e788631c0e138410040f38fe60234074cc0501cb06dc5a640e38002011c00280dd0da612dc99b80e1186204e46ef924d0d8657443c28f5120c61efc3e1834281c31fcc4fc8c69000a24cc06d8e9a81bb017c0648af500d10326000805f01e61b4c1b78a2b0192015408c8505047d03268538000818f0004369836f145644b40ca812d096202fe692823e80bf0004369836f145612dcb88805e81772bfc73a8af880bf00046ef82ba808f001401c805f148a1fcc5008d6f1b9a01b40468c050002001401c805f148a1fcc5008d6f1b9a27dc69f808d00da26644ff8d2b13f231a420287a709961a845a68b4f2bee464c04189d5238e0b343ea81490f1236142af88d711ee0d3c2f082f9008e048c8928b0e811b1fcc4fb8c0313f231a45cc8b9b16922ffc8c9934d13aa471c1f7933f02920aa2036caff15e6374c57d405f800200e4369804507463d4481a85970e36030c3c99210808b0004369836f145600e48539513032a00f60fd82ab031100b60028a450fe628046b78dcd13f231a401c8b0115fe2bec06a919313aa471c1058855024e1d74582400b8fe233bcaab4005800a017c005820b000a0114016867b0fe228046b78dcd007a2d8c5b4822716b900f61f0803c805b0014016804596ce34d40da8bb6805b0014016964b0f06082cb02402d8416001400587f1005a27e44ff8a01140631a44df8c251ade21cc52c8dcd029e1e0c3378a2d1c7e4f6c43b82f128fa0614164810f093607cc0fc89530a12246c3834005800a0414005806d04224874022883918ee)))) (q (q (ReplayFast.packedGroup 6 0x240029099001a00fc6e98bf9050e029a006c0670072017c034400980160024577800d01fa1fc4501887313f235dc0a38d5b01be33f484c81a50632082c08d81c3006209ec013400d8016002457780051e923c4c3b891bb0321002600580050012003495180fd0fe627dc4ff8947039a009400780db007d009684c80df19fa029c0c880ab1a9d003e07e8025022a432c02b806304b230bc92e849500d609a42f5400d8016002400292a301be1fcc4fc89f7140226640068085007d003684c80df0f4e33f41a580c70386017c0538191023d0026202800b000a003407e802f001e002406f87f113ee356c41d8c0313fe34ac4fc89bf1aee1e9c67e86a121324d346a7820b0236070c619875d0f161a1c2358461119a023c0f982c311b6254c86582d904f209f43d281e3069a0e3c083821a805f00041ed815327de0dbc9e88cf7045a03e453680d303d9003e00587f113ee300c4fc89150f4e00143509099269a00bc01f8153063a2fe400790fd1ab64cfc380816d008100be000800b01be003407e87f121324d345008d6f13fe34ac20287a719fa0014105811b0e4e1ca41ab944f185e009c01780a70322353c16683db0f4a4f44101838f219500be84c8025219603e402681a7025d009e09384db05490096019821f009d00360008005001a1c6c04c800b01be1fc44fb8c0313f235dc2d687a7000a1a8484c934d003a00fc0a9831d001e374c87e90cb1ab63d3499f905d01f6111c0f585aa803b0004369836f148a011404580551ea204b40ca948d017d00360058005001a00fc68e8637120e0642006c0010da60dbc52280dd008a022c02a94651ea2523404b400b804e00bc00080050016009c00687f1140621cc4fc891518d2007438d96dd04165434012881707a60ab4adb83e123da103c2688411220a296c0eb400d804e0034017c01d1c1a1f7a006c0010016003400286c9005a007438d96dd0196455c13340279c1a00bc10580270b5a0074006950d2b1a206c0ab8fbd0eea1fcc4ff8a011eaa35bc8eb89a725da4fc46e688a4805f082c013801d0fe227e45018c6910e6543440b801d011206ecaa7814e804f0004002800b001a1b2401682c714d201fc078810b0b9a12043f989f918d2008c0f793eb28264562011c13d24f2148411796550bd2065cb37401d803a003401187f313ee300c4ff8f5513f22454634800b01a2009c38d881b103233342f283b31a4e01940d0875100f208c468e8bf9016643f41f7831d0aae060c12f8059193e22e44758199005e0102032c7751c3648f412b89a70aae0fcc525821c804f0074011802700ca383c2f282312222082c0d04065804e007401187f3140235bc4fc8c69001619ec6e6820b09f2419c01294e12b564d348e3863f17f201ec10e95f8804f0004006801d0016001401187f301a227fc7aa89f918d201e4105897b0a4a009c707881b1bb233342f287751c3648f44d38557149608da013c00101a201e44bd807d04160dbcb6e808900e256ac1d19387061a2834699818b2c4633da012c7350e562f4a011c001001a007400580050e061fc44fb89f918d216b403a8e0f1036184c1d18157004e009434786910b9a544c078875109f2419c320861b0cae18fc1d98a011ade373401140258002009c00e800d0016001438187f113ee01d470789f918d2206c0ab83a30c2628046b785ad004a07bc9f5869b2a2603c42a68dcd155204ac27c808320cd009600080250a9a120434a8064804b0004381803d0b9a05140128096804f000400e800d0016001438187f113ee01d470789f918d2206c0ab83a30c2628046b785ad0416009c03681ef2d464faca89848901e2373427c906700fe020e320861b0cae18fc145802382f2049c44f81f901221e2c011406d814a1734036814480eb000438d820b004e01d40f796a3091255cc628952f09f2419ca70863b0162090203ac0010e36029434e81f7007a13e4833863b048201b405685cc80db000404b896b04de147a01ec00101a20dbc03c897b04ea08a42e6833f012d009e00080d10e061a640988c4703de025c09e8079021649e42e480950bce1e1200ec03d0fe627e4634801d004e206200ec00d007a001400586c90fe627dc60189f9122a24ec16384050e361a5c036801d08b6054407280b70e5a1cac03a8e2b07de43f45fc8d1d076a356c3c58183115101d61638074804f002c006800513ee300c4fc8c69004e08c4059851b17f1009e0008ccd10360e8c364806706de00a49c3806d251e0b5c05d962901a6074c0a5871507b6009a00ec00100da1b2434b95a1236e019c6ef82bb004a033c895801d017901b600086c9005a0dbc0b5806c80eb1c6c3098dd9102e01b411883ef17f20c74a84406d80021b2434b95a1236e00a40369387019a08bcb2a8653032e08fa036c0010d921a5c7a88e0108fe48443ca80bf19c900a6000836f1bbe1244014406780021b24043403d800a0034005802b800229a47a886c9005a01fc07893eb0e06042c2e685c9090204f404a92791bbe179c15d402380122df458282991641002e10580c3001a00ac00587f11c1e055c4fc89ff1aee31a47aa8dc100463ef401e958d23ae1dd42d693f1134e03fa011c02b0416008c3f889f918d226fc041404f80020dbc1b48cf70be60fec645404781360002011c023005600343f889f91aee) (ReplayFast.packedGroup 5 0x70417d8a0927a5004e00382c70011003600380090072008a005c007001200e40154009800a017c0248101001a0014080800901d601a4002805f00ca174402480eb07de070401a85ad000e005410580ef033e002c05482d10032283c7d1890b12aa4174746814d088e03ec009401980be464c8e3806507de356c81580268017001402f80eb0bea152402a8dc50c26007a004c005001604840808049000e07c40048081011625c400e80d30152082c002805f00ca00d402681f101de067c01f82d1115a250c91d8d4f07b6093c0178a0f01f23e8c09481dd034e136a004c00703e20cf404f8795097e3a944b8952d008209a400482830b7e08ba005c05f000a0404024800b001b03d40ec90d28017001c36a802d001a006402b8073291e002c04a8020802b00140ec4007800a005c00280150076082c07780070006019c0804015800a082c003804b002a039a033c00500ca017c33780610c2e39d441d8a1113861c2468d827d072a05642de8e428097001400b804b00cd01a66e9808080cf001407583ef0076082c9ed80ee8097001402f803b006a07c410580ef000e00fc4d9942f00964f6a032c00501ed017e00282b280030c8c000405992d6000202ac2630001011e0c38000808b25ec0004041812e000201fc44b000100ce03880008063420c000402f99ee0002016c37b00010096000808b210625ec24485cd012e09bc87784bb1e4e08fc97c80af0ae608ba010c001008e09d411440198002003404c809b0002165c24182750139002e010800101320c2403386d50136009400c801b0d763d0c23e800a8043000404c830900ce1b5404d80190d7608aa00cc001004a127c3ee80970042151c00c85cc804b1e542c987dc801b0004110826a801709bc22c400984d23fc2002c00b00124874016800b001200140a380c524390016006800b00124874012800500020c8c105811b1d2200041b78cf727a203e410181ed1cd60912012c00b00124874012802d82a60312012c005001a00e40058009243a082c08d8217107248f41ed806f028d0036005800901724872004c009001a0094002800b058e046c01f8153005a0c74639402d863a33f4033802b185e4a8c3f889f913ee24546018d5b17f24cfc9b780b321fa07ac1618207117a16f402087051255009600080050012003400586c90646009457780231e921dc435f96cf040601740e982448047000416386c9005a29a403f80f1021617342408023045a4fac6ff931703a10096364802b254600a4012400d80160014004800d005e00fc18e814718e500be01c92a30d9204b40078025814e0d2484c400f896e09b415e400d8016)) (q (ReplayFast.packedGroup 4 0x1e40228009001600360e588388017000c747804280130014003810100761de402d8052800f000c00280d88007017c002801101ea0024105800300c2040430b88191426266400580070d92032c006800f04aa00543b881ab043e004a00ac05f000a001c00586c90022032c00480f50416000c03081010c2e20645098999001a003c12a8ddf22563ddcb6787e10856094402e401380be0014003800b0d92002400880f50416000c03081010c2e20645098999001a377c065800f04aa02d400d400f80be0014003800b0d92002400880f50416000c03081010c2e20645098999001a377c25b91bb2ba21dc400781aa80230014032805f001201840808617000e002c36487a7002202040e585a110ea08344bb899311de0b347b091b50672028c266828080230014080800500be001c00586c9001201841058029000603ac1f78e751076283c3b8890b00ed002e02f80050202002400580f50416018430b893307120122006c05f000a018408086170102072c20480108017017c0028009001a001402f8065001201840808617001603ac02480130102072c9d28d490419004e002800b000e03ac25b86d30221002e02f80050012002c006c163020200d40308249054d002e00480c9000d0026002805f001600340ae80eb01ea001c00480130006) (q (ReplayFast.packedGroup 3 0xf4050822d008d004e009800500c2082c0028003000e004402f8049006a1d24080858110fa185c7868bde80270014001820b0e920634002800700220bbc1058009000a000c003801100be07c401a8749067a0404134890701521624949803f13b90046105800501dd00260028017000a001c02f803b001202a410580ef00a20402007d11101d5002e001805f000a00da004c005020200ec004820b000e000c02f80050ef20a4403380ee8013001c002800901d6040401d877900a6000c002805f026e121c01d813f00b617d40d782d50242016454e8613041e1c6c3a88f9302f900260038003000a034409b803b0ef2) (ReplayFast.packedGroup 2 0x380050022003c105800500061d240c680030416001400980010e92003400481f1067a09a425f804f0bd600cc09a80628003000c1058009000a001c02f800b000204843a48015284a03d200ac003041600240f88031008a09d42448025067a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472534 : (runProg 6 (evenMask 217) (s2472534,get4 s2472534 0) p2472534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h29 h44 h45 h52 h58 h59 h63 h64 h76 h112 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472534 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3099 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z3863,Z897,Z897⟩,(R (R Z1584 u93 93) u127 127),(R (R Z2274 u76 76) u112 112)⟩,⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3954,Z1043,Z1043⟩,Z1727,Z2551⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨Z1198,(R Z4025 u76 76),Z1198,Z1198⟩,Z1850,Z2704⟩,⟨⟨(R u7 Z703 7),Z3742,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4110,Z1419,Z1419⟩,Z2019,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3900,Z928,Z928⟩,Z1618,Z2348⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z3970,Z1079,Z1079⟩,Z1754,Z2594⟩,⟨⟨Z529,Z3615,Z529,Z529⟩,⟨(R u57 Z1232 57),Z4043,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),Z2756⟩,⟨⟨Z746,Z3769,Z746,Z746⟩,⟨(R (R u29 Z1454 29) u61 61),Z4128,(R (R u29 Z1454 29) u61 61),(R (R u29 Z1454 29) u61 61)⟩,(R u57 Z2067 57),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z3918,Z957,Z957⟩,Z1640,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,(R Z2643 u113 113)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3652,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4061,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2778⟩,⟨⟨(R u1 Z804 1),Z3805,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1499,Z4147,Z1499,Z1499⟩,Z2158,Z2888⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3323,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z988,Z3934,Z988,Z988⟩,Z1696,(R Z2459 u64 64)⟩,⟨⟨Z434,Z3510,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2686⟩,⟨⟨(R u70 Z668 70),Z3699,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1356,(R Z4093 u45 45),Z1356,Z1356⟩,(R u7 Z1978 7),Z2796⟩,⟨⟨Z863,Z3829,Z863,Z863⟩,(R u63 (R u29 Z1538 29) 63),(R (R Z2195 u44 44) u59 59),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3103 u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3873,Z902,Z902⟩,Z1590,(R u125 Z2310 125)⟩,⟨⟨(R u7 Z293 7),Z3382,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1056 u69 69) u93 93),Z3958,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1736,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨Z1207,(R Z4029 u76 76),Z1207,Z1207⟩,(R (R Z1874 u5 5) u45 45),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1427 u76 76),(R Z4115 u112 112),(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2028,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z35,(R u125 Z3188 125),Z35,Z35⟩,⟨Z935,(R Z3904 u76 76),Z935,Z935⟩,Z1624,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3619,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1274,Z4048,Z1274,Z1274⟩,(R u6 Z1912 6),Z2760⟩,⟨⟨Z755,Z3778,Z755,Z755⟩,⟨(R u29 Z1484 29),(R Z4133 u45 45),(R u29 Z1484 29),(R u29 Z1484 29)⟩,(R u57 Z2080 57),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z974 u52 52),(R Z3922 u45 45),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z391,Z3481,Z391,Z391⟩,⟨(R u7 Z1127 7),Z3994,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2674⟩,⟨⟨(R u6 Z641 6),Z3658,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4067,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨Z814,Z3811,Z814,Z814⟩,⟨Z1520,Z4151,Z1520,Z1520⟩,(R (R Z2166 u105 105) u122 122),Z2896⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1704,(R u57 Z2493 57)⟩,⟨⟨Z446,Z3517,Z446,Z446⟩,⟨Z1170,Z4010,Z1170,Z1170⟩,Z1832,Z2690⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4097,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2802⟩,⟨⟨Z873,Z3833,Z873,Z873⟩,(R u63 Z1543 63),Z2214,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z3877,Z911,Z911⟩,(R (R Z1610 u28 28) u64 64),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),(R Z3962 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,Z2580⟩,⟨⟨Z513,Z3579,Z513,Z513⟩,⟨Z1214,Z4035,Z1214,Z1214⟩,Z1879,(R u125 Z2728 125)⟩,⟨⟨(R u71 Z726 71),Z3758,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u29 Z1433 29),Z4119,(R u29 Z1433 29),(R u29 Z1433 29)⟩,Z2038,Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3908,Z945,Z945⟩,Z1631,Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3436,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),(R Z3980 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3633,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4053,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u6 Z1920 6),Z2765⟩,⟨⟨Z763,Z3784,Z763,Z763⟩,⟨(R u29 Z1488 29),(R Z4137 u45 45),(R u29 Z1488 29),(R u29 Z1488 29)⟩,Z2124,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,(R (R Z3314 u112 112) u127 127),Z163,Z163⟩,⟨Z978,Z3926,Z978,Z978⟩,Z1661,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3491,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1142 71),(R Z3998 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,Z2678⟩,⟨⟨(R u6 Z648 6),Z3666,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4071,Z1336,Z1336⟩,Z1952,Z2786⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3818,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1526,Z4156,Z1526,Z1526⟩,Z2170,Z2901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,(R Z3944 u76 76),Z1002,Z1002⟩,Z1715,(R u57 Z2502 57)⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨Z1178,(R Z4016 u76 76),Z1178,Z1178⟩,Z1837,Z2694⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,⟨Z1403,Z4102,Z1403,Z1403⟩,(R u71 Z2000 71),Z2806⟩,⟨⟨Z882,Z3840,Z882,Z882⟩,(R u63 (R u29 Z1549 29) 63),(R Z2221 u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3895,Z921,Z921⟩,Z1614,Z2342⟩,⟨⟨(R u71 Z309 71),Z3410,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z522 u76 76),Z3595,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 Z1225 57),(R Z4039 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R u29 Z1450 29) u61 61),(R Z4124 u112 112),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩,(R Z2059 u112 112),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3914,Z950,Z950⟩,Z1636,Z2387⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1783,Z2630⟩,⟨⟨Z607,Z3644,Z607,Z607⟩,⟨(R (R Z1295 u28 28) u58 58),Z4057,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u6 Z1925 6),Z2770⟩,⟨⟨Z792,Z3791,Z792,Z792⟩,⟨Z1493,(R Z4142 u112 112),Z1493,Z1493⟩,(R (R Z2141 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3930,Z982,Z982⟩,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1822 u52 52),Z2682⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,⟨(R (R Z1346 u28 28) u59 59),Z4075,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨Z854,Z3825,Z854,Z854⟩,⟨(R Z1532 u93 93),Z4162,(R Z1532 u93 93),(R Z1532 u93 93)⟩,Z2188,Z2906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u29 Z1013 29),Z3948,(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1721,Z2511⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,⟨Z1187,(R Z4021 u76 76),Z1187,Z1187⟩,Z1843,Z2698⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4106,Z1410,Z1410⟩,Z2005,(R u63 Z2811 63)⟩,⟨⟨Z892,Z3859,Z892,Z892⟩,Z1565,Z2257,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3100 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3864,Z898,Z898⟩,(R (R Z1586 u93 93) u127 127),(R (R Z2275 u76 76) u112 112)⟩,⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1051 u69 69) u93 93),Z3955,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1730,Z2560⟩,⟨⟨Z484,Z3569,Z484,Z484⟩,⟨Z1200,(R Z4026 u76 76),Z1200,Z1200⟩,Z1851,Z2707⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1422 u76 76),Z4111,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2022,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3901,Z929,Z929⟩,Z1619,(R Z2351 u45 45)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2606⟩,⟨⟨Z532,Z3616,Z532,Z532⟩,⟨(R u57 (R u29 Z1234 29) 57),Z4044,(R u57 (R u29 Z1234 29) 57),(R u57 (R u29 Z1234 29) 57)⟩,(R Z1902 u69 69),Z2757⟩,⟨⟨Z749,Z3773,Z749,Z749⟩,⟨Z1481,Z4129,Z1481,Z1481⟩,(R u57 Z2072 57),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z3919,Z963,Z963⟩,(R u1 Z1644 1),(R u63 Z2399 63)⟩,⟨⟨(R u1 Z382 1),Z3470,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z3991,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3653,Z633,Z633⟩,⟨(R (R Z1318 u89 89) u122 122),Z4064,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2779⟩,⟨⟨(R u1 Z806 1),Z3806,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1500,Z4148,Z1500,Z1500⟩,Z2161,Z2889⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3324,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,Z3935,Z990,Z990⟩,Z1698,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z437,Z3512,Z437,Z437⟩,⟨Z1158,Z4007,Z1158,Z1158⟩,Z1827,Z2687⟩,⟨⟨(R u70 Z670 70),Z3701,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,(R Z4094 u112 112),Z1365,Z1365⟩,Z1979,Z2797⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,Z1539,Z2201,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3104 u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z903,Z3874,Z903,Z903⟩,Z1595,(R u125 Z2312 125)⟩,⟨⟨(R u7 Z294 7),Z3384,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z3959,Z1057,Z1057⟩,Z1741,(R Z2566 u58 58)⟩,⟨⟨Z496,Z3575,Z496,Z496⟩,⟨Z1210,(R Z4030 u76 76),Z1210,Z1210⟩,(R (R Z1876 u5 5) u45 45),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3754,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u29 Z1429 29),Z4116,(R u29 Z1429 29),(R u29 Z1429 29)⟩,Z2033,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3192 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3905,Z937,Z937⟩,Z1626,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1772,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3620,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1277,Z4050,Z1277,Z1277⟩,(R u6 Z1914 6),Z2761⟩,⟨⟨Z758,Z3780,Z758,Z758⟩,⟨(R u29 Z1485 29),(R Z4134 u45 45),(R u29 Z1485 29),(R u29 Z1485 29)⟩,(R Z2086 u45 45),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z3923 u112 112),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨(R u65 Z396 65),Z3483,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z3995,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2675⟩,⟨⟨(R u6 Z642 6),Z3660,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,(R Z4068 u45 45),Z1322,Z1322⟩,(R u70 Z1949 70),Z2783⟩,⟨⟨(R u65 Z821 65),Z3813,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1522,Z4153,Z1522,Z1522⟩,(R (R Z2167 u105 105) u122 122),Z2897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3941,Z999,Z999⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3519,Z453,Z453⟩,⟨Z1172,Z4011,Z1172,Z1172⟩,Z1833,Z2691⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),Z4098,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2803⟩,⟨⟨Z875,Z3835,Z875,Z875⟩,(R u63 Z1544 63),(R (R Z2217 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u125 (R Z3155 u93 93) 125) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3878,Z913,Z913⟩,(R Z1611 u64 64),Z2329⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),(R Z3963 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1745,Z2583⟩,⟨⟨Z516,Z3589,Z516,Z516⟩,⟨Z1215,Z4036,Z1215,Z1215⟩,Z1880,Z2729⟩,⟨⟨(R u71 Z727 71),Z3759,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u29 Z1436 29),Z4120,(R u29 Z1436 29),(R u29 Z1436 29)⟩,Z2040,Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3909,Z947,Z947⟩,Z1633,(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,(R Z2620 u59 59)⟩,⟨⟨Z580,Z3637,Z580,Z580⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4054 u45 45),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u6 Z1921 6),Z2766⟩,⟨⟨Z768,Z3786,Z768,Z768⟩,⟨(R u29 Z1490 29),(R Z4138 u45 45),(R u29 Z1490 29),(R u29 Z1490 29)⟩,Z2126,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z164,(R (R Z3315 u112 112) u127 127),Z164,Z164⟩,⟨Z979,Z3927,Z979,Z979⟩,(R u65 Z1670 65),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u71 Z1144 71),(R Z3999 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2679⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,Z1958,Z2787⟩,⟨⟨Z845,Z3820,Z845,Z845⟩,⟨(R Z1529 u93 93),Z4158,(R Z1529 u93 93),(R Z1529 u93 93)⟩,Z2181,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1716,(R u57 Z2503 57)⟩,⟨⟨(R Z468 u76 76),Z3531,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1181,(R Z4017 u76 76),Z1181,Z1181⟩,Z1839,Z2695⟩,⟨⟨(R u7 Z688 7),Z3715,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1405,Z4103,Z1405,Z1405⟩,(R u71 Z2002 71),Z2807⟩,⟨⟨Z884,Z3841,Z884,Z884⟩,(R u63 (R u29 Z1550 29) 63),(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3896,Z924,Z924⟩,Z1615,Z2343⟩,⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3967,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z524 u76 76),Z3596,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u57 Z1226 57),(R Z4040 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2753⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,⟨(R (R u29 Z1451 29) u61 61),Z4125,(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩,(R Z2061 u112 112),Z2845⟩⟩,⟨⟨⟨Z88,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z88,Z88⟩,⟨Z951,Z3915,Z951,Z951⟩,Z1637,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,Z2639⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,⟨Z1307,Z4058,Z1307,Z1307⟩,Z1926,Z2771⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,(R Z4143 u112 112),Z1494,Z1494⟩,(R (R Z2143 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z984,Z3931,Z984,Z984⟩,Z1693,Z2450⟩,⟨⟨Z428,Z3505,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u52 52),Z2683⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4090,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u7 Z1973 7),Z2792⟩,⟨⟨Z856,Z3826,Z856,Z856⟩,⟨Z1534,Z4163,Z1534,Z1534⟩,(R (R Z2191 u44 44) u59 59),Z2907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u29 Z1019 29),Z3949,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1722,Z2541⟩,⟨⟨Z477,Z3563,Z477,Z477⟩,⟨Z1189,(R Z4022 u76 76),Z1189,Z1189⟩,Z1847,Z2699⟩,⟨⟨(R u7 Z697 7),Z3721,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4107,Z1412,Z1412⟩,Z2011,Z2812⟩,⟨⟨Z894,Z3860,Z894,Z894⟩,Z1566,Z2263,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3101 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z3866,Z899,Z899⟩,Z1587,Z2304⟩,⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1054 u69 69) u93 93),Z3956,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1731,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,⟨Z1202,(R Z4027 u76 76),Z1202,Z1202⟩,Z1852,Z2713⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1424 u76 76),Z4113,(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2023,Z2818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3186 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3902,Z931,Z931⟩,Z1620,(R Z2353 u45 45)⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2607⟩,⟨⟨Z538,Z3617,Z538,Z538⟩,⟨(R u57 (R u29 Z1235 29) 57),Z4045,(R u57 (R u29 Z1235 29) 57),(R u57 (R u29 Z1235 29) 57)⟩,Z1905,Z2758⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,⟨(R u29 Z1482 29),Z4130,(R u29 Z1482 29),(R u29 Z1482 29)⟩,(R u57 Z2074 57),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z972 u28 28),Z3920,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1647 1),(R u63 Z2401 63)⟩,⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z3992,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4065,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2780⟩,⟨⟨(R u1 Z808 1),Z3809,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1518,Z4149,Z1518,Z1518⟩,(R (R Z2164 u105 105) u122 122),Z2892⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3326,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3936,Z992,Z992⟩,Z1699,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z440,Z3514,Z440,Z440⟩,⟨Z1163,Z4008,Z1163,Z1163⟩,Z1828,Z2688⟩,⟨⟨(R u70 Z673 70),Z3703,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4095,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2800⟩,⟨⟨Z868,Z3831,Z868,Z868⟩,Z1540,Z2203,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z3875,Z905,Z905⟩,Z1601,(R u125 Z2318 125)⟩,⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3960,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z500,Z3577,Z500,Z500⟩,⟨Z1212,Z4032,Z1212,Z1212⟩,(R (R Z1877 u5 5) u45 45),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u29 Z1430 29),Z4117,(R u29 Z1430 29),(R u29 Z1430 29)⟩,Z2034,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3193 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3906,Z939,Z939⟩,Z1628,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,(R Z2617 u52 52)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3621,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1286,Z4051,Z1286,Z1286⟩,(R u6 Z1915 6),Z2762⟩,⟨⟨Z760,Z3782,Z760,Z760⟩,⟨(R u29 Z1486 29),(R Z4135 u45 45),(R u29 Z1486 29),(R u29 Z1486 29)⟩,Z2117,Z2869⟩⟩,⟨⟨⟨Z161,(R (R Z3311 u112 112) u127 127),Z161,Z161⟩,⟨(R (R Z976 u28 28) u52 52),(R Z3924 u112 112),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1655 1),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z3996,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2676⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1333,(R Z4069 u112 112),Z1333,Z1333⟩,(R u70 Z1950 70),Z2784⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1523,Z4154,Z1523,Z1523⟩,(R (R Z2168 u105 105) u122 122),Z2898⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3521,Z454,Z454⟩,⟨Z1174,Z4012,Z1174,Z1174⟩,Z1834,Z2692⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4099,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2804⟩,⟨⟨Z876,Z3837,Z876,Z876⟩,(R u29 Z1546 29),(R (R Z2219 u105 105) u123 123),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3879,Z916,Z916⟩,(R (R Z1612 u28 28) u64 64),Z2340⟩,⟨⟨(R u71 Z303 71),Z3403,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),(R Z3964 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2586⟩,⟨⟨Z519,Z3591,Z519,Z519⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1883,Z2730⟩,⟨⟨(R u71 Z729 71),Z3760,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u29 Z1439 29),Z4121,(R u29 Z1439 29),(R u29 Z1439 29)⟩,Z2043,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3910,Z948,Z948⟩,Z1634,(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2626⟩,⟨⟨(R u29 Z586 29),Z3639,(R u29 Z586 29),(R u29 Z586 29)⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4055 u112 112),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u6 Z1923 6),Z2767⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z3787,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,⟨(R u29 Z1491 29),(R Z4140 u112 112),(R u29 Z1491 29),(R u29 Z1491 29)⟩,(R (R Z2138 u44 44) u58 58),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3317,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z980,Z3928,Z980,Z980⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z422,Z3498,Z422,Z422⟩,⟨(R u71 Z1146 71),(R Z4000 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1820 u44 44) u52 52),Z2680⟩,⟨⟨(R u6 Z651 6),Z3675,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4073,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨Z847,Z3823,Z847,Z847⟩,⟨(R Z1530 u93 93),Z4159,(R Z1530 u93 93),(R Z1530 u93 93)⟩,Z2183,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3341,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,Z1718,(R u57 Z2505 57)⟩,⟨⟨(R Z469 u76 76),Z3545,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1184,(R Z4019 u76 76),Z1184,Z1184⟩,Z1840,Z2696⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1406,(R Z4104 u45 45),Z1406,Z1406⟩,(R u71 Z2003 71),(R u63 Z2808 63)⟩,⟨⟨Z886,Z3854,Z886,Z886⟩,(R u63 Z1552 63),Z2251,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3897,Z925,Z925⟩,Z1616,Z2345⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z525 u76 76),Z3613,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z4041,(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,Z1895,Z2754⟩,⟨⟨Z739,Z3764,Z739,Z739⟩,⟨(R (R u29 Z1452 29) u61 61),Z4126,(R (R u29 Z1452 29) u61 61),(R (R u29 Z1452 29) u61 61)⟩,(R Z2062 u112 112),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3916,Z952,Z952⟩,Z1638,Z2389⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z613,Z3647,Z613,Z613⟩,⟨Z1309,Z4059,Z1309,Z1309⟩,(R u70 Z1935 70),Z2776⟩,⟨⟨(R u1 Z798 1),Z3801,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1496,(R Z4144 u112 112),Z1496,Z1496⟩,Z2154,Z2886⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z3932,Z985,Z985⟩,Z1694,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z431,Z3508,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u52 52),Z2684⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z4091,Z1353,Z1353⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨Z858,Z3827,Z858,Z858⟩,⟨(R u29 Z1535 29),Z4165,(R u29 Z1535 29),(R u29 Z1535 29)⟩,(R (R Z2193 u44 44) u59 59),Z2908⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u29 Z1022 29),Z3950,(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1724,Z2547⟩,⟨⟨Z478,Z3564,Z478,Z478⟩,⟨Z1194,(R (R Z4023 u45 45) u76 76),Z1194,Z1194⟩,Z1848,Z2700⟩,⟨⟨(R u7 Z700 7),Z3722,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1414,Z4108,Z1414,Z1414⟩,Z2014,Z2813⟩,⟨⟨Z895,Z3861,Z895,Z895⟩,(R (R Z1582 u93 93) u127 127),(R (R Z2271 u76 76) u112 112),Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3102 u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z3868,Z900,Z900⟩,Z1589,(R u125 Z2305 125)⟩,⟨⟨(R u7 Z292 7),Z3380,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1055 u69 69) u93 93),Z3957,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1733,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,⟨Z1204,(R Z4028 u76 76),Z1204,Z1204⟩,Z1858,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3750,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1426 u76 76),(R Z4114 u45 45),(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2025,Z2819⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3187 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,(R Z3903 u76 76),Z933,Z933⟩,Z1622,(R Z2354 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2613⟩,⟨⟨(R Z548 u28 28),Z3618,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,(R u6 Z1909 6),Z2759⟩,⟨⟨Z752,Z3776,Z752,Z752⟩,⟨(R u29 Z1483 29),(R (R Z4132 u45 45) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u57 Z2078 57),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3303,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z3921 u45 45),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u1 Z1649 1),(R Z2404 u45 45)⟩,⟨⟨(R u1 Z386 1),Z3479,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z3993,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1797,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4066,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2781⟩,⟨⟨(R u1 Z811 1),Z3810,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1519,Z4150,Z1519,Z1519⟩,(R Z2165 u105 105),Z2894⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z3939,Z995,Z995⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨Z1168,Z4009,Z1168,Z1168⟩,Z1830,Z2689⟩,⟨⟨(R u70 Z674 70),Z3706,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4096,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2801⟩,⟨⟨Z870,Z3832,Z870,Z870⟩,(R u63 Z1541 63),Z2205,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z3876,Z907,Z907⟩,(R (R Z1609 u28 28) u64 64),(R u125 Z2322 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),(R Z3961 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,Z2579⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨Z1213,Z4033,Z1213,Z1213⟩,(R (R Z1878 u5 5) u45 45),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u29 Z1431 29),Z4118,(R u29 Z1431 29),(R u29 Z1431 29)⟩,Z2035,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3907,Z942,Z942⟩,Z1629,Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),(R Z3979 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3632,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1290 u28 28),Z4052,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u6 Z1918 6),Z2764⟩,⟨⟨Z761,Z3783,Z761,Z761⟩,⟨(R u29 Z1487 29),(R Z4136 u45 45),(R u29 Z1487 29),(R u29 Z1487 29)⟩,Z2122,Z2875⟩⟩,⟨⟨⟨Z162,(R (R Z3313 u112 112) u127 127),Z162,Z162⟩,⟨(R (R Z977 u28 28) u52 52),Z3925,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1656 1),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),(R Z3997 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2677⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z4070,Z1334,Z1334⟩,(R u70 Z1951 70),Z2785⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1525,Z4155,Z1525,Z1525⟩,(R Z2169 u122 122),Z2900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,(R Z3943 u76 76),Z1001,Z1001⟩,Z1710,(R u57 Z2499 57)⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,⟨Z1176,(R Z4015 u76 76),Z1176,Z1176⟩,Z1836,Z2693⟩,⟨⟨Z682,Z3712,Z682,Z682⟩,⟨Z1402,Z4100,Z1402,Z1402⟩,(R u71 Z1999 71),Z2805⟩,⟨⟨Z880,Z3839,Z880,Z880⟩,(R u63 (R u29 Z1547 29) 63),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3881,Z919,Z919⟩,(R (R Z1613 u28 28) u64 64),Z2341⟩,⟨⟨(R u71 Z308 71),Z3405,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1747,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z521 u76 76),Z3593,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z4038,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,Z1884,(R u125 Z2734 125)⟩,⟨⟨(R u71 Z730 71),Z3761,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u29 Z1445 29),(R Z4123 u45 45),(R u29 Z1445 29),(R u29 Z1445 29)⟩,Z2049,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3913,Z949,Z949⟩,Z1635,Z2382⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1780,Z2627⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3641,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2768⟩,⟨⟨(R (R Z791 u76 76) u112 112),Z3789,(R (R Z791 u76 76) u112 112),(R (R Z791 u76 76) u112 112)⟩,⟨Z1492,(R Z4141 u112 112),Z1492,Z1492⟩,(R (R Z2140 u44 44) u58 58),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3318,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z981,Z3929,Z981,Z981⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u44 44),Z2681⟩,⟨⟨(R u6 Z653 6),Z3680,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4074,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨Z849,Z3824,Z849,Z849⟩,⟨(R Z1531 u93 93),Z4160,(R Z1531 u93 93),(R Z1531 u93 93)⟩,Z2185,Z2904⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u29 Z1009 29),Z3947,(R u29 Z1009 29),(R u29 Z1009 29)⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨(R Z473 u76 76),Z3546,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1186,(R Z4020 u76 76),Z1186,Z1186⟩,Z1842,Z2697⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1408,(R Z4105 u112 112),Z1408,Z1408⟩,(R u71 Z2004 71),Z2809⟩,⟨⟨Z889,Z3858,Z889,Z889⟩,(R u63 Z1553 63),Z2252,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3182 u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3899,Z926,Z926⟩,Z1617,Z2346⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z528,Z3614,Z528,Z528⟩,⟨(R u57 Z1231 57),Z4042,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),Z2755⟩,⟨⟨Z745,Z3767,Z745,Z745⟩,⟨(R (R u29 Z1453 29) u61 61),Z4127,(R (R u29 Z1453 29) u61 61),(R (R u29 Z1453 29) u61 61)⟩,(R Z2063 u112 112),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z3917,Z954,Z954⟩,Z1639,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z377 1),Z3458,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z619,Z3651,Z619,Z619⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u70 Z1938 70),Z2777⟩,⟨⟨(R u1 Z802 1),Z3803,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1497,(R Z4145 u112 112),Z1497,Z1497⟩,Z2156,Z2887⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3322,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z986,Z3933,Z986,Z986⟩,Z1695,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z433,Z3509,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u52 52),Z2685⟩,⟨⟨(R u70 Z667 70),Z3697,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4092,Z1354,Z1354⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨Z860,Z3828,Z860,Z860⟩,(R u29 Z1536 29),(R (R Z2194 u44 44) u59 59),Z2909⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3953,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2548⟩,⟨⟨Z480,Z3566,Z480,Z480⟩,⟨Z1196,(R (R Z4024 u76 76) u112 112),Z1196,Z1196⟩,Z1849,Z2701⟩,⟨⟨(R u7 Z701 7),Z3724,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,Z4109,Z1416,Z1416⟩,Z2016,(R u63 Z2814 63)⟩,⟨⟨Z896,Z3862,Z896,Z896⟩,(R (R Z1583 u93 93) u127 127),(R (R Z2272 u76 76) u112 112),Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472534 ok2472534)
