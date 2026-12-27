import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446607 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033475168) (lf 286725) (lf 286725)) (lf 89464347826477860678565896) (lf 5167996997) (lf 16980484269)) (node (node (lf 1695879) (lf 1187942) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 6510256201) (lf 14093884496544365527102)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416516248) (lf 139103322218653) (lf 3522857)) (node (lf 6509830175) (lf 12819316894) (lf 61029942616103) (lf 3539301))) (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 1695823) (lf 16040960233)) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 51133398212635) (lf 3195139)) (node (node (lf 120409073885339) (lf 14227914836) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 123710025195679) (lf 3359031)) (node (lf 6644097059) (lf 13624713411) (lf 66527500738601) (lf 3391859))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 8781650092566125297862) (lf 1007667)) (node (node (lf 46732801187861) (lf 11275272232) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 120960977551514) (lf 3293453)) (node (node (lf 6241361941) (lf 138553498501216) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 1153045214564941984) (lf 3424579)) (node (lf 95119098552483) (lf 1026937276495052932) (lf 131407546245323) (lf 3441021))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 6241820755) (lf 14020102025499227553884)) (node (node (lf 30238247673875) (lf 589878) (lf 30238247673875) (lf 30238247673875)) (lf 8120639543) (lf 68725718556701) (lf 3162395)) (node (node (lf 6375612447) (lf 16912466044) (lf 6375612447) (lf 6375612447)) (lf 4228341815) (lf 59930430971941) (lf 3440987)) (node (lf 56628540153895) (lf 58829174300739) (lf 13429720636300764741676) (lf 10201636888)))) (node (node (node (node (lf 548899) (lf 1089638) (lf 548899) (lf 548899)) (lf 128105521225897) (lf 7315497029) (lf 1957999)) (node (node (lf 927837191354318982) (lf 1187960) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 5704851481) (lf 8658083965)) (node (node (lf 828750302635278472) (lf 14227767368) (lf 828750302635278472) (lf 828750302635278472)) (lf 32439015923739) (lf 9298167940976811278492) (lf 3309867)) (node (lf 87046200935750735069642768) (lf 4228358193) (lf 13208364209916567371814) (lf 3457383))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 6375989323) (lf 17248919785)) (node (node (lf 5570224147) (lf 138548666662936) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 104576584825608357357961290) (lf 3293443)) (node (node (lf 120409073868947) (lf 14228111444) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 14967070879) (lf 3522871)) (node (lf 11476967587) (lf 55530236715075) (lf 15638233256) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 1106022) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686315) (lf 12396644407632502292496) (lf 1693423836756508728)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835947558) (lf 53332555817037) (lf 3244303)) (node (node (lf 12684861595) (lf 15301804132) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 6913040483) (lf 3162443)) (node (lf 125906229436579) (lf 43435608825923) (lf 130857723322538) (lf 3383707))) (node (node (node (lf 385041) (lf 12482723857) (lf 385041) (lf 385041)) (lf 4228243499) (lf 6241820693) (lf 141304224522429)) (node (node (lf 10671562903) (lf 15301640246) (lf 10671562903) (lf 10671562903)) (lf 3825639465) (lf 123709890977997) (lf 3522845)) (node (lf 6375858207) (lf 4228309023) (lf 13134568224772871192612) (lf 3211615)) (node (lf 88859811084653856798556166) (lf 12175328513094859710530) (lf 16980484331) (lf 12080685108)))) (node (node (node (node (lf 1597573) (lf 1089656) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 13758980293) (lf 69826438324303)) (node (node (lf 401425) (lf 1187966) (lf 401425) (lf 401425)) (lf 11879702701) (lf 8120967193) (lf 70926889590881)) (node (node (lf 50031738724379) (lf 835656) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 69825498701915) (lf 3260721)) (node (lf 1008894837821472912) (lf 11806492702015303843872) (lf 1908841) (lf 3441003))) (node (node (node (lf 1613957) (lf 12482723847) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 100949364644900102929465414) (lf 17248886961)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782372) (lf 104576584825607806998102042) (lf 3482023)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 6510338081) (lf 3522875)) (node (lf 29139809902627) (lf 55531042054213) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 630801) (lf 1106040) (lf 630801) (lf 630801)) (lf 11879686309) (lf 1008921229322190992) (lf 8389615675)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579116744491030) (lf 68725718605909) (lf 3178773)) (node (node (lf 12684861589) (lf 983142) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 7181492323) (lf 3457357)) (node (lf 125906229502117) (lf 12027628456416746422278) (lf 1941613) (lf 3506559))) (node (node (node (lf 647199) (lf 14227767313) (lf 647199) (lf 647199)) (lf 7449600047) (lf 14765695172) (lf 1153060608667254972)) (node (node (lf 18143619768341) (lf 16912449590) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 139103053766869) (lf 3457315)) (node (lf 10671579287) (lf 34638576148527) (lf 128108474179749) (lf 3375457)) (node (lf 95668720124038) (lf 129206375243971) (lf 130307900350669) (lf 12483338298)))) (node (node (node (node (lf 1335443) (lf 1089662) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 1450129) (lf 10201137176) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 52233044189259) (lf 17249050849)) (node (node (lf 10404368998033204142098) (lf 1032264) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 69825364451359) (lf 3391797)) (node (lf 3422855203) (lf 5033730115) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 7315234859) (lf 13893198023) (lf 1071986469257216176)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 122610245001371) (lf 3178765)) (node (node (lf 2214830101) (lf 125359358771296) (lf 2214830101) (lf 2214830101)) (lf 4094074925) (lf 141302345490653) (lf 3440961)) (node (lf 55528894308389) (lf 125908377182403) (lf 109412288176133265261609034) (lf 3219847))) (node (node (node (lf 1286289) (lf 1106046) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 6107586627) (lf 8255266907)) (node (node (lf 117110136348821) (lf 12080578612) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 68725987057749) (lf 3293461)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 7181459491) (lf 3277139)) (node (lf 30239321546787) (lf 99135754491495030974873608) (lf 68726792478797) (lf 1187845))) (node (node (node (lf 1433745) (lf 15033573472) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 120960574849172) (lf 14093889002893577404510)) (node (node (lf 3825410069) (lf 119859250413626) (lf 3825410069) (lf 3825410069)) (lf 66524279021593) (lf 123709890928845) (lf 3162407)) (node (lf 14966579351) (lf 69823216705567) (lf 127558718357668) (lf 3375461)) (node (lf 57727649128485) (lf 129207314768067) (lf 16980484325) (lf 14228168788))))) (node (node (node (node (node (lf 548871) (lf 15301640197) (lf 548871) (lf 548871)) (lf 101716168335497) (lf 7315497035) (lf 139104127590605)) (node (node (lf 1433759) (lf 15704342545) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 8120967253) (lf 2105473)) (node (node (lf 720660063086346376) (lf 12483231802) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 139103053717709) (lf 3162411)) (node (lf 2214830105) (lf 105015844126878) (lf 61029808365607) (lf 3359079))) (node (node (node (lf 73733) (lf 10201653272) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 6376005711) (lf 17248936169)) (node (node (lf 3422724115) (lf 10201382936) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 52232909905995) (lf 3219847)) (node (node (lf 102815008776339) (lf 128657088397396) (lf 102815008776339) (lf 102815008776339)) (lf 103366643761306) (lf 15101321423) (lf 3408183)) (node (lf 6644129827) (lf 13624729795) (lf 57731139051561) (lf 3424627))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 1712209) (lf 811059)) (node (node (lf 83417800140907063963435012) (lf 138549740404776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 122060489179290) (lf 3326221)) (node (node (lf 6241624093) (lf 15033417824) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 9445746397716005126304) (lf 3227975)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 130307900137643) (lf 3473789))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 5704933397) (lf 14020102025499227553852)) (node (node (lf 30238650343447) (lf 14227767350) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 105180088500219139439820828) (lf 3195163)) (node (lf 4228112411) (lf 4228341791) (lf 13134568226422340206660) (lf 3178845)) (node (lf 56628540137507) (lf 58829979639883) (lf 13429788191944845393964) (lf 11274616837)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160329) (lf 7315628109) (lf 69826438324327)) (node (node (lf 1187857) (lf 16912449553) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 8120868889) (lf 70927023808609)) (node (node (lf 828750302635262088) (lf 14630469704) (lf 828750302635262088) (lf 828750302635262088)) (lf 94905178124558541550665770) (lf 9298154428528259072156) (lf 3522861)) (node (lf 123705863954589) (lf 4094042145) (lf 13208337187768711561254) (lf 3539303))) (node (node (node (lf 1122437) (lf 12080701492) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 6375989319) (lf 15906709713)) (node (node (lf 3422773267) (lf 10201579544) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 837756402579759250) (lf 123159932829786) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 1008928926708908190) (lf 3359035)) (node (lf 11476983971) (lf 55530505150531) (lf 1925227) (lf 3375481))) (node (node (node (lf 756683911430455428) (lf 15704342535) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611234469) (lf 14027448525) (lf 8523849851)) (node (node (lf 117108257235091) (lf 12080185396) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835947542) (lf 68725987057755) (lf 3260687)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 7181475939) (lf 3195211)) (node (lf 99517413531813) (lf 56629748359235) (lf 1071986469458493610) (lf 3408255))) (node (node (node (lf 647185) (lf 12483436602) (lf 647185) (lf 647185)) (lf 7449468971) (lf 51132995510293) (lf 140754468831452)) (node (node (lf 10671546515) (lf 835638) (lf 10671546515) (lf 10671546515)) (lf 3825639449) (lf 139103322218715) (lf 3211553)) (node (lf 10805829787) (lf 8523341879) (lf 13134568226422339960868) (lf 3277151)) (node (lf 96218610196643) (lf 12175328519692063703115) (lf 15906726093) (lf 442373)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 14832738507) (lf 69826438324271)) (node (node (lf 663569) (lf 92369177608216) (lf 663569) (lf 663569)) (lf 11879702697) (lf 8120770585) (lf 8658067577)) (node (node (lf 50031738740763) (lf 15704342600) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124557991190806554) (lf 69825498701903) (lf 3309873)) (node (lf 1335331) (lf 11806492702015035408416) (lf 66527500755045) (lf 3457387))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 14027448523) (lf 15638077617)) (node (node (lf 84672462880915) (lf 11274879016) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608782356) (lf 122610379350219) (lf 3547567)) (node (node (lf 2214830107) (lf 14630715482) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 6510321697) (lf 3350935)) (node (lf 55528894275619) (lf 55531042086981) (lf 59930565173291) (lf 3473785))) (node (node (node (lf 368669) (lf 16912449543) (lf 368669) (lf 368669)) (lf 12685025453) (lf 6107603027) (lf 8523833451)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 51133398294557) (lf 3195157)) (node (node (lf 14832345237) (lf 16912449638) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 6913024067) (lf 3490127)) (node (lf 6641602578041397330052) (lf 13893165251) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 647215) (lf 14228267092) (lf 647215) (lf 647215)) (lf 11879702699) (lf 14765695124) (lf 139104060407996)) (node (node (lf 2214797335) (lf 1032246) (lf 2214797335) (lf 2214797335)) (lf 3825541145) (lf 121510733455517) (lf 3178789)) (node (lf 12819095707) (lf 34638576148511) (lf 130307497435301) (lf 3408225)) (node (lf 1384489) (lf 129207314784459) (lf 130307900350637) (lf 589829)))) (node (node (node (node (lf 1597587) (lf 1187847) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 15906480325) (lf 16040943823)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 52233044189211) (lf 17249042656)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 12913153249393756454942) (lf 3424565)) (node (lf 6644080675) (lf 6644392003) (lf 66527500754985) (lf 3309935))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 3288703013) (lf 14966972619) (lf 1153052362329948336)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 122060556427466) (lf 3195149)) (node (node (lf 4093911069) (lf 15033221216) (lf 4093911069) (lf 4093911069)) (lf 4094074909) (lf 123710025212065) (lf 3522881)) (node (lf 55528894341157) (lf 125908377247941) (lf 109412288176133265261609002) (lf 3375485))) (node (node (node (lf 1417361) (lf 10201735192) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 6107586579) (lf 8255266875)) (node (node (lf 7822122132367603810436) (lf 138550545711156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279136309) (lf 68725987057741) (lf 3211543)) (node (node (lf 2214846491) (lf 15704506474) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 56627600613411) (lf 1663051) (lf 68726792478765) (lf 1089553))) (node (node (node (lf 1695889) (lf 15301640209) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 1826967) (lf 14093889002893577404478)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 101716973658265) (lf 139103322218709) (lf 3227943)) (node (lf 14966841503) (lf 69823216672815) (lf 129757741613220) (lf 3391845)) (node (lf 89464347826477860678582308) (lf 981897982156300482) (lf 15906676941) (lf 14630469637))))) (node (node (node (node (node (lf 286739) (lf 15301910628) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 7315529805) (lf 139104127590573)) (node (node (lf 1695903) (lf 15704662122) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 6510256153) (lf 70927023841401)) (node (node (lf 828750302635278484) (lf 138550948364346) (lf 828750302635278484) (lf 828750302635278484)) (lf 34638710399019) (lf 139103053717661) (lf 3195179)) (node (lf 6509830173) (lf 12819218590) (lf 61029808136231) (lf 3408231))) (node (node (node (lf 172037) (lf 11274616839) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 7449747535) (lf 16040927441)) (node (node (lf 5570207763) (lf 128653061865496) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 52232909905947) (lf 3227907)) (node (node (lf 120407194820755) (lf 14228062292) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 15101321375) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 111063963566275) (lf 66527500509225) (lf 3473779))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 53331750412361) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 11275321384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 1810525) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 15301656676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 1153045214564843680) (lf 3424585)) (node (lf 125905424130211) (lf 1026937276964839556) (lf 131407411765419) (lf 3539325))) (node (node (node (lf 918828892453732484) (lf 442385) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 51132995624981) (lf 14020102025499227422780)) (node (node (lf 10256524826167014998022) (lf 14630469686) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524279136297) (lf 105181121531399715324264476) (lf 3244315)) (node (lf 6375596059) (lf 8523341883) (lf 13134568226422340206628) (lf 3277149)) (node (lf 56628540203047) (lf 58829979607107) (lf 13429788191944442740780) (lf 11275378728)))) (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 100344827939109294114947140) (lf 61030076833871)) (node (node (lf 139273) (lf 16912621692) (lf 139273) (lf 139273)) (lf 3288703017) (lf 8120967241) (lf 8658083961)) (node (node (lf 1269787) (lf 15033172040) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 9298167940976408625308) (lf 3178801)) (node (lf 725166411895472272) (lf 11806492702015303909424) (lf 13208364209916567142438) (lf 3359083))) (node (node (node (lf 1220741) (lf 442375) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 7449731143) (lf 17248919761)) (node (node (lf 5570256915) (lf 98967321215016) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 104576584825608357357895706) (lf 3416479)) (node (node (lf 981871590655615122) (lf 125358956118106) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107771) (lf 1843297) (lf 3391803)) (node (lf 93469629776035) (lf 55531042021443) (lf 61030211084363) (lf 3408249))) (node (node (node (lf 237585) (lf 15704580202) (lf 237585) (lf 237585)) (lf 12684992683) (lf 15101206735) (lf 8389615723)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 11437233557518980268054) (lf 53332555816989) (lf 3293455)) (node (node (lf 10805813397) (lf 15301853284) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 6778806339) (lf 3244363)) (node (lf 125905692598437) (lf 56630151028807) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 253959) (lf 589841) (lf 253959) (lf 253959)) (lf 4228243495) (lf 12544200348022960848916) (lf 140754468831420)) (node (node (lf 711652314142883974) (lf 15704342582) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639541) (lf 123709890977949) (lf 3244321)) (node (lf 12819112095) (lf 8523341871) (lf 130307766132933) (lf 3318163)) (node (lf 92370185240710) (lf 120410416455883) (lf 15906726061) (lf 1089590)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 15906480331) (lf 69826438291535)) (node (node (lf 1187977) (lf 10200989720) (lf 1187977) (lf 1187977)) (lf 11879686313) (lf 1794139) (lf 8658067553)) (node (node (lf 50031738707987) (lf 983112) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559979) (lf 69825498701855) (lf 3227955)) (node (lf 2617548835) (lf 11806492700915523780640) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 73735) (lf 589831) (lf 73735) (lf 73735)) (lf 3020251173) (lf 14966989007) (lf 1153052362330144976)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 122610379350171) (lf 3383707)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 29140078370853) (lf 117111747289283) (lf 59930564976683) (lf 3539321))) (node (node (node (lf 630829) (lf 16912539772) (lf 630829) (lf 630829)) (lf 12684992677) (lf 5704933443) (lf 8523833435)) (node (node (lf 117108525703317) (lf 12080431156) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 68725718605901) (lf 3227925)) (node (node (lf 14832607389) (lf 1032294) (lf 14832607389) (lf 14832607389)) (lf 851282596235411612) (lf 6913024035) (lf 3211601)) (node (lf 8412490009117514285188) (lf 113263053914246) (lf 59930565189709) (lf 1105925))) (node (node (node (lf 9961593105864873607174) (lf 14630920282) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 14295793812) (lf 1153060608667254972)) (node (node (lf 18143619751945) (lf 12482838586) (lf 18143619751945) (lf 18143619751945)) (lf 8120639529) (lf 139103053766861) (lf 3227941)) (node (lf 14966579355) (lf 69823216705591) (lf 129757943210180) (lf 3514795)) (node (lf 26940786663461) (lf 129206509461699) (lf 139104127639757) (lf 1089608)))) (node (node (node (node (lf 1597603) (lf 1105937) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 15906611405) (lf 16040943791)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 51133398278219) (lf 3162371)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 15101321435) (lf 3473717)) (node (lf 2886000675) (lf 97322144410151951708749891) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 16040714443) (lf 1153052362061512880)) (node (node (lf 46731190542357) (lf 11275124776) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524836) (lf 122060556427418) (lf 3244301)) (node (node (lf 6241394717) (lf 128657893703776) (lf 6241394717) (lf 6241394717)) (lf 8389107765) (lf 1153045214564942032) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 954875284410613892) (lf 109412288167125515646877738) (lf 3391869))) (node (node (node (lf 1679505) (lf 11274616849) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 12470404363979179180050) (lf 8255135803)) (node (node (lf 7822230220957683957892) (lf 12080627764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825655849) (lf 68725987057693) (lf 3227927)) (node (node (lf 2214846487) (lf 16912449656) (lf 2214846487) (lf 2214846487)) (lf 1135011022027194524) (lf 1876069) (lf 3424597)) (node (lf 30239724216359) (lf 58829979623499) (lf 68726792429645) (lf 1187973))) (node (node (node (lf 1302663) (lf 15302008932) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 1630359) (lf 14093889002893577273406)) (node (node (lf 101715094462613) (lf 125356808634426) (lf 101715094462613) (lf 101715094462613)) (lf 12416614568) (lf 123709890928797) (lf 3375401)) (node (lf 1318945) (lf 69823216672799) (lf 1062977070777794724) (lf 3424613)) (node (lf 89464347826474012186542088) (lf 1053955576194228418) (lf 15906676909) (lf 14630821978))))) (node (node (node (node (node (lf 548883) (lf 835589) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 1695919) (lf 983057) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 8120868937) (lf 70927023841377)) (node (node (lf 828746454143238280) (lf 12483280954) (lf 828746454143238280) (lf 828746454143238280)) (lf 33539064422427) (lf 8265136760400524181660) (lf 3260715)) (node (lf 6509830169) (lf 105015844126878) (lf 13208364209916567371846) (lf 3424615))) (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 5302214727) (lf 16040927409)) (node (node (lf 1812127763) (lf 10201530392) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 50033349713947) (lf 3260675)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 14967070927) (lf 3473719)) (node (lf 11208532131) (lf 1613893) (lf 15638241449) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 835591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90673421238059478307651620) (lf 53331750395977) (lf 1666398938913718322)) (node (node (lf 86321931657363) (lf 12080037940) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 53332555817045) (lf 3211535)) (node (node (lf 10537361557) (lf 128658162139236) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 1153045214430625952) (lf 3457353)) (node (lf 125905692565667) (lf 1630279) (lf 130857723322570) (lf 3359103))) (node (node (node (lf 253969) (lf 1187894) (lf 253969) (lf 253969)) (lf 3154468903) (lf 6241820741) (lf 141304224653533)) (node (node (lf 10268893331) (lf 15033172022) (lf 10268893331) (lf 10268893331)) (lf 66524279136281) (lf 123709890978005) (lf 3277083)) (node (lf 6375596055) (lf 4228309039) (lf 13134550210374361710628) (lf 3342685)) (node (lf 88858040197222780681601030) (lf 12175256455500821782594) (lf 15906726117) (lf 12080021509)))) (node (node (node (node (lf 1335429) (lf 983045) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 14027432139) (lf 61030076833839)) (node (node (lf 270353) (lf 1032209) (lf 270353) (lf 270353)) (lf 11215841098488869093392) (lf 6510157849) (lf 8658083937)) (node (node (lf 32437673631771) (lf 15301640264) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550600218) (lf 1826911) (lf 3244337)) (node (lf 1008894837821505680) (lf 11806492702015303909408) (lf 13208364209366475784230) (lf 3391851))) (node (node (node (lf 1351813) (lf 1105974) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 7449862223) (lf 17248886993)) (node (node (lf 10403094675) (lf 11274731560) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 104576584816600607743361050) (lf 3449251)) (node (node (lf 981886983818403986) (lf 14630568026) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504365) (lf 6510338141) (lf 3440955)) (node (lf 1351717) (lf 55530505183301) (lf 61030211084331) (lf 3424633))) (node (node (node (lf 368657) (lf 983047) (lf 368657) (lf 368657)) (lf 15906218155) (lf 15101206733) (lf 8389615707)) (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835849238) (lf 51133398294605) (lf 3326223)) (node (node (lf 14832378013) (lf 15704342630) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 6778806307) (lf 3293515)) (node (lf 125906229469349) (lf 56630151012419) (lf 130857655943338) (lf 3473791))) (node (node (node (lf 385055) (lf 1187912) (lf 385055) (lf 385055)) (lf 7449468967) (lf 121510330671253) (lf 140754468700348)) (node (node (lf 1253401) (lf 983094) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 121510733455565) (lf 3277089)) (node (lf 14966595743) (lf 8523341855) (lf 130307766132901) (lf 3342687)) (node (lf 95668787273862) (lf 120410282221763) (lf 139104127639781) (lf 12482723845)))) (node (node (node (node (lf 1597575) (lf 1032197) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 14027432133) (lf 69826438291503)) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 797232803100295312) (lf 52233044189267) (lf 8658034785)) (node (node (lf 10404224882845128286226) (lf 16912449608) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 69825364451407) (lf 3375413)) (node (lf 2885984291) (lf 1597507) (lf 57731273498665) (lf 3342701))) (node (node (node (lf 188423) (lf 1105992) (lf 188423) (lf 188423)) (lf 4094009387) (lf 16040730831) (lf 1153052362330144944)) (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 121510733373595) (lf 3211529)) (node (node (lf 6241361947) (lf 14630764634) (lf 6241361947) (lf 6241361947)) (lf 68723570860061) (lf 123710025212113) (lf 3408193)) (node (lf 55528357437477) (lf 125907840311491) (lf 61030076801067) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 1032199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 5704933395) (lf 8523833403)) (node (node (lf 117110136316053) (lf 128654940913716) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 68725718605853) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 15704457322) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429913260) (lf 7181459523) (lf 3227987)) (node (lf 1368103) (lf 5436416071) (lf 59930565189677) (lf 1089543))) (node (node (node (lf 1302673) (lf 15033171985) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 120960574849172) (lf 69826438225983)) (node (node (lf 2214797333) (lf 116560715481146) (lf 2214797333) (lf 2214797333)) (lf 8120639513) (lf 139103053766813) (lf 3309861)) (node (lf 12819095703) (lf 69823216705583) (lf 129757943210148) (lf 3260771)) (node (lf 57727649128487) (lf 129207314800843) (lf 139104127639725) (lf 14227767301)))) (node (node (node (node (lf 873787397950718084) (lf 1187975) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 8707854109071898132676) (lf 131407344681134)) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 51133398278171) (lf 3187075)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637210) (lf 123710025195727) (lf 3522869)) (node (lf 3422871587) (lf 13356277955) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 1237127) (lf 15033171975) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 16040845519) (lf 1153051262549885104)) (node (node (lf 46732801155093) (lf 128654135607336) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 999920078253801626) (lf 3260685)) (node (node (lf 4093878293) (lf 15033368672) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 1013431976714698912) (lf 3391811)) (node (lf 88255274378863047984037892) (lf 1026932878448541828) (lf 109412288176132714901618730) (lf 3416479))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 1744981) (lf 2072701)) (node (node (lf 1237015) (lf 12482723894) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 68725718556749) (lf 3277079)) (node (node (lf 4228128799) (lf 1032312) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 59930162520101) (lf 3391835)) (node (lf 56628003282983) (lf 50033081278531) (lf 68726792429613) (lf 10200743941))) (node (node (node (lf 1433735) (lf 835601) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 14899789974) (lf 14093889002892771967038)) (node (node (lf 101715631349909) (lf 12483084346) (lf 101715631349909) (lf 101715631349909)) (lf 12416614552) (lf 139103322218701) (lf 3457321)) (node (lf 2214846489) (lf 12819316910) (lf 57731273482279) (lf 3457381)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 16980484301) (lf 15033171973))))))
set_option maxRecDepth 524288 in
private def p2446607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151434184c51112220454586ff10c62a244db87ad0f7e1ef454346ff9112131435688811516223404d80970a8a1a0c4338a81136e1eb43d987bf0f3a1ef437f86610cca1744193886f11021ab43ee881f08de035c2bd885b035e073c42f81e1008a07f240fc4750ae20b0a3eec8810fba207c50885750aee11fc1dc81af039e072442f801f03c2039c0fe804510b52a2e2cc886e95132a044334a11903e01ec5088574950f0cf43324a8593a21922541c36b10cd29f6356809b012e22245358a778d32151252fc3650cf527b62a585648d931b2403a46af8d5e1c6c15980b508e91e363c685ba8f8f194419986648d6b19444f646ad912229dc446868911122a0c4338a77111a224452f850f098a2a04325809b013229f42c886490f561eb435a86ad0f8e1ef433c86610c12174431d4a7d8c96026c04c8a7c948715245214a8394ee143c262807b00ee14e429584b5111a219c448864b00f201dc1c28a230f8e1ad43dd8665064e0cb418f886a9503025c04a82d305b60b9c431885b01ae042a53fca250cc929f631f863d0ba2182453dc66114f3289433c477393be1dca53bca5f00f601dc27884fb0a5529d614c82b094b30f1c52c4a6f816a29ba539c2e110cd29ae535887894e30bf406b830094df0e9c23a4a6d837226ca535c48d10dd29a62e8856294cf07842c44a5f94be2222532c2c914c71f34392c7b10e4929863e687878f621e1a52fc87314bb121c4374a5b83720ae252cc6090b0d295e27884ba94ab267c2b24a538b3e21ba39dc7d3071e1ace359873a94a3182c2c34a4f85420b2a4b6c96d0ef9293630585889497131423b4a458c9a2912524c3af0ac529163498a44948f1934522c5d30cc5290e0f0858a8d431ee435046bb8d7601d2520c299059528fe2df85bb08060f9a514c6530c1628a251ec2ed05360ca41584a3b8d72015a34fc59f0762158a34ec69f0d3928e619e86930cc928de03a86190d9a1db43cd4a358422085425584a9022204541f283dd12f51d263db874886b30e8420883c286af0d6402f8356946719bc336850513f128c62a48950945f192c33287bb0d6a1f1c4ba499193460fea38fc419077913de27b89908d9f1c7c3678648945b195451147478f3a1d1a515c80b0ba6200a514c36b0cf5289e3308a25939e1eea511c36b0cf92886013802303c216740fe4a1f8f061de250ec807138e200a50dc1cf1433169c2bb4a178c0228561a8866c884b073c2d385e70aed108e21184248d9f1acc3da46ab80ea1aac3674a1386660c32508c39f07a9283e30a8678941b0d2c3394a0b8bf60192380c6b30e0128262f38638940f273c3bc4a05940619924e3c029004e271a4fcc5ff13f1280e4b6871a940315242c349ff8a92162a3b8c679139e1dc24fec27f011127ee38c8736884b109433c47198f7e1c623bdc7bf0ef527e630080648dfb1c8437e458f8c16163a4fbc6af0f5d1b863db86e093eb1ebc3d8873893e705ec1c249f18cfa10bc33d46c780ea046436386e38f721b8a4f7c3bb00c927b619686648d631ac437f49eb8c8e1c5c3e4879e93d3149c1fb84c293cf0ed423849e58c0a01924f1c66513c31eb44efc7bf0f7927764e7871693b71a2c288867c93b30fe426149d789ce12f24eac6b30e3d1d6e3df875a93a71dfc38e49d18f56273e3e487c6939b1e0c3d549cb899619924e4c3cd0b0d271e2a485668df71ea437d49c586161cae35a872a9387009c01282b4938317bc33647438f521d0a4dfc5510c8d26764ce8718937b114c3fb49bb8dce1c1e3cc870693730a6c19982b0936f1a1432447838f921e0a4dac3b10acd26ce2a485649347104c4d140f185321f1c3e686b50d5e1c5c39a872505660e3c07882ca936315e42bb841b0bfa01924d7c5790aee106c1de49ad8456173a4d5c6850cf526a62a585d30b71269e2a585d3134a16e43c6c7bb0f921e324d2c33d0d12198a27ac4f5127a194c4a149a3882a19aa4d0c21b0641267e3bd899d8f7e1eb24cdc2c90b12262639387898f3a1e224c2c1e303ca25c64b8800a92ff06bc2bd44f5928626244a084f5130a08a4115822310f22104400865512fe24ac1fc83f707e6007c0448065025213dc4ccc31f132f05ec25e4995825212f23bfc6b10efd260e0f082c889eb2614114822310f2210440089831286192c32a89411256049c09080890bea01942e384f5087e12ea4c9c41d0b8d260e4c28223130621e440084c11286192c4a0899309ee01924c9c4f50981264627a8064930b26144a1498f869e17d24c2c98510f220043258655128224ac4c7832312ff192c4a0834f12fd263e2e685f509ee13024c2c879100226140a489430c9625fc4a085f50b99262e2e485cf04b21054032498590f220044c18121063a26144c585c8931b17a4339498b8bea25044c4c64b1285261e13f81ac930b05cc43c884110020a0c044843d128617343258655128224ac09085f4930724ac4c0c655128525fe43c88010c9619544a0892b069a0fcc03246bb8d8e1a8e02b86a30d751a7634e800a92fb0fe42e6497b8016015c34e87b70d7125e616489778f561c863e487208beb17dc2fa806492eb0dd433d4973867a198a4b8c0750d421ee4363496f8d8e01d24b6c6af0f8125ae1d085c692d3035c23a496785ea22ba4b2c2e105da231a4b1c02d015e051c095807700c9) (q (ReplayFast.packedGroup 6 0x174c474483b91721234459483782ea04b2419c94d0b422312417ca0b00ca0eec2bd482b84fa0a040d6482791de240c3f4895e904708ac56685c8903b2b342e348158ca21934480480d8aa229323f8c7f110130d9433e47f98ff220164ad85d312991ff60ba812a8ff3256c3f6894c8feb2a242e985628fe3288c46f47ed8a96158a3f4c3750cf91f9647f88eb05420dd418547e1929a23144aa8a4311e51f6e31186290b8d1f5e328864b120d025604a87d7091a124c44f47d7921a124444c4095927e229c24789148097025402547d58faa22bc16f88928fab0bcc16e88948f9304ac26047bf9272124445047b988ea054c23847b78c9e194447c47b180c204aa3d4c5c90f4f15ec3cfc1a90f3d1e960dc89b88f470a6c17481b90561093e2e3824f0b9d1e7e12581d28f3b25ac1dd83fb0b8d06de0db89b28f33165c4e9401f8ff2007a3bbc7ed0f451dd640a879e8edb20043ce475f90221e623acc8190eed1d5e40687748ea71fd43b647518fd21d7a3a7c7e10eb11d2e40487568e8320143a947338fca1d42046c7f10e9d02263fe874a807b1f6c3a0402b805600f2019c7d7006500860108732809700ac025404980560122011c08d006a008a00bc0170111005600a80888027004c044401f9076007a3d1c82f003d1e7e42a801e8f3b210400f479990a2007a3bbc859003d1dd6426801e8edb20dc00f475f9056007a3acc823003d1d5e424801e8ea7211400f4751904e007a3a7c833003d1d2e41e801e8e83207400f407f80fe007a03ec07d003d010e021801e8083010400f403d807a007a019c033003d1cce3ea801e8103020400f403f807e007a02bc73300ad01d63b6807480171db4005473f8eda1d3a36cc76d0db1156e3cc855a8d7f1e6435f46a98f321aa2353c7990d4d1c463cc87108d971ea436542ab8f520aaa352c7a90d491bd63d486f48dbb1ea436e46d58f521b5239ec7b90e951c163dc87048da71ee436947038f6e1c0a37cc7b70df11bc63d886f08d871ec436147318f7e2a421cec7bf07391cb63df875e8e2b1efc39646e98f921ba2123c73d048d051639e81448e171cf439844318eea10c2206c79d081906963ce81a48c8f1e9c32346f18f46191a374c79f0c8d1b363d286468ab71ddc2ad445d8eb21172365c75708b910c63a98430881b1d44206439d8e7e0e72361c74107390aae38a82aa848f1c2c12341a58de206920a2c6e9028901d636680748d7f1b2c03a40578d86015a35ec6bd00ad1aa635f805680171aa400546a78d4e002a352c6a5001526a632d8a3481e30b6407849a78a92287a4c2c0391309269632689a692eb152454c458f8d1a28a2224c5510b1d039601b80e4851f02441474189811e0622062c02501890f4632b8974837b009c0de41bf804e06fa0f4c03903d1079e01c81e6808f00ec1e840238046011a049c0930891030e01280c28e3f192c4d244518c9626aa1eac64d135100c6018871e878b010c1ea43c180620f02025c03d0095036e04d8450805b00b406d40dd805a037214bc099052d063604b818c8323025c0c84049807a0122076c03f01d907be02081ee877b00c41de418f812e063a0f6c04103d907c602081f0878700c41e143bf80620efa0eac031078900be01781d483a700bc0e94ab1805a2ac2542c41115090d66018835895b3061c175838e937f018c1ae47a18a4e12ea31bc7bf0f4226fa21bc637086e18fa56bcac912391e4e3ce879295ab170c2604ad385621c6e3d8871a8f1f1efc3c74ad189262422567c21b050917c62f885c7082215d2566c5eb0bda0192565c22306391b163628074959312344844ac78b0a0b22562c4dd15870d143324ac184e209bc1644abf86fa2af628a867c9577050415946c180ae1db43604ab98c96198a55bc549123d1a86350800a956b098c13082c8956708a418e4ab1815e051c06e41ab83560c72557c64f09961982556c24b06392aae0f185550b112aa63058678954f08ac18e43f587ea0e92552c325063a05244c54a0b8bfa282a551c2a106ea0c32550c4f10cde0e0625e84bb04b205244d1806486ff0e04041837e953f26741584a9d8a0a140c03244ff89fe14040324a9b80c2018c1aa4a998b2619244e6858a952f0cb448049af935e00c42bc4a9585ba2a4e150836105912a463d08646951f07844cdc551133507160e2857693fb01044fe4a3394662a36016803108e929b614d829911bd274e0dc89d314d92a262a4854b129d1b163db86c493a7274c1584a8587420ff250fc587143e158a541c02d02a227e2540c02d006211da53ec15108e529de14d82b094d726241644a538c9a174c3304a118c9619823aec7b10eb91df63d8877c9037206c3e747458f621d12504c5510c16299a40fca0910f91ca639e872890371e242c3450b8ca619ea045c6410cf50166356809b012e016402e808b0a0e29dc28547d988de040a3dec9d10cf11ebe542867c8117222404584fb14d51bfe53086788117022c35cca731111022e444808b0dfe294c43e408b91121ab402c805d0a121bfc43e888d098a026c04b85450d0621d4327881b01161f6432487ad0f5e1efc3d887bd0f9a224433086650bbe17741a080570d721edc54186c50cf619f4217851900ea185c44046ff8dfe22423eec9e10c911bfe53e805900ba14242858875111a193c356809b012e) (ReplayFast.packedGroup 6 0xc0c3eb836513f62c424e2c9a90472271438b4b1191720a6c199893f05de2c443d687ab13be1c544e78663061619ec2e885af041e18242e4893c962324fc45c8aed95da26da4fdc29b066613643e387bb0e56273c186830b0cf619f428a848111661f0424a833305d209ac38d829b14ee26a415989fb0362118c37386f10e0e2c362db821893f70a6c57582b3017204620d2c48313f5017618181a500ba218c46d8b0d16222332586cb0d11a12cbe337866d0c0a13da594c54f0a9a1a8202ec1a5060601744a0887916522c4448e4b2d8c1624f2595c6ab0ede146a594cae5127d1ebe22a84570d41017602e81a50f5e195c2d847af8f5e16c2591c36111e51ebe3d78b23164b21344604b2385d21eba4fdc481122919c659186708f5f12543d78b250a2a144c1b2828b0cf62ca414d832913f6120c593c29b109e221c59387170e421cac1658893014e0c32593c29b15d60acc05c884f110e224c593872291270b2c560889301c92ca624188ee964f1c5418686c706152c9624a880905171f3438d89a915d60a6c4e187d30d661f2c38a836506522c541c6830d061629dc159828b032e02e42418119109e1b9437386a50e0e2c6c10c4b23864e0c34590c10d097914c6298838e937704644dd8218963711542ab86f093f702fc56c89fb05652c6611085c8962b0ca40c0838e8e23028408c86e70e220a3a575c29b06620304159405d834a0c0c02e865711222c6c4b0405d834a01745754aa1802e004c0204a4d856604d418648198b76100c2df45f38be615ea02ec30300ba206444888c51252257c27882ef0cde19ac1c0832704b21b3c4a685ef162a0d5202ec05d124a22d4177883910e2293428a851310fb0cbc3d687b50e321c54359885f85360d941948b1880bb217c174885f09e219bc3358259064e2a041818b211012143c55084bd0976017403d888912c61b3c23b887d0bde2a12367c1b90b421b3c53b4b2189e219bc193829b163e1f3242fc4f10cde0c9c14d88c110be1f344268b1e90bf13c4540885f0702143c4044b1f8e360acc58ec0b508e5290e3e986b30f961c543e6871b05360d941948a4296372c4449446c784d61b1a58cc2b3061a0e3456c838f014204cc14580c50daa1b221c0c66f070219aa526c29b092a0d9419482e9149a19f258bc5f50cd92c560a48151098211dc589c43b15092c46278866f0cd609645408aa10512054403289a3098202bc3fe428989e211ca0d2c1a5051223444668b0d8902232a144c1a505122c1649f891d15cb121c4864adf8e161f4a144c1a5051224a42d8c48312bd0a260d2889f10020a242d885110906246a54cc2ef13530a6c56f45b189062004177832f07371eac4e78808865f19242d289088513257444f8289160a227c40442898f961cb43e6829b06062494407884f110e24cc22984c70a221bc425584a90222045408983db10a225241238957153217bc336866b0b9a0554126827d0a0e08b420c81a90af5091e1cd87cb0e5a1f4c4d4855907ba0f8c2d886a10d3a28ec4b7832f036a0a24123481188aa115c34e4801916a1ebe24188c0834b06943d788b912722344400893e8f5f069444f881115ca22b446988cf0a2223642d087ae9613116c35247af86ca0bd43d74ae59022069444f829b16122c341778801125a14441b283290cfa1f343e9871b13ee1acc1588ae50c91200617785a110012c3e2f180570f2d2c364a4889f160a2142584c811034a227c45d88b70a220d9433e87cd13ee23044268b090c912c2e10c87070dad2c262cf88b2960f20ec4604b058a2224ca581c87f108e1aea580c1b914dd2bf62d2890e9023069446e881112bd29be3bd87190ace29bc15a4811929a231441982ef100319243d687190f45069644f881115fa250c4a0880110f222e449588d11322145c28c893d127e0bbc43b87ff107e24342d286490f5a1ecc0d2893a95fb204457e851115ff24cc246890a95fb2bcc4af4afb8aae2be622c8730834b1e2414d85510e62116c22c8af90b12183c36486a5042a06c40d24af983be076c4b8481190222bde4af8af592862bce246891895e306bc51e4811913e204445c893f11a20bbc57847bd8f7a1922578c8090f9a27dc577c64915db1694486481190222bae4ae8ae7891a245a408c81111b22b8e24688ca9023227c57388090f9a1f4c38d878713ee1acc57188c106ca0ca440882e9071a07e453b4ae39076166c5714ae985da1922408c32906ca204444488c113220ba44ab838d14ee07d44064ae7913e0d9433e87cd0fa61c6c4fb86b315c30ca44a888bd15c20bb451e8ae583f20e32571c64905de20ea570c951117a0bbc3244adf865e2b760da82b0932317bc4c88a9d0cd52646302866d04aa09342bd85c90b9a0ee421e899095b71d2451d4a998bde171c335866d134605542834a918d661f4a526c7cd0f961f4c38d87150d66290e159830d15b20e3c09980a102b604640628a358daa1b92514c3750595287e1bc83770d75277608a897a90eb1b5435e408990ea005c00980150111274e39482c893570a6c398489f8cae197449b48938dba1b2242cc7e910ab1cc43e5485186ca1e8c4ee867c909b213417282ef118d213645682db115d1e8e19487a29093195c32a88f8908b0a84164484184562a9217cc841115e0be444a484185ce0b94449483d91da))) (q (q (ReplayFast.packedGroup 6 0x632366c6cd0ac52dde27a88fa96eb21e400a80130ed92dce1a185df0cc52dc62a7829d0e612dbe01d86a316d903b60b880ec96db10ac0b4896e93df11cc23a815513dd2dae2d0864896d3005400b803e96cf145c5074b6589122452367c2ef0d9d1d9e4ef87190ecd2d8e2d289b696c30e9c2384b5f8a2e19e24f0c3a713c12d7634c866a96b7114c2554b5796ae22a25acc7ad0c912d5e249891696ab1a643374b5396a20c2a4cec99d05652d460cb82350431066e0cd81be969b195c39787cd16992d3e2a986f0969b0c2c2d7867a8e171c2c3e24b4b822a04440624b4993ee26da5a3c39f077d2d0627384728d9b1dfc36649e59226121c49146038c062792356cb41012e026c3568546968b13ec2394b41812e026c2a245338a660e3a59ec2f313f52ce626e83370cc92cc6154830c961707844224aef8aaa076c2c44aeb88e22b861d08a8188220efa501ca0312391dce3b98534948712444a14a0380062bda4f0c0b508ed121624281888347068c59c49a98e360aca42fc9df0e45214650187c69037280c15944c78c2a0f3440d8a0e865f2a0425d428b924a06960d2893e848f179c2ba40738daa031202dc9e10f8d000e001805b0cbe1a6a02dc05b0f9a27dc03988b9127e0bbc577407380b601cc19788c105d201cc001805b065e2494443884f101e257446087cb0e5a1f3438d865705362bac1458b3d1266114c2638731095212ac1ed81150226091c4288957129217bc2e685c70f3e188c2bb428b80b601cc19789251182195c24a828a865f1f344fb8b3105de120c197407380b6290c57088c112662d044a882e90cae221c427845f0fa61acc3e587150f9a1e1c38d829b13520d941948b1510be0c34185838d14ee0acc0398111022a06c40fc81f5018a20345854809899a20225a1c9570a9625225a0c7d30d662cfe1b28b0586522b62570c05b1486124422f8ae1116e1f4c35987cb0e2a1f3438d8657053621341b28329147a0c34185838d056608ec088811504be0a3c06286d98db21c4a570c05b0f9a27dc17786490b361f344fb87d30d661c6c1b28ae09487125422f805b160a230432b82e914852c1624a845f0cae2134521405b80b622e449f82ef11ce2cfc4b1893a90130444255405b8cae016c4044a8182ea1302242c6bf0ddd016e242829b0606016c460895d06ca1444499850f11de0b5c58287170e420b240f0895080b71214246805b122d258e2cd81e10c9225dc422405b891a144441d850f0cae0bbc1b2890b05360c0c2788b05150212f425d847108e61c5c0868411028e1cac1868963064e016c4fc8672960b13c4540847108e612f425d80b5028e02bc09583a108220acc0428077064e0ff42fa8672904f0a6c4134485890a2c1259fc37511cd1216242887d167b144448d848312652c9e2f7867290fb195c404482786622aea400c40b0d45121632b8303090a1fa4413848311c5121640084850a26145432b887d0a26145424a8657090623bc1ba82d707a20ca45934485890a12444924b31890622d2592c20f0b9121f64388839124a0bbc43e4b1f866a198c11c830a95db0de41bb896e95c7177c0db4a29854228a24fdc3650ab5000e001891c938b0c2c18782a90231247646c885d95c62342207c40f01b5156e1968187071d01764318013002e00543a8400395ee000c181805d0fae21742ad82d705de23ba2adc00300ba0c0c3eb855b10bb22e445b836510b9156e001805d123a0d94495829b06660c0c3eb893f160a156c3e387670e2e1cac4e7830d093619f248ec003060601743eb836515fe217626585110f8e289433e476786660a6c15980b50f8e1314239400380062bda003c5490b2e159a001c9fb092a0c0c02e87d7000622e41b282e9000e24fa3b1c71b0e5d001e48e88770ffe0a6c19980070ec61eec39589cf061a059433e476385360ccc3e38663098a102c4e28b1f0d8e1cbc09b830c8d8f138c3548764800f001c2adc7c113ee2bb2003c91d06661b3c43b87ff05361f1c33184c5163e1cbc0038141056627543da8aec800f102c14d833309c61d8c3b387650dc2015c4d482390bb61c5c4ea83110f6a04644db8005000e02b42cd855b0dd1000e4fd849500ba0c0c3eb836500062c9436346cb802a1cca363c7e310ba0a6c19986cb0d8e19f43e687cb0e36277c38a8a7705661f1c186830b046a065c05084db0d7a1b0435486f50e121b9c0df8119148e01bc10c46c78d96209442e829b066614542898b3f0f821eec38d872b139e0acc186830b0cf60284363400386061f5c1748002949b00543af400380061b2e14d83331499000e24a829b06662cf43e087bb0e361cac4e789c314ee26a4159830d061619ec33e81b1014209ac28a81190dca1b9c36a8707018a08642db86f10d96000c5988491110d2cf624a8b3d167f14bc3e34a4d958a1f043dd871b0e562932598c5130a2a0a6c1998b310f821eec38d872b139e0acc186830b0cf602dc3634b318a26145414d83330f8e198c26d89c50d461b044b78795167e19ec3e687cb0e361c54598830c967f0a6c199861304d60c2c2f0872f0e361e924e2c29b138921d643a80c4967b290c33e4b3b8c16254259cc5b304312cde2398924966b03bc04a4b33877211c2598c29b13520acc35480a10dce0462588c005001211724fdc9fb0b6316c44a149fb80ba) (ReplayFast.packedGroup 6 0x12bc2548165175930fe0eb879c987b03ac03e443382ee02ca207c433081d30ee3e583d085a30dd415082d094f7192c53d4c398c9628445128a22986f02ac08b4c359736289460e49a78762269a619c7310f961a0253cc64d14f2294a618c2550639261e02c83f907e604840948065130e01fa617ca2510f9269e2ca89a6985b232415088c687fb104c1fe4c1780be1432058c0b10255156e16f83610ab52da602c801316d130560a8835c980b016400a801700261dd2437c28100b221ba001c2ad00051fd62d587f493db175c4f64bb180b2051c0324b1f8ca22c7a52ac2ef14a92cf63478b3c93f71a544fd455b8d2a156a581c80716052b761748adc9673194459c4b3f8d1e2cfa404c65d101106de2cb81b695f7196457d4a518aa2294243cc65110f12b8e2cb8ae296cf19545b34b6d80762db25ccc68917311fa632b87e89547195c55141a38472068a04cc43901312a7e0d48a9e81db02c40764aa180b2005400980170e9527f602c89fc90df0054550405980b221ba444c3751089016602c888897170cf453ac2d514e92a2e328833317610b6605f82d905652a062898a0e94ff035c539c2fb05812976262847090f30ccc331405980b221e2527c36b170928b60d4802e912308ac2e4488d81ae0b0a442c01901b922061b08a4e84c70e3c1ca8263051d21ce14c82cc90d7185c228826d0f39219e3bd85628dfb0b3437e81fc90c729fc33d481f847e09141ca423d847a0a3a3cec5490b111ae617a8b6a81170b741b585490b2e07842c4878b0f121ca43e7808b17391ab634d863a81371a3c2888a2c81330e8c1e240978bd219aa02cc05910dd01de09e838e80b322244488c15111a01dc43586510d5a016404d809714e614fc44088670a1e2a2c3f489d1136d01de4488889182a223432580770d5a016404d809714e614fc28786790f9a27dc3248599110101ee19e807985320aca03bc077110a2244305888080ef1ae430488890132305444688910c96297443986ad00b201e403b89b70f5a277c03d85d10e3e198c431832708e60e1460b8b8b063d01ee304807b0b8e2a0402c8a5d180901ee52e88730c12016403d85e7182e1e742384099813602642c8859f103d016652e887309ce0162615c341185313843324a5d94ba2222613c2e1059d3096254866107b617442e346ad8d061ab2611c1c90585308630b8450983f192c33c4c1d8ca20cb43314c1b87f212ea1cdc657073530664e8850a982f026c04b851d0a7d305634c86ac982708fc1c64c1182fe0e3a607c129064530362e9856490f3123443c4c0b97920e3a604c1290981301e530867a980b11c44394c0381ae11ca600c34b06392a064b58a8097ff237c4838a0912012ff611585cc97ef0b0415e815117ed2fee15e8bf9868e0d240324bf784b201924c3c5c104ae261c5524bf5863e0c940aa824d00c92fce29481250979107620e815500c92c2622c8b0897e32fb428084ff13f22fbe1a6866c97db19bc335834f13f12fae2fa83530cdd15ce23b8573058529262ee8a4897d3219c00a8013002e1dda298c5310a5e1992298c7c50d6614c25f3c67b13e22f2c132896e97cb1a4c346896097c700a4013856a97c3015c3cb85e097bf157c5bc4b8b81a20364096485b971612f23a7c85b002a005c009874e970b0a6416a82c8801b00345c24b89801a2e225b4c00d16d1180e0068602962f003458b49ef801a27ba1c0c00d07012cbe0068b2e95430034550482f801a20ba4c8c00d1321208e006882290830034420407f801a01fa40ec00d103901f6006807c807f003401f4081801a0202020c00d0081010e0068042953b003454e4a0b801a282a27fc00d09fd2a960068aa4959b003456649f9801a27e227bc00d09ed26c600689b080cb0034032498b801a262a2fac00d0be9263e006898e97bb106c1df4bdb88220fea5ecc14902552e5627d8b5c953f092c1164a8d85b60a6454f86488023007c241876c801f06cc14e82b4801b0044007800d172a2a32428c85113712f5e19c81bb05712f560c180bd02892f4e28c867c97a3182c285442389d619aa049c42301252f3e1b786ba979b12ec21f85c69797057c0b0867c9793277c39b426184da09820cfc19f032a0ac2130c26107192f1e15284570e6125ee04f897a978b049c25e4bc38c9a18da5e0c4d10c9e199256ec33915b92efe19c82b1047708ec1c64bbd8dea06fa5ddc42b0b0d274e0f089d297730a0c1c24bb7867a0dac14c82d50f9a1f4c38d87250d660ac416481f5176b0cf4344838c976719f44f88b2a9763206c3314baf8c221b121bec37d0596059c33e4bad8142045a5d5c37d01c60b2a5d4c48d0ea52a36007800d00222a325d3c39907cd2e96169820c962b0d8c58a4ba38cae0de455e413b872604ec1c647af83661eba5d0c1bb06720ac2560c37b158219ea5cfc2290b912e761b582c89737195c52f4b998c962a1a52ac5a1037229543244b9782f605d41904b958ebe2e4e2438752951b2a3400f454d8a9a153c34e4b91810a0f125c7c3b3075a25ea5c6c6e90f752e2e21d84c082df05bc0c749ed837627b25c4c35106a601925c2c34d069e2e125c3c7290c8d2e1654e8065083619aa5c1c12109812e0618f824d0649099e133819d042d2dfe0e7857696fb0cf417481b916f71df438d856516f3190c158418d82de)) (q (ReplayFast.packedGroup 6 0xafa66cc41701b50f0e1e18ca502e61ec666a847287870f0c3d84cb58d0a1d7a3d8c35919ae32d4293801707810f0e1e18359050609dc26084bb062e19cc3d84cc985da0b5447747b199de33723d0ccbd19b21fe433e87cd13ee192466443c399e60d6466b87b10f420f0a3d8c35909810f0e00b80130f620f0a5eccbd90ce533de67b86570ca6240267bc9070cb6256a679c35919e6130266ac0af19a9205640a89050cb62562679c08319e533d6493848312811fe63fc896099e70f040ea801b0f6133be20b81d4897f105c31d4387870e311400a84bf19e633846774cf38ae233b2678c33d11a533be25f8ca5062e19cc1c38a850976311400a8277050600741df841719b912fe1c38c45097e0052674c77d0acd334e24888aa8f932a4459e44bf99c2020c25f801919a6329225fc387003a1f24674857119da0054093817b097e2a141f983bc99db09fc675c225035933a600e83c099cf151c3244ce5917625144a388e917a229845044cbd996e32f2671c7d70cae2412670c28304f6172266fc8c512be237417788c512aa257c4bc88f294271c545094cbd997a25821b9c3731251337631d8cdb8a3a1a6a66cc7790efe273c3d9867d0c92257a3e4c01d077a018420887c919af05ec0b984be8f9300643e44cd5828e04aa663ca0312091a2e345895f198e2582669c12b028e11ca42dc29b14250e1e42d8087010a0e1a668c1070212053406e4ccf8aa21622666c9230aa224825fccbf91171331e348894290b7021c42d831b198e15c42d381ef0359331e2938cc6999721343244cc992ae25243fa895c997b192c32989588d171a2c65e895c8d171a143458940998f007425d83ed077d2f9664d8be4998b255c4a4895112ba2f4450387f496772cec4ab4cc3928e182c4a24cc192be32ae65589289973255c65c895089eb1eac3da89cf0d6619f432984f511ae2b644524cbf996e326c33d4cbd8d0e24fa65dc2970d5907ee4a58953118623c446d829903f532e632986fe95132a244a38551128932de325864d12b532d61ac84ba99670bb4658c29912f132be03283f31039310e3808c4282e305dc0b88324995b164c3ce89cd0c9132ae241894286e7120c28e894286e30dc41b9896e9953077c307c60f0b11329e2928523190b00546424ca590b62a142604ca389e22cbc33585ef0c0605240a8885b09822a1423b4ca18c3618745b44c9f8c7618d413982490b4e0a5a64ec3270cca326e349868912bd15e62d38578993325a406b847308322a745c48c9783960b1264ac96911c5277608889dc99270ccc43c8c918e160c32647c71304c5323629c847099170fe42e34c898916121c44c4c87867a0e3a5aac2770c7517fe33585ff16a9321600980170eb1320e37a86bc99030fe46274c7f8d26254a63ec06518f70eec2384a45921e245c5228912955f277c5574c4b98aa11ca3b8c521189518e630e82930c7114d63b88534975f184c5d7497b8d16000a379c6310c52096a0fac4bd097604841f9806483d30cf4130838d05622efc0fa81e90de606fa400c6890c960dac2c1855312f508fe19e86890c961ce43e087cd176a0e3c38f8a87047e2f9c09e880095970d34565454785ee0b8444a418d8a8e063429e4c79946617fc63bc66d0cd6140c5c4497b867a0b5414c867b0f9a1f2c3e9871b0e4a277c35982c905962a1c4b98bbf0566067c0a0840b12f51bfe30586ff101931d6592830a98e719bc33585ff8bfe2e22638c9f70c9131be11380148a8314fc317854098db19cc635c34f18d30d340324c678cde19ac1a7860298cb0f7435d4c63857a29c41614bf18d322fc23c6c54b148e174c3c64a378cf627c451b4c13848a304a11dc2410475318616e82a303b22e7262fc12d00ca05cc1a6821f06392bf630d861d0025272e2e385cd04fa186c1c447b7892a1edc4e545a18b422bf445d45a18b26168445e441d92961684461405980b210725fac05917e92fee02c8bfa97e301645f84bed80b22fb2006c05900192e2602c8b888c0701643014b1780b22c5a4f7c05913dd0e0602c8380965f0164597482f80b220ba4c8c0591321208e02c882290830164420481d80b2207200ac0590029004e02c8012802f016400b4a9d80b22a72505c059141513fe02c84fe954b01645524acd80b22b32541c059150528ce02c8a3293f301644fc44f780b213da4d8c0591361012602c804880cb0164032498b80b2262a2fac0590be9263e02c898e92f3166c0f089790c9131762a485930ac5316e2f485ca98b3016427984ef00c9053e0a78472981b152c6064bf784ae0b0a526c059002e29322bcc059039e2dfc2bc841b17ed315e32182cc97f3239c0f0893a8e0301645fc46eb84aa05541ad46d393f62f2460e46cb8da61baa1c4c059002e1b2a0fdc2d703c2165c2a481b90ace1de43c087210e02275416481fb07120ac262ac05909f213f40324c5394c21e72628cc5112c2193c49b4c518c96195449a4c4f8b9a171c13e822c989b016400a8013002e023236dc6d30db52fae02c8beb0cd52f965f2895c989701641f9806509da046c25e40b182e202c2316c5410c5a14fa622c17b188931262688a10988f152c52385d314a6184c2b28a490286090435486a30eca25bc28a851909c531160b984bc988704841914c418b26235237cc60b11ad1bce37c86f2975b) (ReplayFast.packedGroup 6 0x1f5c332832d120e2e644644a9583c22a524e8c32d067a2322144c289188a274433586831682257c66bc95712a2182c48185910b4e23045cd87cd0f0e2fe650488ee96830a2462289d10cd619cc341859116822fe41dd8b890b4e27325fcccf70d06164468685a717f232aa5a0c28913a22d046528d5d09762a140428cfe968334346bf4289988a274433586730ae2188c3ed85c91a1a0934417815105112746622859113a2335c2d38d2d16821a2c57b8d711b2135666878a611ab135c65a0868b1b0a273650189cd199534b662285a713a216446868d7f0d1634b46b88d919206255c460895111de182c5048a6107a135c66968d0d1afe1a2c40a8bf99592143c25d4ac9959223fc47588bd1af20dd41728d70959335ac37f8bf909062b226b5c901117e35ac4764d2d92be0dcc6964d8f9276342447d4d8d8c1629444068679007609b421581691655362e1b288f499e719f44b1860b1ac92d066798b409b0b300c04a49cd939a2ffa591cb23120d35961b288fe99af27440428a85065d27466b28c4519ae169c2b889d09acb311466b83bb0b4e15c46b28c2d1b09359604181ef065e17146c28125035a01f24e8cbcd071217246b489d1097a11cc6b28d1e93a308b4417821d02550e265f286090c3a2bf400a8c4d190a30141c48a4d0ea62e6c17a89d08a87148425e8c2d02d6188c312854299af343466b85c70b9a186c1978c6e9b130ccc1e888c69b0f03546254bcd87ee2f326b5c2a105ca35aa6c2c52909790bfe1fb851f097508360b181188093012417f820c84d30c441868269043135b63288d6c9387270c3f3410185fa0402116c05f023e01fc1164d83990606f26c0c2a111dd26764ce86489aff147425d4d659afa0fcc6b485c9043a35926bec5c704fa17326bdc8fd07a223a26bcc8ff0fd223aa6bbc1c103590f0e1e18ca502ea11ca6bac36b11bd35ce5cd83651ae32c2c3e64d6f8d16280a6b6c333062135ae1ba89789ad331bc2e44c45988a16a46a384110782358c2394c2d8236049461680649acf02c423f499f933e001a6b2c065045a033c03f4d63897605d42604c2d963201f2536ca6d185935861ba88e29abf0dcc4af4d5d994a0a240bac17519a9281e481894912ae257447785d30fd2281c3f64d4b8f42192468d87ad0ef6352a6adc9031a9f23d424688fa9a97352c1ba8d4e8ff325344ad89610ff225b45294d59920a254c4ac88f11aaf182c1e84d4f9a9e23f26a5cd4b11d1353e3fa89009a9723b441e87ec9a4312ec1e183589a3b2b841df84190975346e1b289049a13182c5cd496386ca240229cc1b911b504ae009812a888324144ae88c311e20b941b08962878712ec684808515090e1e491848312790e0e68d866514a62a5a1bfc51f088109de690837f1a3a0f0c1c38571070614e427b834d04ee005c1cf83a10a4e352a13bc27b04ee096a6a2c9230916229229cc3870ae20dfc6908d1d07860e7c1d083830832351427680650a72352e261831b062e096c3198d4a9a8b0dfc6908d451a3b0e842e68ce112d60c6c261817b1a390e1e69083a106fe0e0c1c38c591a9a353a6aac8e1091a239a6a9c8e905b6234a6a8c48d1285353e1c1838709ce13c46a2c3c30d3635141c24d4d844617326a5c6f304b62d543138d498882005a6a3c5a7077d0f0e0bd83c29963253c45f8cb111d935065e885d90c262c0a66fc8f311ba0a6466f4d218706348427884e70d3635145c8cd4117220e126a2c08719b22d52076c0ed08fd350e2e685c907ee18242288c849a830e140bb817b08fd34fe0bb8b689a7b13dc1a68b2e9a77240c3e388d89a730b944bc45398a3e14e429b8b55002d34de27680649a6b245c699c48d128134c629380149a5f248c4948bd1124134a60a98155058527464e88b629a4300c41c14d1d887e005a4b1c90511e2254c4ae89631185346e35a88fc96171c944fb8649120623044a88b0b11dd2d561418b549a2b11fc05884c2988b10641df43c3810a05cc54284c2870f0e0c20c81d487070e1c1e183831a5215c46708d1b077231146908d151a3934860fa84bd04460c5c2e4862704b5346e696817b07060f0c6708d15070e3434690843f002e346a696cd0d097534ae38082c29a530e0c1e18ae109820c6c2e64d2798362654692c03f008611fa691c2e10c9134862e5831b09810e0e62283830785347e0098d1b8ea634660098d1a870733841c14cd79a1a335c1de4d098f6212f266bc063189d0f0e1c383c30ae20dfc6848cd71a320ee46528d17025234763a98d1b81021d7c246851d16e934661c383c30ae20dfc6848cd71a2e1474293801700260046008875e9a2f265468084ba9a13021c13d8277150a3024260807f062e04841db8d089a2b004c21d8c0883d3067c0f44d1392be33f43244d1197a223fc14d8333169a21e2687c95911e2254c50488c297ff23fc5ff88b0996b1a2c28f8c85002e004c65a8c049a1b10441d083bc9a17240c46c829b0619342612d806499af02145428cd69a0f0a6c194830c9a0b280c4834d03925222ac245895e87870f0c1c38ca50252340425d83170ce631141c28bb9010e09dc6814ce999d21f32681c51d19b21ab2680ca850742020267fccd505111be637c88d499fb23cc16d88dc99f7243c67cc48d127133ce66a8ca48f931f2443e4cef92b2182c4a94cdd85f6)))) (q (q (ReplayFast.packedGroup 6 0x1a6c0438dac858b12dc5fa427d849a1732139c00d04e613ac3bb800d058a10640ea800d04e613ac162828b04e6169c1e1882b04ee003425a84f7070e09f467b84eb058a143c2c88ac9058a0dca13ec34d134109ce0068419058a075428e852719b220ac34583c3070e003420c82c50a1a055425a850f04ee16442d382730f42357a139c32104e609f435643839222121c49042c5933e003427384f118b211bc1e183b91056143c26283a713961a2c2c88af7140e352c16988150b52072c1628327086a1f2c4ef83831a6629124e5c50f074e16443458af7140e352c6a98d4f1a6a272c37c8a7911ad272e19982db1b2a23b24cfc277001a259e25a8b8118b121be5be87c090570f0c00684b31afa0e1a1e1c00d04ee0a2420c84b517e90e1e2938529002d037633c860b070d003600683a1097600341d0801b01ba0f0c260832f17b10f0e5f283c2882f105c56b47fd8816198a1e1c00d01ba0e8408584c100361ff4415806107860752415c3b90742143c2c885a71afe33043d0c8151592240c4ae8925127e1364617443599e619e206ec0dd197210d23bbc77712be1a3c49f47778d1a1a5c4a145cb8ce60ed46344435801a0e8406e8a0d0216164421a83b517e20a2c2878cab12ca279425fc6490f56273c32987bd0cfa182c6cb4435801a0e84260812101ba31a433940dd97ca336c06e441789062b921e0c6f90c160cf44a94275890224fa112c48711c105be170896681bb00341d084c1065e042c06e812102de32f42878277074e16442d48527002e0a4c112831d064e1c0413a8d9b082e0ed431d86090cf21f2c4ef8a4513ca121c48f8d95124d05be28e800d07421304197810b01ba143c2c8816f064e0e9c1e0416f8b220e9c06e8af70b5232f4090850f04ee10d403284170a4e005c149816f0c7510d614a8435002e086c18e4435886a10fc31d43c19b3609d465e89650c921e843de87ab1b2e182c4e78387944623b2112c21b04fa12fc032416f8c1233ac4b287bc81bb32f4090850f003616442b883b90b4e0edc02580650a4e005c10d829104b61c0406e851d19b20e1c0b7863b08f6040c3048d031b4e19e46c988d911822edc477410b865e2f346be8016801b0034341866b17c9003613b8289001a042c3bb850f002216441e082251a8e104460484c10ebe1d4418c8da30b96182431187590cd61ef432587748eef2ff425c80308783042c287800d0512004413b8591154e08946a3806100c61044604832f0ce61d7c3a8807f0eea02046d186490f56273c6578c850c12307a112c5a90b4e15c4085800d0512004413b8591044a2c9c1e0822b035606b21e0c50f078212e418f43c198120cbc2e389cb0ebe1d443ac87750c12367a112c10b001a0a2413b82250822343411284b9064a088c53e8064844b130418c85cc821712ec2088d4702160044006828903ea088c25e812709760fdc13b83a70b220c744ca8255044a21044158014844b1d7c3a887410e961ccc66581b9133d042e2d3800d051212ec1fb84bd024e07d411185c910de15c40088da1132a16446cc875f0eea332c3d589cf00fe1d7c3ac8d4306d61dda006cda502160a2413b8ce51626130419782251a8a0f04339800d0632188c3188d3103d707ac142422585123394589832f1b4a09dc1128d451a8e018c008828919ca2c4c6d884c09b3725344ad8d9512c133960858d1c83f733940fd8d951b35089618e82251a61351608585a899731a0c335427592ae25746ca894882170a2400885910ae2369400c85a7009609d43358bf10ce61a0c193834d069e20bc6d5816f1a1a03742608319035a075c28782fd0216340c65c8ccb0f6613d43c48d97101a351213ac5711b4a169c1448daf16260cbc6bf852719b21a6c13a4db182420d726d7c4bb1b562a146cc808703dd36b666c82749b5712ec25e8411024201926d4c36b11d9369e42687bc9b4b0a2400885911a2e143c5898c09065e1d7c3a8807f0e961d5c6d187590c16194c3de86830cd632d26d1c2db0eed368614481f5069a19ca6cfc64b1b3b0bbc3de4d9b92ae251c46b88bf11da06e45464d99843e06b229cc5391185365e1b588ea955b24442c788e0806308ac1924011851209dc0088031083211bc62c8701155a34aa672c8e906d63392018c011180602540088289141a09dc239803115c235fa018c0d101b216442b883bb17f61c0403282d3063a0c7c111821b043e049c3af87750eae345c326850f196a1d643de860b0e9500460188011078136563fa896d148d364e4ae88c312a6182c6c94387870e255a13ac01506b220ac13a863a9a0321ac35d4ceb998a32ee1b588ee86b333ac00a40118ae20a2413b8359181228342d383bd00c6105c6ca80110976149c65d861f105601fa65dc69b193e32ec31d8d0100fd00466048bfd00213656144827706b235fa6c9c2f50f79340613a81ac86b310441ac87010ae20c7418f8d2b02522ec4111821f1a0135c60428cd48f47251445e87a311a931164b6856285130a2462284f1006131161448c450d16139c0184c458512131462285710b22169c018846f1ae2240c4a888c112ba1ad43e087251b0b2a544774c2f985e1ad26b8c4e7098a35c45018cff120a1eb44ef8b409ae3131416182c1064e0b4c32487ad13be1104696c7d70cc9289635a8a25173533fe4b286489683) (q (ReplayFast.packedGroup 6 0xf1e6ac83c7199625444ab88d911de240c3058333145d0f1e3d687b30f56277c3c489cf1a5a2ffc6c483330df10b1656a8322850b147420b41078f1e16e2069c04b0ade179c2d385fb1416164408382851a562fec0698300850b143c2e88be5197a0b141e1884d0c920a143d6896111ba277c4b943c39976257a083c121020e34a425e41078b22041c1af82c4862f316425e42c597ca32f466f842107860f1a083c121097a048416284c280970034083804b0af61dc418b83ed8b4e188c3cf85c8862f34f43354285909a12fc6d487328097012c08381d397e22bda025c107001a15ec3b885a70b22012c4a88957118223640d3c2e911de0784504829913122e72025c5a7001a041c2bd87710f3e2fc43bb804b0b22074c00c81c7034e13dc33586730c5e188c3188327069e019420f83ed050a0d7c18b84bd0a1e11ec17e847119a213d46734285864a0a14093801483a7169c083800d0af61dc45f881d304aa19cc3d3c4f1082d1dc650681d109ed1cce65888d68a1b289c33d44b998b211da226ca45132a12f425d812108990f1626283db0975086e094899517020c7c2618c590ff20554209850c820f00342d381070de6267c1e28c850a521bcc4cf8c85024e086c2bd81d1039212f426183f307f201945fa8a070eb1086e379899f190a049c25c8031043512e61af8be519bd0f16083899f0de60f1425c85291499086e2bd879f0436074a25cc3c5020e169c0068591097215ec0e48529133e1bcc00b8d1e8973267c37987a712fa17242e6860909721ccc0bd83248e67143c00a8c050026017465a864b1b3a1cca1e2c107133e1bcc2d3800d078a29340938aa70af607440e484bd09861dc462c83f307f22fd4286875f140f05dc5034aa78de6267c526857b024e1e7c2e68aa707e607d43cf8aa700ca05541914aa784aa0c8a526c01314990f16083800d078a15ec0e88a7d83ea291662c87f9082d281e0a980b2878b0f1408349cb8c122c624d0c7f903e90f162d3800d0f4e05c6379897d0b920f1423f81711941267e30e8b9e90e7338455947f989d234da3d0cc3103a51bce1fb861b0b8d041e3798919020e257c28e8d508dff19e430589e48de7041c2878cbd0b4e00342c8851d0d161bfc31381070a3a1bca37fc7a112a223044ab86ff03c223ba3d0c7d51056182c6d341078f42041c57b46dd8c2e1b12247c1d11a55041e3d08107001a123c313c9690129123e3d0868b197a169c2c88627109e221c4a888c1122a255c46c893f11de154416b829903c2282437f87850f16144c28a87310e5221cc16480a906f61b2436e848f01c9189e3d0868b0b4e164431387d59222123449d462799961ecc3c48627107620ac2468a0911c11e86083800d0e9b139c23846f3882e0a2a083c1070516041c20b463380c6305a313c8b9127a282447343c3909a332c3d589f7139e0f0a083cbe5020d12de3428d0e88fb36345e843c38cf61be41e18bd110fe211c403823f12a50f0e441884b101608fc4ac4107820e26540068d7f097a04841e1857b03a20724226c06507de34921e1c107097a04842d3800d0b2232f42bd879f07820c741af8cdf08420f0c1e389650c921eb43d587b513be273c359867b0df2304c4b9442192a6230c4ae88f11966236a1e1ccdf07860f1e4a888c112ae23644778bb717a10f0e66f89650c921eb43d587b513be273c359867b1a5e27c437c8c2b190e32c44b98bcb1a810f0612a835c820f2f94083439f924e09cc4ae41078b2200342d384e909da041c032421b84aa0c82083c4c50af606bc0e381d10f3e0954191831d025212dc0b98ab106be041c4a9895912ba258410d8cca820f012c1af8cbd05fa0e1466f844d00fe0e941e3847d020e1f541cf86f9077a32c430583c1151a23aa1dec95114a2255a1cfc44d19be32fc21087cd078627dc528864912a103f600b81270985004619e88d8801b003420c801101fa07521bfc36516450a26480890711fe163c46f41018096040213bc92704e7121c48b421b8c16306207ec0fd05120e84139800d073e130c0a58d6683f70bb43ee40fd8ae20044139800d083234341de801b073e130c0a5812700ca03f410d834d165e18bc31181fb0de503f62b88d2b17f600b407e847e84372f94008800d0832343413983bd0986052c28680651a9a32f4093839f003a169c2b884c504ee164424a81ed06fe1824313821b12ba25846878a610f41086e2108665064e096c10d895517322352210c7c10f7627dc4e78ccb1a260f9e65d867a843711341cb820f04360f9c2108016889b1e143c489df0f66332c6898b9911b10f9e1f3895f11822fe44ab43e799961eb44ef878f0786154466788190b0e16fc1f3874d0e8611342438046889b22d40f088e28787256c5cc88d686ff130c09383c306fe2b3c00b437f889a0dfa1e1c63305223522008c00d09ce13c462c846f09e609cc20c84c5074e16441e18b4700220e8468a8d4d0b521fe40e58d2a8ff31a2c3fc8ceb19fe1eb43d589df139e1e84508882b0ba633e4556482b9226123449e47a192a625642c788f083f7086c6a4401184e6003420c83c309e2139c3458c59098a09dc1d38591051200446a38bf5025212dc6928d4d043e1fe418e832703f50f0e00684e709e23164139841904ee15c42d383b905120b142618129024e349410f81ad03de) (ReplayFast.packedGroup 6 0x1e2440a41fb83f6105a219c21b0866004a5bbc3f90de6267c07e4b6f98860192102cb191aee182461f41fb870600342878ac90b2208140fd89a092fb1d4c243801e83f714b428781f3092a088c14a897d03f626545a68b5d83822c640d6860903ae25946564989933e00520fdc22312fa131413b864b131223340fd8a38931326241938665165f1f044fb805a9313096c60781c11725081600682050413113c4c44205965e08141048bfa96170d1c14a8b0a969b1d440198021007a1dd400f82ed02c12cbe38089a11617088c0e5825a95cb14744d042c58e020b1256dc4f108e12b5e4a889570c16192c443880f0dfa19e453083bc95ab2104645875e95a304a410d89e9064a14a411480128ed70db43b54acf95c625b45034ac9808a16a2559cc5903e92ac606c8472954f12e40324a79958a1aea047c08f01220e4a1e3c3c70acd29ae5c4867294d32ce450f4a5f815e0b0a4dcc701063e0c7409089b8945b277c4bf876a944f195c5bb46778bd600344c441618c921eac4e787b30f1221ac3da86b30f5a25fc4ef864b1856281c33b86c10d4627c4389896f051e05841c94a078bbe0cfc55c49d38c96144c28a896f0d4613741a08664939b077c30b879c9387102c2b149b9844601924c4c5eb07e613a420f40778f6a1acc3d689df068201dc332497f93be1dec2ee8c5d080e28423d4c03b0072162a33bc5490f56273c3d9878910d619dc0b4879d0b0e00e43d4497989d61a6404b489b87e6107a44bc345185120ee29e85ed0ff1205633b836d02d2161c3d4c42b16551e2e2c883a714d200323b8c24b14591dae6158bce87670ecc2ee85628bff13ac34c85fe8eb310a45d346fd8ca619e43e5878f13be1f343be8a79181a1fd452383d5080e09040a1842715b62e9a353c7ad0f661eac3bd89df0f12273c60687f514a6291c528886b17a20904203814316dd15be314847d801a11c2235c7f90a790fb63c789df14a60f141ea43c788d60ae21c4cc8915a2226a171c8f5090e23da16bc8ff0c162402025c0d108ed0116025895f008a246416b8d508097011402582d70eed0a263c987ce8097011423e85f900960b8c144857b03a2072427b8c4f164e0fcc5c44289851201142fc804b19ad0a2602285f900960b8c16b85a708fa164414487d51ad6182c6b982f905c218c2144cbff14c20a22171c04505ae17e402585a708fa164417185f90af60fb43358b2f04aa13da171c9cd078d0b5e2fc84eb16b90ad62308bc2845b2384318838880b71924066848d090e016c23884e701a7234416d88e6819b232c16d88e080b7233416d88e2808b034c23e85910b4e016c2f3822d120e231448c82b50af606bc0e881c9189e0fcc1fc80650eb2047c06680b301be257c4aa88f30542078417280e70dfa011445542b592c2241c2d385e708fa237414d83330af6257c46288dd05de16440d782b10e321eb45f28648845b016c2f385a701a611f42c882b50af606bc0e881c9189e0fcc1fc8065045a230448a89030ebe047c06680b301be254447782a103c2039c453804505c61bf2116c47d056a016c2f3857b03a2034c0e485a70b22313c1f98065097208b445a8487116508b617a8c4f07e601941fc856f035e0b5c1b2822c8973036425c456f8d161a143fc851d0eea11ee08f84bc845b313c1f9806507f2338c58587cd0cf619f4304850f0b9208b452284bc8713124c44a42d7920a23d447f88b1011a237c2b7811f019a07844db80b30f661ac407381fd008a225a15ac0d300b6179c2d38591056a24544818d6f0a5a236414d895d066623044a8884f101e338c379849511de07841ba82d7108a1c8c39387250e321c543c487cd13720acc685830b03620284107897d0b9218241c4858d0d0205641e683cb0a361a9c3b542b581a6016c2f385a708fa16445f282b4859b0ccc14d830a856b338c66587ab139e0b3415a88fe859b11ec52f42b594da213466587ad0e32270c3d587210f661e2441888691162232446f81e112f20b341bd82b508f718243d442b58f7a1624577858d16da154c350809f12fe0ad202dcbe501a6169c02d890712aa23144af88f305420b941b0897880b7034c2d385911ab2016c06985a708fa164423d476f87fe019223dcd9108f626dc17c863105ca22cc41d8487116a1cce2738c028c6323842438c948adf22c417288de88f7205424a87ad0f661eac4fb89df0f12273c5ff847b0ade253c47582a106ea0cb45a68ab88adf35ac504860b0aa229445e8882d10ca238433c8ca9079a0de427ac6ab0ede123428d447d8ada003223dc8bd117e355c457405b81a6169c2c88be5092a016c447881712aa257c4838d0512c2256c46288dd05360ccc29682ef133a19243d689df0e322f0c3e3887915321194413840b0d8d016e40a849500b6222c4a9895d12b2230c46d8cc705de14b423e864880b7016c40a847b12a2255c46c890306ca35bc1998bd10a3a1f2c25e8715021a342a23ec7b30f561e244e7847c88f7332c3d687b30f5627dc4ef8789139e2ffc23d88d711aa231c50488ac88f713d423d894e89eb35ac23dc3651a21016e262805b0d16139c23d84bf92be12de48c8487125111ee53683c7109a12dc342878b12a6230c4788d1b13a50f1e536895112ae230446c88ef12060b5c50481e106ea29aa02dc3c7120e258446e805b1a25))) (q (q (ReplayFast.packedGroup 6 0x24941d88171008223640058b730bbe3112005c80f109e221c240890305360ccc1d885ab0c96152424a80c90f821eec3be87450de2273c3958a49136a115c22a81b30d42002c35286b70eaa1da438486bd012609a408784890a36008c1e683d88193240c14d83330762152469684c509be03242b387790f021ba44ea8465056d03264438897101e28ec381829b066616ac2a4884f0a1e06cc40886f10e5e2c8413440418042249448a850f090224fc1e28021122a24940b88481127e143c020818b001a1fe40954041804205c44ae850f00be010431984bd097602c6058809908fd01060068ac9008a252449289510a92143c2c880410f821eec3c389cf0396017c481891512a2122445388ef043603244e583d0808308c41568903122a24941d8864b110e203c0f9859102c2306c0208c1d18561d7c2ee86c103262c6437b8609037a33a45cd41718042249448a850f090224fc0b883c58c5218ac41d417182e22682133c79d04da19ea0b8c22302e108d62f68b0a8413192c2898515167229a451d86dd0cf505ae1118c0f02d61d7a095c20900ca04ac23d875e82c3131435a4021808a164424a802102c208d443d8843128a243c4a383c50c921234249893904ce22821e2c7b30f561e244e7880d14a22f44136842b02d213d211ac161004232f40228a89159207cc2c88495078a214c445895312b2245c67782350c92123424989411152099e3998964846b1eb43d987ab0ef61e3c3c489cf101a29445e8826d08562db41e581690d921c1439e86fb147e06740f3837504ce175c11a8564878b0584010804515920f142198c5908e2003420d860688670114544850f00c6017c219800d17ba2d1c3c58ae10ba200743bf87c31422131468b8d148867164402d84158e9a189a1e2ccbd1512143c2c887ad0ef6277c3c583c50ba2284426284330c0e105425d44338f5a17443bd8565035e10cc31285428867018c3d685451a56035c3128432878b1eb43bd878b0b220f143d685910c4a1eb44ef89010a7a0cd62ef8335157114f62c8853c8a8b08c43d686250a7b1eac4e787b30f121eb44ef88831096202c4a7890112fe21ac3a685450a26145459c86ba878b1eac4e787b30f121eb44ef84950c4a220c425880b129e25fc43583c518b218c446b8b730b7a202c42588830f5a277c22f853c8c6311dc06b8432878b1eb43128295078a150a312c9df0ef6117c28785d307da2f8c305861110fe211c62389108a8708c43d589cf0f661e243d689df1106212c405894f11ae25fc43585430b7b1514289851514f1150e46b880b1096220c118845f092a14f62968814878b018c3d6878f13be143c1a381cb1a56096c06b820f0866174c52983c50b7910ce48984931149058602281f50042011428785910a861744314862b04ee105c29e84e903aa2a2411687ad08661dec0b04543808a00842c8800d045a150c13b422d8c9208b44b245439512150a226c5910c92105c1c48a451afe1504226809912ca070c23f80fb14e5150e2a184328a8b24ec49e87ff10ee1a9a2a1c7ad0ef6150c2e98be30d3e21b435389108a87121c489422d9a4608b2219c921124621c43fb86a682c32f8c34f886d12221a9c489402180422b342f6862b0c52143c022816118b20c5c25d814715c211da0b0c50f08d6105a010c021001a143c0b08c59062e12ec1f98bb108ed07c65b98a3a80931bcc02480148317007464041618042105c006850f04121fe4032847b0a1e1fe460d800d041201944be812b82c21bcc6b4818b0a81012630e8d688043012428780450042243c67c890f007a07c2010c0490a1e008401e812b1a69086e1fc83a514b22072095c021001a11c42878049004200f41188ce30b221314046812b0f5a1ecc3d589df0f12273c6968a110bba0bfc289851504361f1c19b88d510c21f9c4148d0084371fbc10d42ff91f61f1c468421b919220c4434875111fd04ae3248125819a034e24680d2811b00f40068626807b018c27389d71836150c3d84021882e09dc04680491592008402f850f043612f417f8125007a04aa10dc50f183614b414a8591092a07cc1ab816b169a1d2a0e0c8cb090e23320b5c1c10442096a010c50f183614b414a8591092a072c02080211632058631186250a79010625e82ff024a004c01ecafd006708742e4402183e600ac3a5801f006600f40108041174a0582046c00d00921644262808d04ee2cbc2628b40811b0034024850f1592072c04687bb139e0b8c1c4863107a2182458c80c901d70fe412740c99a4a0324539408d95920124671827703960a5402f850f193a023412d83f9043a1bcc3ed84c3103a005c312816b0a8902360e5829519c6143c64e825b044208740468a5f09860fdc04c801301d611fa0fdc6b511fd023635a808c8093143c02485ed14f9012628780450092243c0fd8cf91566018c5bb84e70a86265417f89890e8107ee022804903eb243c0f8c487123d054e1f9815300c9012656481fb03ea1f542878ab31616088c5ae850f15662c2c14a822300c62ddc3ba81290436303c261825507ee1a6c06d8b550866032c0f880488eeb2ea43b64751958a34020fac45f0a1e2ddc2c884950a5a139c4eb82ff132a07d40938231161626243a5803300421d4401e877505da1f7440ac64b0a921c7c1768a870bba192436387b300ee) (ReplayFast.packedGroup 6 0x2454492827517e2002a064c92502562452024c0450042002c02480c9121e147467c40c98a1e2a240648cf7050a13c40ea843481930a14025c4f10ade2fb2024c00b00920324010804b008a002c0248d2108e1032620b86990701012e00580450092012c57584ba8097105c34c8bec8067194c5544021801617a40068033004224540258161120604f406487cd0e3605c446c829b02d624943398477064e02d466482b282e317a40068a6b17d618bc44d416b8a3a09d2064c161019104f6278813c82c317a4006816102d6226c317866a82d717a40b08c6c80970084005804b124a24542408979127d058627b84b31a99012627587a680670084005850f0bd2058460d84bd09760fcc1fb80970c4630b40248a4d0ebe047c019806482c32454287804b027b2494095c4eb04e9043e3bd87310f5e159a010c02100150336243890e81270ca4176838c804317a40068020809717a400684f1097a12ec3398c1b0cd611dc1f98623176230b41a68cd4804723ec14d88d0804325e456d8416801701142c8849500160084011894915ae257201ec13d04c5008e010800b008a008c0698cfb008a034c3ea8591008a32f40698d351512125401e87cd0efa1e1c4fb812b138e0584415848d0c16294443b86fc807b19e4305882a804707d465e827707061bfc3e5841713ca147430583ec8043024c0118903019a24fc2c88ac9122a002c4ae864b12a201144a48549098e221c427880f0042117c2d58495021e21f43e687cb0efa1e1c4ef8715007a1e2c524833516721b04354870902d6236423b804b01b2358c10d83f300ca2b343af8221040905ae373829b10b60b3437880ad023211740378009043100f63bd89df149200f2087c903098a30ba011c5910042024c4a88045129215240b887cd0f0e1df43c5820900462b443af822d021d008e56480450042024c4ae864b02e21f2c4ef859112a225242a487cd0f0e1df43c5820902d6008c30d861d149a05ec5e2402395920114010809312ba192c0b887cb13be16444a889490a921f343c3877d0f1608240b580cd122a089c3af8129132a2fcc60489e91a320fcc06d829300461ab446c85d10e3d05ae2628c590cca17b414a832702d505c6049895d0c96008400580450cf219f4304835f021e04a45c08170821f210456a875f0bda2b341fc8c5917050336049800b12a201144a485490042062c481887d0f9a1df4087409380420114049890f01a633e2049c021019a024c0f587cd0f961df44ef848d049e250449d85490f1604ac52e82fe849f011406941eb8126338c00587f081a7139c6bf8ae10e99024e06685910316024c0f587cd13ee034c32441eb831603340f58d32845b00c431081270091089e11589ad104617241fb805f0ba22acc4d98529035e27f41ac420987f2086c09084f3098107ae0c580cd0042002c32586790cfa18241af8841091a2b443b683f90b9e093c11483871565024e0108093159105c662c81708317008402284e702e311c40068ae117062b32011c23500450336010800b0b22245c066818b119605c43e689f715d105c6325817083ab1f343be878b08e1062e32589110a9204ac3e681719b1619f2095c77d0f161052066cac9122e192c48880210016164404988cb019a24340b087ad0f56277c4bf89cf16e62b14095416195d2232a095c7f310da28ec48b864b106a283c33c867d0c2e0dbc36240cd922215242c880cd0c921eb43bd810f8f161d32049c23518b2008c2f5847c804731644dc8b6f00ca0c6c25c82c5001900862d5800b008a2b242c884950042203c427888712a2252448a895d124a152432584c70046236404987cb078619f2064c87d1205024e1d885490ef6277c4da83b316e6225c0d98a3b0d7a1d2440883eb0e620a7c35283cb0739008e4ae8549124a008c481864b11de1fa415087cb0e6211846174023846a24542408ae5127d0086005804515920084011838280b706cc134402383ea09dc20b864b0a9207cc2c884950a5a008c0ea805b0f5a1ecc3d587b50ef6277c4bf8789139e1acc4358a0f0cfa024c4e387a9090e21c44668b73067a0bb451c836f0d8e01d409e8c8e81272424465886d106a1fcc32589df16e628b2010c021082d00f619a8a688043008400580450b22008c0ea803d10fa0b8a01ec7cd13ee08b2011c44f0ced008613b864b050a2b2411a800b089a1eac4e786790cfa18241af89b900c232ba005c0450b2212540108949122a002c4ab8023007a2492046c9ed12da2dca01ec9510c16257432586250f960f9a011c95112ae182c4a4895d0ba6221c42783b10902269c66287f5085605a43bc8b2b0f0609b4406400b80422574325850f1592002c01188d9011a240c14d803d18b20c5c60d84bb021a0fcc1fb80650236047c526875f0c3a0a4c11381eb00920d7c2e88c92807b240c46c89510a1e08c42f6803d127e024c29787bb0e560ccc32588ef06ea28bc16686091649024e28988d912060a6c3258887109e203c2878d3b098a136c25e8a690412043450987ca811b23644ae8887109e203c2878ab30bda0a540068b7702d623bc193829907863324357823e8047002c28780450046316460d84bb1a3a0fcc55340239592143c00580230bda0232020c4db0bba2842011c2351565002e010895d0c9601144a489510a922b2448a81f30b22)) (q (ReplayFast.packedGroup 6 0x300c02e8993002a005c0098d250a1e329c5f4868d0caa11cc16d80d50f7a1824305881d0ead03265268993002a005c009802b16d218f4243848d0926349400f80c90e9e329c550868d17d204244ca83bb07da11cc60180b501aa01743d88065106e26c416d8299180a092c12a899d0646086a1f6c53b0fb104262388475191a14ec62a853702120fb414a8a70932b005c00a80130c7a12340648d25194e14740448655090e007c249874f17d21a34287899308f60efc5ee84f91806017416d87bd0c12182c2e3875693272a8452685990c79264606c85728a0f10641618d2908de141a13ec9e30c91016602c81550af610641d0827d00c90ef65bd83bc9313273c04d478182961e024c3c323063a05cc5dc437f96460dfc6ba483d907a23c2402c80512c125fe49689350ba624c24bec7b900c90a5e043829692f72e0460a831e906f147441b478b94460dac3c587cc80f72374479807b12c125e65cd8d750cf50f3646888e706d61cf21e5c3cb079a25c2022c045128519b6336866b069a13fa4b2c5590e61051e19e81469137016463b42af8ef630340d989ed13be152c5298a4704ea0abc1a287310d7a2c2436344b98e4a08fa242c903097223620afc36b1832348a0aec15f02ba0b2a1d8c3b112490b7e16f88a68267056c0998484911713b43fc8883839a26c243fc7c911d521ee2ec85db0d791d5e00b8013002a1d5a43bc1c90aed030e51a80c287fb049c1fe422f849608ba1d8c91507622522435c92111c6247c2c98d2290d32bc446a4863936207340324861867e18fa42dc93b0b32243242cc7c9122221562cf89449077168432443a38746130a40dc05917ed10e6664896511b10e8e21c83a307f920560e4857a900325642a5894a841b083418847f58c8a0c323edc7c90b32166c2f38b7f11651e9e3d388da838f071c2bb47c98b26166448747b18c06019433982550aed1ebe4a588db14aa230a3d3cd0712091e964ab89490ba625723d1cca508e11e760c2838e831f34ac1a3824b0645053e0c7814d029d1e363d188fe8f171c9439e4289851216fa3c0c77106451de61b588f08cb7196c19245ed844617b42e4477580c226fa3b6c21f06451dae32985b90512142a1adc35b12211da62a885ba8ebf0a6442a47598c96218a286c64b0a190b6614c82d88eab2f2c1c740fd8106021407e42cd859a24823a9c80b1096220c35d463f9006210c43d86ba8097012c19142798c7e18d413c82968ea3142c530880c8e9b174c46b40dd81ba365c33e474b941615d23a2c36b05951d0623182b287fb130c1fe84bc8e7b0b54520473b84b20d7237fca650cf51bf640d86648de70fdc26046dd854a1a92369c22d00c91ade0e4816a8d5f017c0e889b08d5b265c1c2400d8af600342bb465b970208ba1f3c29905aa196c1f340fd87f203f2353c67d0cf20d7c304884087cf192c14c836b05aa0f9a34fc6510cae258233bc65705422162338c0971511196e3038b9c8c7b004c00b80150ea518ce51d86bd0d3a1bd405c82b3056e0ba40df462186c6341a097c6890c41006600c812e8c631a144bf462f8a5a25ea315c689140d18a617d8c988c4f328c4c846258d32285c27f8c728c43192c3b5461f8d1e274a303c039100114c63488530812302445f345ff8d0e1f22097cc5f025d17ce34386d2889b195c22645c38d122b3a2dec689144915be3448c2e8a8b170c4c345438d1230e229ec59310d50236326808c8a37165c4e644f78c9a1e3227ac65513b512e614d8a8a89670a6c6b644818ca2216a1bfc30306fd1006200875888fb10045d3447b87422f6a02cc25900b111ae2f7857688bb0db430b867e88af17e43354455814209a220ac575082a15da226c36517362b7c68344378c7e10dc06d40498566012438b44338d6a2f244fd442b8c162f0c3e5850a817f0d9405f441b839226ba20acd0d032335f454f85cc82af055c0b68190817f0cb414d80be87db18fc31e85ed0c3d0fae1508b8715290f9e378823e817f0bac05f8147935208fa016c0af028e00b21e2ca91167d094e6bd894c84a3094412982c2859f298c16743bd8f822ae21cec68918690e1e6b088f687031be446e435b9226182c48c42ff99862532166c9230c1624a2163c72f06190b161508651065a30741b08c908527253c4768a95117d0a160a4806484ef0e341c7825f02b626ea13ac4071385098e0e685f2849f262c126835a845b0fcc4c942279b0a254210dc05d0666313210cc6510599012632d804884130a84398420585de1e920f5c5d7036d042e2c582c70dd1039e1fc810a807f039c01f41d58e762f420c5c657135505c616d8a4082d708ac0d64161950619aa09ec0a50189034e5258a38808b300c669400b8016011409e892901a62bda09ec10f12bd04ae2498918821f121c48c404b84f60c7a024c29b0dd1002e00587770a3a002c3bb804b0092002c341810f0cd618ac235410f8d06180433540c9802e2dd2024c00b0092012e5f2800a809313ac3bb4021803200b2005c00b0042012427880c90096357423840c980160124278804509762b8456d404980922454492816b0b22011400580210092032448a8949124a2a24095890304ea245449283b112ae194c4a88887109e203c34c85ff11b20a6c68487cd0f961df43c38715021e1fb41de85d1079a2bb4338412b8092) (ReplayFast.packedGroup 6 0x3141788b3683471c6414d8333056e277c32886650282009453b81a308ca02940f880f9018907c64ef86510666199443c840b0f6e1c5414d86d10dae1b843548b7304722c7c4a6831106f2127c08c41a38e320a6c19982b713be1944332814110f2102c0128a770f6e1cc40d182f1016e213c4a4854d03e1068e14d89df10f201b42d5871906660adc53b82ad0346354c4a44455978203120d1c9df0ca20ccc332814110f2102c01287b70e2a0a6c5b98b710d521b0437386d70e12115413484d1034521c629686c68347277c32888970666199443c87150536119405c87310232058c10c848110e2068a441c9df0ca20ccc33284d710f2102c3db87150536222c441499196a20862441c19b0e6115663db89df0ca20ccc43c866509ae21ec20587b70e2a1944199829b0ab2222c39845598ca215642ed888292e3213c407897091071c5457d85b31105222e24f8b09032e12ca441c9dd0621066e1218c83033521c60378118907b277c5cc871506ca120409b871f08161a24328829b00061cc4296849f09c51ede41e88868d231a443db483d907a21c438c89df0ca20ccc14d82ed1472269c159483d910e121c436419b8abe066a3eec4d704f91abe3ee86608b630cb413e400b80161abc2d889608d5f257c44188dd0d5e20f2441c65f067a220c494895f1936120c4a184ed12aa23cc44589b1118a06bc2cd8a8c9107255447984f309ce220c4d8868b123223140d7895f0b3a2a32441cc5909e6220a41ec7f918b232aa333c8c505de257a2d8c4f1125213ac2d845f58a9e0a9c37443ed82aa05441f683f90165146e28d861706da301a1d9c5dd0cce0eca2e5c47308e203542fa85ca831b113c0c646ed8dda06220c6c4f903190f161e280d08ccf25b450846058b26255221dc605009612f4260843b0025181609389988c0726e43628baf16bd15ce16081d113de0afa22ac0c5000a11521a9c35308df2a741a8846e86a7181430180d906a615ca302c471077629aa237ca9d03a20b0c54e81d10a0a180c237857a8a0f181441e8a9d09e2199c0e885070af520f650689910c051f1e26b86bc8e9b0a0c69f44b989721f1a399c395050e18ea036c06d13a518fe1b78abc8a4b0d0426e827c80db197c3d2869310aa01b4691883c80db197c3d2848713ae124c4e6848d13b632dc402869314561eac4fb8525139e019c036836f008619f43a685190e6514964f1865f0f4a1a4c65b88050f56273c463885515121ecc3c489c30f521eb44ef85250c7e01341a0866509ae137459580dc84df162c13785868eab0dbc3aa49eb981619924bfc4d715850b6614c89eb05b11cce399897e8a4b17742ec89468a47148c292801290ab1f2442a49ed8a52149c00949e3928a174c4a74965854625924edc9db127118fe31f89470bbe1d4a31fc5db0ba618fa4edc5d31279275e49185d3123d274e48985d3121d1d363a688d2939b22942e988a09397283c30a8bba803f1a6400f49c785b60a641be49c38c2a27224dfc29905b60d1455d827c93770dac02149b98a320dbc33e49af867a2f024d6c9830c86299a44dc9af11362faa437c86f12e5108e34f8cf7120e26b42f48423109126b634c8ce2932f10bc13286c4821330ac0848a3b025e2ebc33d48c78c2e1c2a35dc6310a7a1aea385c36d0cf50eae59485650ac606cc1d544b98e160862219c4731666032a1bbc2d50971086e3438432808b01144af412d8cae0dda068c68f043501f6068807c823b047403e4123824601f2063c0c700f9032e065807c825304a403e40af815e01f204ec09d00f9006e00d812c8ef31de44b047d7932e231a0d6c1c90359047e08f807c8d3f1a7c3eb89048e9f132c3a744b989722e124c7c2dd053226b21a6c9af069a263c54e866a935f19bc2828b168c3301bc0388618935b06e44d449ab940a0ac24d4c23f067a2b4a4d3c4c51639268649d8b2d1285265e1b588dc86ab054412a82bb06a918166338a9d0c0a2fba13fc27f03dd2656288803293270f8c632487586c21d7a1c3c3871251058651984fb02c22d1241bc36511f102ce059807c8e7f241c14d88dc880310a410b87090e7e01d428c8400903b0ee42bd47d994c2299a20dc01d0835141e28386728bcb1e5c2f246a198d62c9a30dc61b0c3a004a03fc08500fd0eae35083ab0d451d7e1508b87108910f62e4843d0b991d5e3af8a2282e70c8c18e817307091d3e343851114f5033e067807c8c7b255447988c5152a241a31bc22b06450dde30b83770cf5154e2a98af88a7725744af85bd120514de62a8c7c8a57036427e847284af095c0174501921a144448c447b97c6200a1c4c389114e2d9449243ed82361302138c1b3000a003c158813f10e9021e33c82710cf902063378501162d01fe043838480fb020403f807d0025086e288887c8213137c2ec8a1081930b940f088888113196431b405d895e100c330404385da08fa015c4530dd1007e27d8096802b0dac16a8299028d004e5268015002e004c015801f090e18f2015c0c9149a005c00a8013001600ac2958d24805702245508993002a005c009802b0c7a124c692874f0a1e329c5f489690d1a1954238847500ba315427d80b505320b6c602899d0f7a086c304860b0bda1d5a015c02b0e9e124c31e402b9542042400a80170026010c0158b6907da11fa084c47b0112))))) (q (q (q (ReplayFast.packedGroup 6 0xd561aa857a805f007401744078bf615f21a1c1b506862a321fec817100e182c40543a38e02012a197c40701fb050c1ec40858106049c042801d01fa196c0bd8177074611fa07ec08501fa0fe41978c590446353412c8b9687db168435742fd80da1982101c1050206080c17e431792be25346568954810b049c04283171702020c5c84085810a05ec0bc896707da0cba042c08507fa05ec4b381270f450fb6093831f17020fcc01883ed00c91b4609484c08d93023c37446c7987a02ca362c5db0bb20812360c4b1095a138c266823684f7004c4fe827b03591afe1b982e48d7b0cec3ce46bb956e24821f3c7830e4226b216ac2d5047e1c941f3413785e20812033c2d1040900d601a8066809b013409b46ab809a25c2354c04d17c11a9601a804d13751a8e01a804d1765180e01a804d0c051a76026803513250eae026803507551a460268035132d19de02680350d75199e0268035131d0dde01a804d06ed18ee02680351351042601a804d0211100601a804d080109c60268270879700d402683ca8087013401a80428c6700d40268b8e802b00d40268014828f00d40268146855f013401a82ae826700d402681328c5f01346c1461f809a21ea303c035009a18ca2fec04d161d0f9e01a804d07cd02fe01a804d017d17860268035165504be01a804d025d16ce02680350c3d163602686068abf013401a8a3686e3013401a83708ab300d402689dc847f013401a823e8a9b00d40268bae89c700d45844091806a0242232c0351021115601a8b288893013401a8a1e87b3013436343d1806a01344494373806a1a92178c0350d390bbe01a804d12dd0b9601a804d0d910b4602680350d8909a601a804d0d55098e01a804d0d7d01d601a804d00e9093602686a8847301343604057809a015a11bc04d0d79086602686a2840b013451d41ff809a26120fec94912a215244a8890311820fac477408f9b02240a035cd7912a900ee4af890312a2252447785490ced00e602680350e2a0a841e887e906ea28a4560837d085e224c03a80a9014e1c243988aa3062608dc58640378c9623ca01ac847109e215c102808f105a07f40358037043200e401a803b0d621e2422489ff0b1a212c42186090bce18ec31a82870b4e209417281fe83fb20b401c80350076110c41a8599049a1ac43a3878904720f6422489ff090e0e9c42588431072179c4b48c550af620a413181af05b607f4412424d905a00de01c80370e4e1ecc16888311a461a145f888528473166401a803b0e8e0f6424383a708e220e2047c08f107d0866427806b109e20b4170884f0d0600e401b86490f661eac3c4872118ae1ea2102c83509262082047c48d106901ae2cc883480d3262c115824e80cf0a8c36e4051810605ca026c04d110d013e33e867f0c822b1a026c21910da2194102806b00d2019c028804d009e223c58185990d1a348c4fa808e843321941b5888e841b312c06a85368397035c53f81cb18950816170886483e3166c32441a3849a13fa0cdc07d08e5011e57781db13fe10b4023416398b20dca09bc13709ae135436041378cca19841a085dd0d8102b650585fd1b0d01be156865f026e257c0378d6f0a5a1c64199829b0cce0acc0d188c503622a641028857004e1edc4ef8651193621e4332840b02821aa45f087650ab202b427185570c6501be09b895f055a07cc0f8806f193633f411c406f83e207cc09b895f0346009c3db871513be1944199865f05360c0c4a1868b0d2221e4332824308161aa40cd86e70e62058c0378005032e0832095c12b115507c664d813712be1c644ef865106660ab43328cfd104d04de10c813713be19441998c9b0cca1c64156862f109a000c0f882ee843304dc4ef86510666326c332871903e6086417688268433277c64d88790ca20ccc332840b0346009c3db829b03361cc41b2816393be1944199866503461c5410c8481032e127c037413793be326c43c86510666199420581a30486009c3db87150536213c1b282190902065c09b86c10d5228ec3ca876502c61cc424f881100de07cc41e41638486157c2d985e0815b068c01389df10f2194419986650816090c3db8a3b0cbe0a6c15685590e6235bc408887080df068c4ef887904861944199866508161edc01386c10e121af437a86a90dce1c5414d81bf148e09a4056811900de058c4c8400d8bce0032177c8270473194414d87b70346009c4ef83330cca21e4205819b0e62090c29687190566119436382390ece20e20f8c1a313be1a1443c82430ca20ccc332840b004e1edc38a8719053608141b282ef09020acc4138be10da211940f842398346277c43c82430ca20ccc332840b004e1edc44187c68347326c0d141f1893e1b1a0d1c71905360ccc15b802514ee1edc38a89df0ca221e4332840b0282068c2ae81f104721aa45f086e70dae153417887310b660c2c18881630142115408c454d8f6e277c32883330cca21e4205871905360adc01281a30aba050411c8be103e21c544af88ef0e620dd42a646d193be21e438a865105361cc41b2854d8b66086211cc719147a277c14d8715163e0d944af41f18e320a6c19982b713be19443328141098a21e405a8a770f6e1c5423280a50a9a08e458f831102c6127c08c86e50daa07c22a6c0a508ca0504262840b016a009435486d703e3) (q (ReplayFast.packedGroup 6 0xe7a18bc95f001623744a686051339080e21c8be50d3e22146cc81d70406192c005831684072574493848b040622a221fc4c30d3e20c4192822913d90c8634f83f913b213041418017802e03aa141c95d0ff2316467a4017887e088c6a6825906422e5c14180168417195425841d3901e240c4ab8115022204da0a7c9690832162c53f86290e021baa091c1d312c104065f8847308ea140c28283b9003200fc0598123029e041408181010416218a41ec2a1170e2202360c559045f1b0426484ac842316ec10885b882771ce43e6813b072627c44dc8262835306a411746db8db6039241ac5c712d60fc44be482793d2004a1aec15506b920963708204858f0a6c08986f1058d20860c0836f071d1ff60128027057104de1f283dd026d172e2e584728ff70bb45d047db852a096a241c6970cf6120c3ac46758bce17242e3840f193d0e2e20485fc815302a41e8427f814609fa119c36501220e2c37182190466271201cc9f1054200e400283d08a5f0d9434b84830a5e21f22c5c0d719b90fd63398377863a088c54e433f853e0dca197c37b18410066282801885cf16443ed426b9582157a07ec8251266208449b80fd11c904ce1e5858a81fb24cc34680fd06ee24d207ec93312160b9c499868d1236242c17083f518aa19d409988350f5a277c1b580770f661eac4e787fb13ee010c46784510c120cbc07e8a110ba20cfc3c487fd04d611cc62a80d900ca208c227807d07e225ac20f47fd8ba21fec2ae8c4b01b2019450d83ff116e209c35440fd867e246c62a852d0ff603f41ff8ab100c90cbe499836b05c21a34485852d0ff61ff4197483592660b9c4db47fd8f5a1ed43fe89df0d66304c331413392660dac170868d121614b43fd88f902660a8419688350c921eb43fe89df0e2a2c7a41ac2e712650fd641a832d07ea23e241ac835098a017c118867512660dac170868d1216246c29687fb107a24b450587fd136e16442498473038e2ccc065889c8ffb1eb403b89df0ffa0f6241ec59f0c921eb403b89df07b2177433143f58cea24cc346890b07ea246a41cc223106f261c2e448358cea24cc346890b123604cc19783f5864e0cf446783f5125a167c13585ed0446261a1fac05f1416074450d8c62865f24cc170868d04fa0b9e2cc892e826724cc170868d1216246c29688f902660cb435a88cf04fa1eec2cf83f505ce24b414b88b684d709ac499892d0a5a19243d6877b13be18ac49687fb126201b417e8a47065e1fb22e5c5cb01950e6e1cd864886ef1894467813317e223e20f4c33d06ee0a640f44831850605ec21f8012905b28a45d580e103fd20a614c8ac084db05a413685e087eb0fd44994827941224ba388c5dd04310fd62d2890a85cf23e439089cf12660b9c1508ac086d3279c0cd426b92660b84472425f8a92272c33b41f986d20bba099c933126e0c0c1fa883702b62e6c19482ed10fa27c408c8133071d0466194829b0e721cdc38d871505660c2c683826b02ca028409a8118826724cc49b8303106e0fd40ad89f117360ca41768bcb15fe04cc39b838d04ca1a8a099c32905361c6438a82b30616341c07b826b0265056e194829b05da1f343e587d30e3627dc38a86b3147a0acc324830b1a0e0e3c5df838d03f204e412f815b0e21209657f892a8aab15541b94821890e242a137c54913fe09bc0f3405d89aa0172408c47308e203541dd87b08d071a0c63c47c7924a114c04447619936198a02ec64f0ec21f0402e478d937a138a38ec1e506ce0b220aec7b50d661eac390836902ba0e3a33ac65f18a119c617a859b03c219244bb8c2685cf227447c82e706ea0a845d586a280e70b8414c87ad0e320acc3da86b30f561c845df817115b208dc04f80728a670b841b584830a5e288a241c7d30d6614ca23cc48d12210f1e4a881f3055a16841e387190f5a332c3468954878f07cc2d086710ba225140dc82e9055a13143c6871d16d611e43d689530ef61f1c490848312761a6433a832716f20f1a3e3c673064e2de415c89e10acd11e61748b6b0f5a1c643bd81b9098a201c19e85df05622de415c829d053e159c05a81410c660e9c23c89208eff2c7415c4671898a1f1c0f982ad098a1a0c4a88c7f0e3a19c43c6471d8d062fb463f4671928a06e4262871d0efe19c42b247c7928a07cc15687c710221c643d68ccb12a120460dc82e916f229544a847c7928a0c9c19e895312a229544c68a88899f0f7426784a883b31eac39089cf0f5a22240ec80388f6f0cf4344864b0f821f345cc86630f42135c36247a9963a00523d1c36b06ed1e864dc8b6705a10a061b588e284ff027c16541ed83da07bc13f828110811e7e014802508d91e7634a86b48233046437182ee8f2b026c470476d9372021c17742638312098c37743a1874215d2382c70505dd1d9e05c80c1026d1d1e60e82c50f82129437843f5913e212448343d387a60fd2393c24b153900662818a9d09e231ac00c876c8df708e438940d3867a0ae45bc82b1016a159c32083a701a51a1e348839280831a1c02046e598a619ea36ec79f0f41079e17286fb03cd1a7634882048423084c108869c8cb7035c54e86690bf515f60f0857c8bf70bec64b42c1927e143c2888a5712650a5e06b82fb039e0b0213cc279086e0a5c06d44078776101a2bec09b14c62e722bdc133071d) (ReplayFast.packedGroup 6 0x13c4339832712ae2834038407991b223bc21c807880e313c43bb895f0ca6152c2ae893f101e11c448a8ae109760b0425a851d002609744a880330b2a1f4c26383c308721acc0c0838e800b1ddc2ae87a512ae175c2ea893f0ba2082c117800500e22cd412e801312be14441b6867f124a1f4c35987cd0e36240c4ab86530a96229c0008a0d0696223454e824b00a101c649f895f0a221ddc1b6867f0fa61acc3e6871b1206194c2a58b35114e24944af807f000228341a5888d0e4e3002000c8ef0a22203c46c84390eae000435e84e3046d0016117855d0f4a082c481893f12be14443bb89570ca6175c2ea854b101e174413b83e30cf21f343e5871b0f1e16fc03884c5099a19cc506824d04720c9c46c86d70e12085c002829d032e0ac415b82eb018901c64ab86530a2219e43e5872d07c601c440784a9095a0ba422d818501bd0ba64ab85110ca614d4222891484ef08bc1058903127e257c28887770aba1e944ab85d70baa17444a880330fa61acc13b86530a2200cc40781810a6a1f343c382e9122906060c2818100cd0ba62ca83d7140109de40784c5099a19cc506823904320c9c46c871305de0dbc0c0827707220ba4147422f9676257a105c93f12be14a44af8365060624fc288855d0f4a255c32985d70baa152c40785d10e2a1cb4105822f0b6a151c29384c5094219cc193830e845f257c1b2893f0a221ddc40789570baa175c105867f0f9a1e3c39687150ca6152c2df8545042a13341178309060e0ea448a420b8e5a1c5428886530c22184c2d785ad0a66133410c82ef0226082c32283128a4f12ac2938c328a8f191425383128a8b16fc254821508b21b02299c6530c22184c2d684ad0226044403343c98e5a1c5440481110fe90ea62ea85d7046e08642a5830b061a16d410982150226156427182ef07520f2436145298f960342293c903054e074a290c6590e5a14841f284a88a431cb43988b5b054e1562130c55104c2183a28fc5510c1a2722284c1cd0fb50226396865912ca0224152813701d51306268845313be1cb461242dd88a62e345e0416d82de23bc16e88c080930a6c02440478b2e011a026c64f0099000614e800081d71914075407b82da01ea116c6590459125624a85088037125400d43fb892a0fea07ec4c101f912ee25d80fc897b12f407e4129825203f208fc11f01f913be27780fc89e713cc07e411b823603f2090c12101f9049e09380fc89e313c407e43ef87de03f228ec52901f9141e29080fc89db147c07e44eb8a3a03f2274c4ed01f9139e27580fc899f13a407e44c389ce03f21fbc3f701f912d629380fc87f30fe407e43f387e603f2241c695087510fe32f800b158910ee19e865f0016199221ac65f001628e2039c69700e50abe32682ae8423196410842d58c96120a138c36b05a9011e004804680030004138410b8f06042a075c64101d50b6e16d8828883b19543b643c18d1e14ca1d5c6530c050e7e5f183aa870b33dc21a40f381e6240a1aec6550f41063616e857c80c301840c641618d320582190c86b1249057e346815e862f002c3d343158f5e2572171caad12290b7e2c687a282ab05543f040858ca20212141c5a710c509de3478820845b114c2674025804a1d9a103c6551371080e347863e83ef1a34463419d8696141a014c0290c65009e013862e831f018c0c7417d90b624fa0bdc82b12ad05e6171890282ef27944ab416d99fa257a0b1c41d12b90556419895e82a71efc4a4414f898603f2082c6570cf9040e0ce8276801b00fc00640f783c61192079c8ff12ea23f2043c63f010e0b42075c4a9095e059461b40e790be1e7206fc825022d031e1ed84ac8167053c60140858d2616c2034c54705be23ba01bc95d12ae25240088d9480632a2441d87ad0f1e16ec45f894714aa235a005ccbd0016314200bc3a710cd003606380b280171a7c0058127001a04a411580170b9e2a9444885450709005e34f800b024e186a006c69f0016049c09083f9001a12ec30d80eb0da5003634f800b024212d456680e680171a7c00583f913b20c84260864b12be058c4ec83f9002d002e34f800b00960c7c1918637044610ec413817b02ee130c0a980b28017021434f800b0e020d241f98069045a1b42005c69f010a03cc3258be512be0c9c46e800b00d222440aa85e7006e00c44a681af0c0a2a32005c69f010a03cc3ba8be501ee002c3798d270c9623744af83270c8200dc081806502a202cc06f8179002608a4192835f0e7a1c8c39487190f6a0ac468981af0c0a00344a64103844609642e4400b81e6192c46e869f17ca03dc4af83270c820d7400583171702253405a835f0c0a02cc32480df0f561c840b8803681ef03cc325895f05c223ca079c95d01e60b8447840f397ca021434f80f3068e1c041a483f300d20a0c36840f391b6257419380850d3e1de4478816d01e601a444881550bce252c01881af151a167c48b40318d3e00c467686ac81e703cc05980df0e7a1c9439c838f01ee00fc45440f392ba1a7c320899d05661c5c38c87210e6e0b240b8838d071e075c06f81f702fa03cc46188a9020a040c103816b016505b60a8897b0e760c542e440858d3e1904304843f07e60fdc2e285c1064a0c8c670874d10620c9c380801317ca02140b68439097a05541ae83c1040602cc05a83170c96))) (q (q (ReplayFast.packedGroup 6 0x19ca0e9c25d00932544305855109ce13ec492845309fe08c426286530b560014407827b0de21cbc3c885b90ed20f945f8890306ca012410a851903a509ee27f86010d3219b427f89030536285446c425d922a25242ca86530b5600142a886cd074e11c41d8425995d612ea124c24d0ec9084e335866f04b212ec25e89a3050908461fb84ba83a7240c4ab80050b76084c2dc880f04220f8c0e9832b16621aaa116c71515f6135422d849f046e0dcc10a83128253048410f88230251087e1fc85c6842f0dec30b81e50dc9075e0378c3a83932aac2c4858703ca0f2a0d6c4e3169e0dca0d5c43f09ba1dca0d4c5c70bda0fcc032419f85d22a8a0cac5630ad6153c12080268327019409084bc81ff0fdc27684ba81ef0fcc25d404988a6194c1b286810f961cb41168520806b0dbc1b685e0804b133c27480648043049c28384bc800b0094002802117e21e92010c8ef004210e41e1895712be00940ca8925000a157401a8bf112b900d646c82990ca6203c2ed85d9002208fc3d180150e362c6c0cf80c10c0d008602483c312ae257c3298025032a24944778005101e174414887a512ba2f9401084c5099e13a4380806503a20b0c15e8951167602d4169875904920d0432286c501ee1bfa010c5d1000a009402482910f4a2f944ae83c312ae257c3298195124a23bc407802109d612f425d895116762f443e687cb0f0e277c61586c508ca064c55581290b220e82010c5d1000a009402482910f4a00d401080b50586308c0e882eb035100d64ab85d1000a0094024829112ba176c3d28be50786257c1818195124a23bc40783270e02113c07f81ab102a107c01a895116760fbc215875902520a8c2708325097a1b144f9870304ba085a0d5c3c312be255c20883b701fa04a40d6841b03ae16444a88b3b0ea103fe380844f12be083c18c8035082203f201ac9570ca6107c4a88b3b07b615441448bd080431744002802500920a444ae87a517ca0f0c4ab895f0ca6065449288ef101e0b04270861f04f6083c4a88b3b0aa210ac5e880350f960e5c3c780210b7e0f6c07e40218636048409481270392308c01081ab043e0d6415e80ff00ca112c276853e84f70f0c4af88ef101e0c74028832300fe09ec0948397006a10ac4a842c18ba20014012804905221e9412482c1063a0144191807f04f60bae090812900ca0fbc22783b7083d0b062e88005004a0124148820f00922f944ae83c312ae257c3298195124a23bc40782c084931744002802500920a444ae8be50f4a0f0c4ab895f0ca6065449288ef101e09240e8825b041e0b064a88b3b0aa210ac5e8875905460a943e687cb06821d743c786c508da16fc3a482f107c211f2148c4e714190126012804912ba2fc4002424984920a440b940898eba04e4236404992be2cec0ca892509a2114c012830312ae25444af85db0cbe23bc40783c317ca1d6428583410f961b143708088804b0b0421c88d911de240c1b08957004a1e944ae855d00de1cdc3e5895d11de203c4af8be5047e2f4438d81e8804b00142e88699004a139c335402592060b0446c8329087223bc1b0808f19ee06544928957101e174422982eb12a215443e386c9058e0124378875f0f0a1c5c060872f03ca078c53a830b035e090c2d783070baa158401282050b0e0f3c168430794322522175c195124a114c48188ef19ee255c46089510aa20faa160c005058218943d242c1920600144ab85d10582286c46042e9821a12f2160c8ef06c2254411387250f9a18944af8be517a106560ca82c1000a1744174808f05d607440e48c551666066a175ca1b18c60d1c1a4882e85d306542e882c112a224544778a1b118205b42ce81e112a223bc4ab895f07862cec4cd419592ae174400282c1172a257446c80110872257c47782990bb61574407836b0f461a2400a863b047e0654392895103aa260c09c81bf0dea187a160c0050ba22e543d24005800a257a0a5c969077225a46018419092a34a40a581c900190afe15f82c3039e0c02002c00505150ade2d381c484f3230447783c303c209e20cec7cd0f0e0674504427991de1ddc0b686fe833b167448a4057877215d2002c00512ae09e415b8b3512a22cec3bb82c10fa61acc3e887cb0f1e1c543e6872500ae229a053c67318f631aa02bc7771292194c49f880f11de0f0c0ce8903152a230414b88d9087211345c2873d0d7a0ca438e8c13162a029c0f1838d061616d402b828f122a101438683cb05a2144c218419d878623bc2a8895d0eee2524329893f101e17440ce88d908721af4609898300ae23041ff881918d6083c339850915390ade0028279127e255c40785db0bb20ba426e82370daa2cd43bb845f12ae194c4a4880f114e0adc46c89510aa20b043e686f1027a005447742e992ae1ddc002894904f224fc59a88a7056e236424187bb139e2544160ccbb17a10ade48a8957052e23044a88b3b0b3a23bc1e1816d151d09e604a81a5124a00144a485d111de023c14c88d9052e035c0ce869b12d209de1dd8d2b0ae2074413c405780ae1792125c81d00f908be1ed84ba83530c8c02581a88417080c4f882ee8107020c0d48050830b165448a40df8a3a12d40094005834a15743d2892512ae175c2ea85d1000a13c406f847302ea06142384175897605d407e418596262a146b884bc81bf) (ReplayFast.packedGroup 6 0x1c8c304871518e901462f785a7050611ac0e2811f032212f4207863901bd008e0b08001003217bc001895f127e006c46c895100a223bc14c818d1182169c2358575039a0eec54e86a08033000c4af801b11b200144ab86530032240c14d836512a22cec5cd8551089a1dac3e686f1021a0f6c25384f101f90066001895f12ae245400d802308720062011c00312a2006c46c88c10b3a069a00cc00312be05840008b3b000a255c4a885510ca624fc2fc8019132a1f2c3c785b9003623642d38057038a02744af89950fa61acc3e687250e36203c1e188ef170a1af414c81e3177e04da00cc0a70001000e00c80d502c2018457a80010bf2006c0b0812500061c5c3d586491ab6164451e81af0aed000e00d81610002000c2888655139e1fc2001c125004623ec0be8329000619242d387ad0f561c644e782b100fe06bc23540618032035400085f900360584092855d09e219cc1938a9b00e2032c3d687b30f6a02c438c87150f121acc48c89071a0a1cfc4aa8599147a2c540f985a708e206bc2358cf700c2020c4ad8065021a098428f823106220b940cb8bbc819713c432480950b222042058c01b003213c400085f90ce62a6c3d589cf0162143c28e80df070a186c2e4821d042902c625e84bb029202c2038c01b003200042fc84f10ce62a6c06a8161128623ec513828908e2000c0ad83b91a8e21f43d8850f029212f200cc13b15e6006c0b08001024a048c09d80190f56273c2fc86550a2219f433c818f06be182403886a70bda31ac1a7818a803317e432480950b22054402b8019019604020c7c18f0276048c0b0899502f5063e23c813a831720bc2f885a70db905d614e833e8277048c06a801b02c204943ff8943130224ec0be86490f5a1eac3da89f70e32273c39086b316ce081c0fb80750e2605d42d588e7031e0a641b58d3902762efc14741759276250c49e858f11cd048e00085f9014f13c405340d58036058448e409f8cba044c31040718cfa0d7c1fa405189e217a433982d318d500060b08af70002006c03880510872006c0b0893f08be1444481836511b20ca432a87f111de0c1c1e287cd0f961f4c3c5872507921acc04f825d162a1b6a028c45f003605840008071024a0354028865514da0dfc3f887cd0f961f4c38d872513ee1c5435984910c92356c24685a11196243c47081f30ff60ca4683809305662d2c55a86d9051d035609286550a221ffc011893911f6234414482db065219243d687ab0f6a1c544e786b3061a024c1c78115094a024422a818a80e30004278847308e22b840ba405191f60b6c1cd40018cbe048c00d805100e20af44a480d501de058449f88d9122a17a421c88ef0786026c14c87cb00020ffc6358215044628c4160859512a10b065808a6f118206bc3ed400188722364477809b0fa61acc14c87cd0e362efc32a845f1462000215ec07102c217a402886550036049406a82bd10b20b0216dc9390b3e2432160c34d0c921ef43d58609139e224433e85cb06be19a41bb42bd8caa144428085170a321ffc49c88d110aa239c49d86490532152410b87ad0f5629bc37482e50366138a0c7c8d10caa0f3447380e105320dac16d8a4f031e157a038c0510036058422f8071122a25240028957168624fc06a80ef11b2195421c88ef0786026c14c87cd0f9e1f4c38d86b3177e00041d783dd088e1324206407180a2195400d8161024a01c415e82c10f9a27dc324848d05d31f2448842c180a2195403881610036049415e848d05810af649c890d0b3e26843de40d582c20252038c16100a2144449c85010b3e0ba2028c65f0246058427882590a3a037c15e850f06122524002895716860c3c3e6877d012a006c46c84f108e611c406a83a700a215a41938c6b03760ffc038430f92ae194c59d8678857b13c411482bd0bd20fcc636430982c20c24329817a8613006c0b0812509e20964287885d012a11cc06a80b500a20c9c06e87cd0e3627dc1598649053221fa183c07911de262438b42eb87e2171a169c3f301fa04a609481270c350b063ca890c85232b842e6415188e220441dd856d18d901860a88149010611da00dc68300362e242818c0300c10a264a1836511f5018604a801b00c22e220c7c55303fd020e07e8b13097901fe1698d8f127901464fc8672803f190432284ae80370b0454e801f0bee11bc281850509e20bac06b801b12d22b840c8888c80372b2c111818f00a201fc00d83fb0579007e160846f0a06141454e84f109f6007c14882eb01de035c14485a112d20efc0418cf7060e19241bf87ab139e13d45794307928624e447388b911f6076435c40839a56020c0c742eb858213ec04a42e9927a250c4d0815f11cd0b4e2888384818f0d5423b401f85a6226c477801f127e257c17480d7180613142788a9d0cd2196c32a809b0a2223043e687cb0e4a1cb406382271205031e111818f130e04340638c5a85d30b4c00f809485a7257c312893f05a613c4477809b0f9a1df41a9800512ae252404a89690c520e9c46087ed0b462452169c291127e23bc1b5895705a62f444a842d38fa61acc60188a7030e0e3c19382c18ce62ac44fc42bd8c36316a030c69900c1020e041801a852301a4314816c85130d442fd428585c2355213dc80512e6258212ec27f018907e61b381f8842b019454e847302a2)) (q (ReplayFast.packedGroup 6 0x1eac4e787b30f12272c3d6881319de1ef433d816905ca178447882991556024a003c00117ca031400385a1005620ec3d6877b13be1c6400f80a31189007e00380c5003e002c41d87ad13be2dcc2d0877b143a1ed435987ab139e1ecc3c4806f005603d40c588b1019a0cf40a8814881eb22f41e38b98818b001c2d0802b0fce237446a88ad136e1eb43d987ab0ef618c43c489cf15c614f40d18031801626dc3d589cf0d0a0d7410283410fb9007e00080070a5a00ac22f801f17ca01b454485a1107629543d687e3055e22fa00fc00b00da168446e88d511ae22b437c8685136e32b43de80310f5a1eac0ef81db0ef6277c3c789cf18ba06dc55c83d50a160c14200400780022f9400089530a92258429c88c311b61684296802b08be20ec18a87ad0f661eac3da877b0e321ac43c489cf0d66007c00580010b56254c4618539000e10242a489cb01ca174446d852d08be046448280c5040e130c27581290979031613487970bc60ce4146881f17ae031407a8200823300044098119153217f200fc0010016254c3bd8007081215244b089cb01ca33bc4ac87bd0cf607ac0b4801f0bc1046619886ce8103000400589051a360202049c4e30e610156473836b047d014e000800b1026241468d829b0652056c5cd887d13e204640498151071e0994348870d051e014c02a8bbf0ec608ca0d6c36b03d1069e27980ec834b000457341a389d60686261825881f703ec2a041918c6a103c2e3418f8d4a2382062c053036a0a3456e82b9072a0a7c0c486cb0189062e4ef877b0e32028e0dc80d2803f000400586490f56273c10387b50d661eb439687190ef6204c0c5818f06762f7c52d82b10ace028c09a81390c8a0a7400f838f09560e641b685170d7d063e000800b040e204c2fe82050a9a1c2c1d5418b8002204c0c581418282050c15c418b849213920b0c1430aca09d412083d882a3002c3aa41498016097a015c149124a00ac0d24149882e00ae21c802a82770004005895d0ad225b43b0402b805625244a88549124a236409d829911dd04ee000800b11b225745f2801102760acc37e871708c21ba209dc00b08d2118c5c6843a824f137c1d940c180160d1427080c10df90396005861704cd00ae015891f0d7624a449088cd05da000400589270d0a164c3fb852d136e1eb43d987ab13be01bc1578789139e1c845b988f71246272c0668677138e238a066c00b026225fc1a28acd09d609f409480e4805700ac0664125897a043e0908acd025100ae089802b0d0a043a015c02b10b2044c0928ae90f5a1ecc3d58789139e1c8424389190016277c44b8b7310b21dec50e8549139619dc4e388e0824b121c4884123800223bc4af895d101e0f0c3334113800209ca080c0010016252c03689728017000400540f185ca138c2f040ed81be0382072c4c50979038610884bd024e004a06ac4bb097a026407640d1843208e40fc82ef0dee0b240ee81be818f154c2aa87308033144c28a80c680030004068892500320692068c0190002105a065c58f11d1031e03a81810e260142053c3d3002502761e1850a81030a6c1948b53147901fe38c87410e61016647f859911e9012617a81f08057121c46540198d3200ac4af83c3009217a400c866b00b2139a00cc8ef0c4a236414c84390b560004492894912a215245f8890300320ca404e84530de2191c43a883d05b20b1c39789d503ca342c1858a77022a03945a887070dbd0126015895f0d32255c02484570056255c000892512be25445f8808f0196114c0e9402b80fe032c02c802b014d016631285e90d322fc44e0866b01022a6c02c84fe8057032c32a807f0c4a10e42d5800117e20dfc53680c7012e23a447188eb0a9200aa063c68d08721eac1908649090e0ba204bc68d0caa273c39080b912f227c410381f70e8a0b2417281e30b0a160c2c0878d0215020634c80970346020205cc68d139e1c84103826a80ff01fc053c001096d01fe0658bf119ee0dfc000807f11c623b4475868d08a615445e887cd0de21894536407f814e01fc2fc80cb17e233dc1bf852d00021a343128a6d017219242c880c708a6121c1ad86ff12f21f3438d86f10afe15dc43488fe818f33dc3fb892311ee248446682cd1a5e0ca422680f10dfe1f340ea8111022604540f181ad0dd902e63468cf70f5a1eac05c8719139e169c4bc857705ae2bc41c040b98d1a33dc1bf87ad0f56031c4e787210c86081c4bc89f10e8a0b2456082d707fa00e40d082e5052603842ab8372814f000405880cb17e200043128a6d08722a2467b837f0d1a031c19084870c92122c22980a711ea1cc4374875706521c8c3e587170a2e1464159897901720f42065c69909ce13ac10940c799ee0dfc3d687ab139e34bc4bc845304120b5a058c22511c5029e62088d280b3095421e85cd00b20fea04ec69909ce025a03fc625087101c6491854b123d018632a8517084e12a2028c393047a0e3a011c2e11525006e08f84bc8033195c21140038a5a1784351887d0845000600081610eed0006001895f02c224fc00d88d9000200642f786270046240c14d83290cae0d9402880d10f961c54185820f0b9a172421e862300ae15d41dd83fa80a3006c00188d90046240c194829b02c2000400c85ef12be13c45938a9b018e0ee402888c112a20d9432b822704f2) (ReplayFast.packedGroup 6 0x144ab8b3b006e07741de808d134a13dc3e087bb03661e1c4e780e5080200ca00cc1350022257c46c880f08be00643e687cb0fa61c6c39289df0d660794020843f049a1b5c47783c300f22b6412e401992be04d41308203003209640ee83bd0f821f140dd87870d660394168870d051e0f0c5da401992be04d440785df0bba016c2878511001e043c25e84c509e62e6403287c10f8a2e043c386b306be0394091801880b717742ef85d10406098422e8169010e06041778609040a016c0d587c508861acc399405b83ca010421f82188087236409a89030086174c305805a818f01bc39181d70b022222005c00b018d01fe005807e8173002c05c42178016085a105c00b0459052e005820a800300040a542bd801625fa158c00b05b90abe00584c0853f000424a40878016021a0fec00b03f900de0008036853b00045ab4039801600e2149c00b07810a36005896483b3002c0ec428980160fb213ec00b0e8d09ee00582fc84f3002c2fa427380161aba137c00b158109ae00589c684d3002c4f5426780161a8a132c00b139509860058a8084bf002c28d42038016080a0fbc00b03ed0966005886e84ab00043bc410980160422127c00b0aa50926000853a8487002c13e407b800201ea085c00b021509060058978847b0004400423980161bf206ec00b01b908ce00083168463002c37f42298002093a03bc00b00ed08960008420842b0004677421380021102108c00b0f7908260008d1a82c700040b1420180162eb20fcc00117c907c60058c2a83d7002c2984091801602420f4c00b178d079e005837c83cb002c5b941df80162d6a0eec00b12e5076e00584c683ab002c4f841d380161bc20e6c00b0c8d06fe00587308373002c3f241b780161fc20c5c00b157d05d60058a2282e300044094169801619e20adc00b0cf50506005830c827f00044ac413d80021a6a09ac00112b904c600088da8253000449341258002254a08cc0011281045e0008960820f000448b410180160c4207ac00b0615034e0008356819b00044a540c58016198205dc00b0b7102de00586628153000446140758002241202dc00b0a920a6c037833303ae1e643c287cb077a272c40680e5174606cc0f340438002002c2a488d912ba203c481829b00de0ccc3c287cb139603945d182e500ea0bbc36a87090086016c3318485077a1f043dd8b510de21cac25981350279016e00583330536177c039843f09ba1eec37e89ab0e5604d402d40438002002c4ae88d912060ccc407804300e6198c24283bd0f8202dc0dd877d073d01ce2ef87108087002c199829b09ba02ec37e40078002002c003894b19e2010c296894d0d0a2514469880300e60bfc544894700da04043e187bb0f8a1e4c4e786b30b7207dc019815108520b942f083e5094605d437440738002001c4a5894d128a01cc3d687c9136d01ce00389450f920004003894b11a601bc47e89df086a253438f840b098a1c642d5802b008633c43428803019a1aa4121877e80a3002c34289b70f7a1abc3d68499020d010e0008007129633c449c89450f920004005894b129a1a1413e83c111d1001e00387d500160004003868b0056117c2c986490f5a1dec4ef8a1d0086258446e894300de10fc00f848304f6241c26284cb021e12f406f80010f5a25840378907067a08a4479832506be01ca021c00100161a2c2c986490f56273c3d987890f5a277c3bd85490086236c46880a3040614940a4404380021a2c02189410016164c32487ab139e080c248800b0b2619243d589cf0f661e242a489cb0e421eb4028864501020dac33d80a902e1020600088f080a3002c0008731053223c2026c0011a362f4404040438086002c2c986490f5a1c641a2827d007a06e40a040438b2619243d689df0a921dec05187ab139e1ecc3c489f702920dbc021401f8016177426d86ae801f13bc2f582d2800f0004005800f000e14b4015845f17ca007c2c985490c921eb43bd89df0e322874051804d11ba25cc21d85dd00a20f644df88f280a3002c2c986490f5a277c4b985dd0a921dec051871912fe08dc06981b309c61cc414c88f2809b07cc01ec00b0b2619243d589cf0f661e2407287ad0c6215243bd89df01461ed4359803d17960dbc03b86fb00a100f600585930a92272c072814900ea0d04389803d04f9007e0008be5001e255400f800b11aa0cf4403852d0056117c4ef806f148e2dcc38f8b9911fe253c2e885dd098a01341ec80210262186c0d4404d91aa00ac42c800b13be2dcc403871f0bba25fc12686e7009a1e6c11b82190e320cf45ef8a4700de1cb43bd864901a61eac3da89f70366273c359804309c605441b6873116060a7c0ba8517001619243de87ab0c32273c08b841d07be12c2051c00b0bbe198c12085648127002c2c989b70f56273c3d987890f5a1a1404983370fb9024e00589df0d0a0cd42c98549139618c433b844917a5007e3d688590c91003e0008be50002254c2a4859312c2236c00381f30a5a00ac32487b30f561e244e780e5003e00042d585930c921eac4e787b30f121eb438c877b11b6003c04984c309d604940294093801600042a485931396039446d8813040e0b94271873105320a7c13783cb122d003e00085490b26204c14e81b3001e1fec15889b30ace04fc1c5401f8002002c4a989610c92)))) (q (q (ReplayFast.packedGroup 6 0x13143bd89df139e1acc50e8c1d071a0e3c609840b04320244022403391fe1fbc483803d11f900ae15680068043136449f401989d6009407b8192802b0de4020401184460092006c02101fe004a003c439000d002e4ef8b3917460522003c011001a001c00588d912be25444078135002a2494229827111dd0056407813511de00cc3d4809f1181002e0fc801100f6002c0e0800b0706002c0fc8011001a023400a8055136e1eb44ef89af009900560528388801707e4005800d000e005409888d511961f5c2cc89b70f56273c5e8845111ae18242f388910bda02ea00ac00d000e006440381251b2e23ac11f8299002a27dc31d80b5136e06bc2398591010d006600381f90022157400c8055005626dc3d687ab13ee277c38c89cf057a0cf421a81dd03ee1ff426284d50f6e1a9423986a9115e02d40da82b8803300340fc800700f2006414e407b92aa045c46e833d1232166432482430f5a13142688719125211cc05a807a8177312c29b8835019d006600c84930fe623841b5833d031e27dc3d487a3136e13142c0875880330cf444c87df112a166400c87a8814b001c03c804d08a6121c3f9827111c10136484804d0b322d2203cc079013f13e427e828280df00c4177840908061b8c100846c809b1fdc35288e280331314121400b802200342968007001604d440788d912be2544481829b00de0ccc39b87cb03f2034c052836510fa081c5cd8925028e18ec643838d04762cec05a81af02720a1c34882050bce312c12d84d5041e12e2005c0110016045c09881f9024a041c2cc80750c921eb43d587190e2a273c0968b67009a081c382400b8016131400c88d51192027c46540198016131400c8955120e246404fc59901090066342800b098a003400389d10486164402c8851035e0064043c4fd1361002e00880070aba07e400587e711ba04c446a88c9119616641b289b7010a1eb43d587b500ee1354029c9df139e1acc0438c1c801707e40058955022e241c48c806f0b322d62005c1f90022014c0b8812500ea0824083829b0b3219243d687ab0e2a273c119809f16ce04b443e84a5022a002c172405383f2014c0bc8019870601bc3d689b70b320062029c9d103f2004423980b514da0dfc15982390e2e27544e7872b036e126c24b8481039a23fc3f782df11bd010e1ad8487059900460218135002207e44a8895f11b2014c006852d000e13ac0608957000a2cec2a881dd00fe1f0c39b87cb0f2605440ad816901760db405f407f93be1e3c06280bb098a08ba021c043096e01fc02181c080ff07e402180070aba01fc4908125100e365c475823f002a1c6c23481ad179210ea03fc043011a0034063804301a2121c489833d0aa20b8c47087cb053201fa068c1f90a5a0b34666833d121216644db82110f661eac3da8789139e1acc4e181f702a21782063c053001a001c060c5e7021e07e427584bd098a133c27480250352088c3048837064a0c9c1af8759050600aa029c043097e010c006852d00a623644a88925014a240a05fc4290bc1029609a806f0f961cdc199829b101e07e406080bf06ca2e6c0a8838f03aa185c13140538086014c0e0408798262f443544053801a010c02989d103f214b4043817900de1f2c052838480a707e4098805303e600aa052c06f0f961c8c14d81f906fe029447581d504de09ac2f040ad91fe012445840a580de1f2c39b812d02a2099a043c043010e02360898128810f001c0438591136e1eb40378178810f179c20a4043801a010c00340558b3616644594043898611cc2758083008612ec02a820d0132071c07d847e8107130c27580d480f302b415b843280ab282c0a6862c8087130c275843301a900ae12a8224801b00341458417001b001c0068135101e23644af895100562304477803383c21e8a015c93f12be1ddc0158903027a257c09a87770066255c0028b3b03ba1eec4e7809c8067169c2f3824700ae0eec03c402b826a01bc3e58032801b1ddc003800d0056255408b894311ba231419e80490b36090c26e84db022e1eb44ef81dd0f561c843d987890e322554462859b067a205c2ae891911e60a645c5834302ba06c4354851f01a100ae3bb800d005624ec46881190ffe22e402489f700a900ae3bb800d1406010c003802b027a1ddc3d589cf01061eac4e7817b091a0b8a041c6750c1218740b4815b0a1e14441af80e1001e043c5fa404380ea274447f88fb1162166c121829311bd00de2798064805719242468b070b362442006c85d00b62bd4003813d00561ddc6ad8037001a1ffc02a817d18e100361dd83b900f200342e88a0b0086144455787cb01b900361dd83b90b4e071421b829500ca0474006809480f3169c2f381910506071430d811d019e1b1a02dc1a50231010e09084f3010500de2d387b90e9500ae3bb806f0f5a19240be848d1232244400cc0c711c1001e01b800712a204d44a488d90022006401581f912be04d440788ef0786048c14c82170f460054138863b03c602940dd804308b2138c178870f051e2ed439b89df016e0af42ee82048087130c3d440418a32041200cc019006f001c4a4818512a1006609e80070eee006449f4033840604d4407829b00de2e6c1b2887d0e461cdc2178b05028e23bc13f83d08033001c09a801112be23644a4802b08be254402183030032) (q (ReplayFast.packedGroup 6 0x170c12f8030805f09ec1938011821e0044006c007021e0032008c0110645007620b801d00ae001c06b800308e625a420c829f1a560efc02f802e803b105c0038057027a035c003800308e611d427984ef077e34ac032801d04ae09442d4843680b30d040a44057800e015c038805b00af001c0fc8059039612dc42c8007039607cc02b81f5136e1eb43bd8383143a00f2038c1cb011901ae23d891f00e20582012c007046a043c012800d81fa00341f983a280cf13ac25d4059808a105a029c24b000d000e001805302de01a402a805785c202c202ac1cb000d014e1428002809f0bdc450404d85ea02a2024c5c70b920fcc1fb80db193d0116059800680732c9407a4033800e087c2e383f30b9200cc0328229044202bc1614033843e046c6b4811e80470444269832b17a9007e15088450596038c0ff40158002105a005c579000d000e0038003022e04940fc800b0102084c2128215027e057c2cc81068007001c00181f9001600544aa8907065a23cc1bf82a11a722314212895b0aa20ac449482970255005600181f900160dfc00a88ff11d60cb4150801f124213445e082b10b7a1eec39580b90b6e06e200fc0071222124c4518297117a07645b1401586fe000c0fc800b0072007c1968033002a26dc01187bb0e6a2f0460e86b50fee238c4918d2f1826135c15087cb041610aa019c007065a15742d584250066012445788b505422f0404b87ba8073001c1bf800303f2002c00f8039002a26dc2c880230f76307435a85d1098a015c43b819a8073001c2ae8425008226dc01c87b30fd61fcc3f186b11441007e46f801f05ae240402c815e803f001c46f87ef06fe000c0fc800b084a02b4458804111ea1eac69c867107ce273c321864505460a940858617040e0f2a00ac3650f5a1eac3da801f13be273c3598c1d0d6a2d9c5e88015025a304c205875280670d9419687ad0f6a007c4ef86b31782307435a87f70065000e0228003096d006e1b18c108007000c022838280070dfc026852d008a07e400d804f0b32008c39a80030f9605e40bb835b11c224242de82a10569000e1208bd103aa185c54b80028047273c390824117a2160416b802311d9006e003804d06fe07e400585e700261f344fb82e7136d004e275852d048206dc0ea86090c2e087c2e485c70bc20fcc1fb8159002631bc10e802500360192027c1f9001615744db87b30f561e244e78385009e15444068bd104ca09b2027c9631202202c01c404d882e011600380450986300c0414045800e07e4005804512aa241c4a188f306fe0a842488d3911560a5c462404586fe013400380450b3223d448682e7065a0d6c16a404d808a0dfc09e81f9001615744db87ab139e056c304867505ae0ff401c404591fe359449d832d0a5e07ac2b7404180aa24442d288bc807326dc04287ad0f561ed400f89df139e1acc60e8bd10067304c20586a8803f0d9403b400382a2000a005c01f011a002c00f8685096d002e00f804506fe002c4a2894d11fa200c48f885900a5002e022837f003e002c4aa8929120e23cc2a48593065a0a8415886490f5a1eac3da80770ef6277c38a81e90e421acc0518a4701ea05040818844801701141bf801f0066002c403804c80170114019837f003e164c4db87ad0f661eac3bd89df0f12273c3908a1d066a14f401c800b008201aa019c37f11fe1fbc46f8593006626dc2e181e10ce21eb43d987ab00ee03cc3c489cf0e4205240b3804e808b007c0928075022e03340228129010215242c9852d054219243d687ab037e114c1ba82a1139e1c843f4826f03aa019a035c8e3070e0a840f3826680cf079c2f040538c9202143d687ab0f6a01dc26f8052809b248442c8041865a192404287ad0f561ed403b84df13be273c359833510fa2e6c0a8869d0719007e020801f024a01d408b80a90102082415081f91a71007e0fc80410b4219243d587210c7a01042d086490f5a1dec50e87ab0e42273c38a89df003e06dc033804d007223ac0fd832d09362a8a033c1b70a1e0682026c5a10f5a1dec50e87ab139e1ecc3c488ff116223f4318853d15c600c2020c01f0082049408b81f9019a15242c9807502e214b432487ad0f661eac3c489cf0e4204b4132808105421fa444481e7037e078c0784039802a024c5b388e904a60a841ba88890072093c4164041809a01040fc8859005607cc32487ad0f561dec4ef8715143a019c4aa894d0a92028c19686b5098a135c26a8471074e159c01382a704f2065c24f810080cf1ed435987ab139e1eb44ef832d0d6a30741b2838d071e135c26a8c1304320242026c1f311fe1fbc48388fd0d0a00f2020c1a3003f011402085a10eee20ec3d6877b143a1eac39087b30f12277c026806712aa23cc4a1894d118a05542a482a1003e2ce45718a6713060864216837080cf16843bb883b0f5a1dec50e87ab0e42273c3d9878900ce251445d80c911d1019e4ef8777066a01e449d88eb00d6007c59c8ba3054209bc289806680f3277c19a800b11720324473404d8b421ddc41d87ad0ef628743d589cf0f661e2447f88df120e22c447d88fd15c6062c130867709ba0d0412140458eee049403a8117019a046404082090b2619243d687ab139e1c840ad8ba3092200e2020c1f30eee00cc42c8007065a0dfc3bb8649010a1eb43d587b500ee) (ReplayFast.packedGroup 6 0x36001800b09d623bc48180ff00ce12f404c83f9021a11fc01f82c501d200342e8861b006500b6001800b11de240c19681b70ade1f2c2628715033d007e0018017001600b4481802500aa229c4af8365065a07e44a889490a9223bc0478069122a165410b801f04fa146428b82ef00e6135c017c18304d1007e001801712a225242ca88ef12be240c1b281f90a9206dc01d81db0f9a116c22c8725003d00b60d180258006005c005890312be0d9419681f912a225242a4893f0516009446085970b86097c01688a7167a17fc0c382f30e721cdc134877d13be09d42d9402d8006240c49f80030016230402f8227098a039a015c0030016257c0028b3b07390096001895f127e07e44a480450006002c00b88a712060d94477808f00d2156c2f9821b0e721cd420585df09ba1c944e782190e3a052a00ec7d902d1005e001880e801704d4001c02b002e002c00180070081005e42c800b80160a74349803d003a117c3248017004a12dc32487ab139e122c00588a3114a163c44a402588be1eb44ef855d0016000c00a8bc1064e025c016831f09160d7c01784b6802b179c4cf810f0022005407680df029e104c037401d804a19243d589cf002e002c001801d000e0c040188051006f021429b403180c600d4035401d92520a046974007803a169c00384071416016c03c4019810a006404340258016005c0498003060207b404083890bce021c04a805b0033014c01a8536802300640268010802f005c005829c802f00ac01b8031151201b4012800b05f207e400b804e806f00ac0188a8900da009400582f90346002c3bb801702a500c60158003004a00c40428acd03da00dc262847308e2010c0b5822b133e01240b940318006003c0fc802500160be441d87ad0ef6287401b84cb09aa24ec49c88b90062250a01bc025001607e417c80030512090c2e8832710e605cc3b88074801f003c087806f00960c8c0768223006d0146005809480870244032822305210096012802b80160e22012c1f9004a002c0158a890086013c0348016809f2a24005894d128e330c0278050802f09cc32484c50f5a005c23840439512009422f81f30016339c03487ad0f5609cc3bd89cf143a010c4a2894d0196251a021c9df016e050c3bd8565014609d4013824d162206640df402b804a07cc00580030086339c03487ad0f5609cc3bd89df139e135426b80b7005625144a68b67040e07dc430402b84e6135c26a84c516c200aa012c1f9004a00f60058068804b19243d6877b143a1eac4e7806d000601ec01285d1007a23ac4aa836b0136114449d860918aa224441a808c807b000c03686490f661e2403d85d103e6002c01e894d1156152403b809f04860c9c248807d1285027e03685d1098a02442388ae117f901de00588ab00ca016c6258a42807b1ed435987ab139e01b42d5803d11d20dac04d8077182624e435480850edd01f66258003106e08ac03e83b507e20bac52c83a4804b01b4001800b004a01ec007810f00de019418f805b09e6055a021c07b001e043c03780650096069a000c043000100ae0158194800f286c0034097857e001a000c001000d024e212800681230da4003408d8336001a043c573000d01f603e8006810b14ac00340278056009a041c81b000d020635b800680f708d400340799a56001a03acc63000d01c64b4800680df1c04003406b97f6001a02ec02b0555016e06c800680b3035c0034057805606f2026c347000d012615d8006806b0744003401d839e001a006c1c3000d002e0058003001a0074021808c803b016c005c003001a002c48c801d090e010c494401d80162bd200ac13d021e267c024883701be17140a7400b801a002c020803500060034005855d03f20054021816f0c921eac39089cf0f661e2400e87f7116a242447189210502081c19781e118c2260c32182a50265010e00380d712d208341dd848e802b00d40068015000d00d6001800d001607e40b786490f56273c0268071006a056c30480430bda006201ac52d02de19243d589cf0f661e24001835f1b2e015c6d480dd05c6147c01a4057821e2e0400c404d801a04f420b80070006002c06b8969180609dc2798a0a8017001c17d800a805f00ac268845300060c0c3d687ab13ee1d6c4ef872d139e1e7c6248bc103e2081c122802e803b00ac32487ab139e1eb439689df0eb627dc07780030606114c268879f18922f04122820703e20074017c1d502121aa402e8409080611b410080a10185007632487ad13be07c43d589cf040e31245e0824508a613443ad879f0e5a000c181836d1b2e2d9c037400d801a023400381f9001a033402b804d01522dac3d589cf0f5a1dec08b81630006035c00e825502b611cc3048969189613e41d38d2b035e17b411e8566801b01d425b807503f2015c2d0816f0c921ed435987ab139e1ecc3c487ad13be0074296800d005e090c139824503ea1dec50e8383040e0162017c0ef09a2135c26a87f7123e238c3158207049a08141b581750dde056c0c48686801b16840b786490f5a277c001800d005e090a006c5a102de19243d689df0ef614b400184c5001a01b405b806b03ea05dc23387ec80eb001c0fc80570b4205bc32487ad13be007400180d700be001c0fc84c518aa09ec1a3881b107101c600384c31805017e60180068063))) (q (q (ReplayFast.packedGroup 5 0xb3a004c017001615242cb845309a2007c09382f304be170c01380230432081411b82ef0dc21d241ae85190f9a1f2c0e989df0e5a077c07580ab00ba002452983e8804f005c00585c30a920dbc09782ef05ca1f043e282190e861e1c0e98341030602f40a284890156011c02e401f96ce18543e687cb0f0e1cb403085868027000c4a4895f03f2254401288c100260034477808b0c122cec2f6801e804b000c00580170036004c007800d03f225444a4854912be0e2447783c3004a255c0028b3b17a214343b587cd0f96135c24e81d313be0a34152862b026d009603d801e8047002c1a0802e803f31540428471159a01942088bfd0085006e001801f00270254007c003002e002c00681f912a225242a4895f001e004c46085970b86097c00d8925024e008c22984d111de05b41e1808b0c122cec30a83b1004a1464177821903e20d043e0808904d10096001800b12be05d415787ca8047000c007801f801a07e44a889490a92257c1e180108037000c46081f91292257c4a8805900be312c27c88ef009a020c03c808b0ee220dc59d40138006003c00681f912a225242a4895f03e6015447783c30022004c28c85170006002c49289490a9224541d88595042e0b9417786f500363114624401b802e002c2ef807303e20d043e082b10efa0a8c02b89b48027002c001892509a2114c47781f30a9205d42a187cd0f96177c2ee877d03a6277c0f482a303e2009c01489150b2a159a008c00300162544275801112ae001459d8bd100fe1f2a007c003001a003c145805900be01c4022841900de0a7c3c08078801f000c00681f91292257c009828b000623044a8800f11de2cec045401380060114145400d8006002c00688c10026229c179894912be07e44a8825f004a14b44818365065a23bc11381fd0e461c944ef87150e721f3435a8aa30036127c133401380060034012852d120607e44a4895f01de002c00189511182097c1b2832d11de05b4113808b0e461c9430a87150e7215ec551400d8006002c006806911de240c4a8894903e6007c4538023004a14b44af8365065a07e4275802d122a165410b8013098a0924134861502fe1782009c003001613ac47789030056257c1b2832d03f2254425e810d058a2a8c2e887150f96004a011c00b002e000c492895f12060d9419681f90a920ac4268845317820aa415382490ade1f043e286150c2e14643ae86b300460b9417786ab0dea01cc1d6813b08da015c07c823a801b000c005801f124a0094296890300560cb40fc8951129215244af88ef011e0ac427589150b2a085c016800d098a092435a86150f76178439581651545) (ReplayFast.packedGroup 3 0xdc026803500e900060018951001a002400388c10bce24542ce81f9001e257c00088ef03da0c040408019127e0044288818d0c12190c00e4011827a19d2007c00b000600244af895103f2003400a8957000a2cec2a8800f124a0f0c28680110041003e001895f0012003400a8b3b12ae07e44a88007118202740ce88ee801b000c481802b0016000c4af890306ca0cb40fc800912a2179c04988c111de05b4047822703c208c439186090e2a00e2004c0030016005c006830303f225444a4854912be003c453801b004a23042cb85c304be0bcc009892508a61344093801f00120dac0f0802304320814177835d01c6)) (q (ReplayFast.packedGroup 2 0x1c0028b3b07861432003c003002e001c0fc8001001a00244af89510bce024c4cf88c103de23bc1e1816d0102078448a859d0022171c304861b0462056c0ac8643054a1f343c381c88023026468683890a4611fc07480a7007d001e001828b0003002c001800912be003c000800516761d3c49f800d000e) (ReplayFast.packedGroup 0 0xc00581f9001e000449284d112be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446607 : (runProg 6 (evenMask 217) (s2446607,get4 s2446607 0) p2446607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h96 h100 h105 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446607 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,Z977,(R u6 Z1912 6),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z310 71),(R Z4004 u115 115),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u44 Z2234 44),(R Z3237 u59 59)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,(R (R (R Z1426 u91 91) u96 96) u124 124),Z2371,Z3515⟩,⟨(R u32 Z749 32),(R (R (R Z1583 u91 91) u96 96) u127 127),Z2601,Z3783⟩⟩,⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z1037,Z1958,(R u120 Z2886 120)⟩,⟨⟨(R u1 Z373 1),Z4025,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),Z2285,Z3319⟩,⟨⟨Z616,(R Z4117 u115 115),Z616,Z616⟩,(R Z1478 u125 125),Z2412,Z3572⟩,⟨(R u1 Z808 1),(R u65 Z1673 65),Z2662,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),Z2005,(R u57 Z2925 57)⟩,⟨⟨Z440,(R Z4045 u124 124),Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3378⟩,⟨⟨(R u6 Z651 6),Z4145,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1497 32),(R Z2484 u108 108),Z3625⟩,⟨Z872,(R Z1743 u100 100),Z2729,Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u44 Z2118 44),(R Z3179 u58 58)⟩,⟨⟨Z477,(R (R Z4065 u91 91) u100 100),Z477,Z477⟩,(R u32 Z1382 32),Z2348,Z3441⟩,⟨⟨(R u7 Z695 7),(R Z4167 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1535 32),Z2554,Z3737⟩,⟨Z907,Z1864,(R Z2776 u56 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3928 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,Z995,(R u6 Z1924 6),Z2806⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4010 u124 124),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1164,(R u44 Z2238 44),(R u32 Z3268 32)⟩,⟨⟨(R Z578 u108 108),(R Z4102 u100 100),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1445,Z2379,Z3524⟩,⟨Z761,(R u32 Z1589 32),(R Z2616 u59 59),Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3947,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R u7 Z1973 7),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z383 1),Z4030,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),Z2297,Z3325⟩,⟨⟨Z625,(R Z4122 u127 127),Z625,Z625⟩,(R u32 Z1482 32),(R u107 Z2421 107),Z3579⟩,⟨(R u65 Z824 65),Z1696,(R (R (R Z2697 u100 100) u115 115) u124 124),Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3968 u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1086 70),(R Z2035 u56 56),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,(R Z1344 u59 59),Z2331,Z3385⟩,⟨⟨(R u70 Z667 70),(R Z4150 u124 124),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R u57 Z2490 57),Z3661⟩,⟨Z880,Z1747,(R (R Z2748 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3987,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u44 Z2130 44),Z3200⟩,⟨⟨(R u107 Z507 107),(R Z4070 u91 91),(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1386 32),Z2357,Z3458⟩,⟨(R u7 Z706 7),(R u32 Z1540 32),(R Z2566 u58 58),Z3752⟩,⟨Z921,(R Z1875 u5 5),(R u120 Z2781 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3934 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,(R u70 Z1938 70),Z2820⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4014 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 Z1193 120),(R u44 Z2242 44),Z3276⟩,⟨⟨Z590,(R (R Z4107 u100 100) u115 115),Z590,Z590⟩,Z1453,Z2385,Z3548⟩,⟨(R Z790 u96 96),(R u32 Z1611 32),Z2647,Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3951,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z1979,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1291 u58 58),Z2302,Z3335⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,Z1487,(R u44 Z2442 44),Z3596⟩,⟨Z847,Z1707,Z2706,Z3861⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3974 u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),(R Z2059 u100 100),(R u57 Z3112 57)⟩,⟨⟨Z457,Z4055,Z457,Z457⟩,(R Z1348 u59 59),Z2335,Z3412⟩,⟨⟨(R u70 Z676 70),(R (R Z4155 u115 115) u124 124),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,(R u57 Z2499 57),Z3675⟩,⟨Z889,(R Z1768 u43 43),Z2753,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3993,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3208 u125 125)⟩,⟨⟨Z528,(R Z4075 u91 91),Z528,Z528⟩,Z1391,Z2361,Z3483⟩,⟨(R u71 Z723 71),Z1545,Z2583,Z3758⟩,⟨(R (R Z950 u91 91) u115 115),Z1884,Z2785,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3938 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),(R u70 Z1949 70),(R Z2829 u56 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4020 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),Z2278,(R u120 Z3304 120)⟩,⟨⟨(R Z602 u5 5),(R (R Z4112 u100 100) u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2398,Z3564⟩,⟨(R u1 Z800 1),(R u1 Z1647 1),Z2655,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3957,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),(R u71 Z1997 71),(R u120 Z2908 120)⟩,⟨⟨Z431,Z4040,Z431,Z431⟩,(R Z1295 u58 58),Z2317,Z3372⟩,⟨⟨(R u6 Z644 6),Z4140,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1492 32),Z2464,Z3616⟩,⟨Z860,Z1727,Z2721,Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3978 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u57 Z2081 57),(R u57 Z3122 57)⟩,⟨⟨Z466,(R Z4060 u124 124),Z466,Z466⟩,Z1378,Z2341,Z3418⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,(R Z1530 u96 96),(R u57 Z2506 57),Z3703⟩,⟨Z900,Z1822,Z2761,Z3900⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4000,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R (R Z2169 u108 108) u122 122),(R Z3232 u59 59)⟩,⟨⟨(R u44 Z543 44),Z4081,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1395,Z2366,Z3498⟩,⟨(R u71 Z730 71),Z1550,(R (R Z2591 u113 113) u122 122),Z3775⟩,⟨Z964,Z1895,(R u120 Z2790 120),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3925,(R u1 Z11 1),(R u1 Z11 1)⟩,Z985,(R u6 Z1915 6),Z2796⟩,⟨⟨(R u71 Z311 71),Z4005,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u44 Z2235 44),Z3264⟩,⟨⟨(R Z575 u108 108),(R Z4087 u124 124),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1428,Z2372,Z3517⟩,⟨(R u32 Z751 32),(R (R Z1584 u96 96) u127 127),Z2607,Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3944,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,(R u7 Z1967 7),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z376 1),(R Z4026 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),Z2287,Z3320⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2413 107),Z3574⟩,⟨(R u1 Z811 1),(R u65 Z1679 65),Z2663,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z442,Z4046,Z442,Z442⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3380⟩,⟨⟨(R u6 Z653 6),(R Z4146 u127 127),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,Z2485,Z3645⟩,⟨Z873,Z1744,Z2736,Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u44 Z2121 44),(R Z3180 u58 58)⟩,⟨⟨Z480,(R Z4066 u91 91),Z480,Z480⟩,Z1383,Z2351,Z3443⟩,⟨(R u7 Z700 7),(R u32 Z1537 32),(R Z2562 u58 58),Z3742⟩,⟨Z913,Z1866,(R Z2777 u56 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z997,(R u6 Z1925 6),Z2817⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,(R u32 Z1168 32),(R u44 Z2239 44),Z3270⟩,⟨⟨(R Z579 u108 108),(R Z4104 u100 100),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1450,Z2380,Z3534⟩,⟨Z769,(R u32 Z1601 32),(R Z2618 u59 59),Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3948,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R u7 Z1976 7),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z385 1),(R Z4031 u127 127),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1237,Z2299,Z3328⟩,⟨⟨(R Z627 u69 69),Z4132,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1484 32),(R Z2432 u127 127),Z3589⟩,⟨(R u65 Z830 65),Z1699,Z2700,Z3858⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3969,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1089 70),(R u120 Z2040 120),(R u57 Z3106 57)⟩,⟨⟨Z451,(R Z4051 u100 100),Z451,Z451⟩,(R Z1345 u59 59),Z2332,Z3386⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,(R u57 Z2493 57),Z3663⟩,⟨Z882,Z1749,(R Z2750 u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3988,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),Z2135,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u107 Z513 107),(R (R Z4071 u91 91) u115 115),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 Z1387 32),Z2358,Z3470⟩,⟨(R u71 Z714 71),(R u32 Z1541 32),(R Z2567 u58 58),Z3754⟩,⟨Z925,(R Z1876 u5 5),(R u120 Z2782 120),(R Z3909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u70 Z1940 70),Z2821⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4015,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1196 120),(R u44 Z2243 44),(R u32 Z3277 32)⟩,⟨⟨Z596,(R Z4108 u100 100),Z596,Z596⟩,Z1454,Z2390,Z3550⟩,⟨Z792,(R u32 Z1612 32),Z2649,Z3806⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u6 Z1060 6),(R u71 Z1988 71),(R u120 Z2904 120)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4036 u100 100),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1292 u58 58),Z2304,Z3339⟩,⟨⟨(R u6 Z635 6),(R Z4137 u124 124),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,(R u44 Z2448 44),Z3613⟩,⟨Z854,Z1710,Z2707,Z3862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3975,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),(R u57 Z2070 57),(R u57 Z3116 57)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1375,Z2336,Z3413⟩,⟨⟨(R u70 Z677 70),(R Z4156 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,(R u57 Z2502 57),Z3686⟩,⟨Z892,(R u107 Z1783 107),Z2758,Z3886⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3994,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u44 Z534 44),(R (R Z4076 u91 91) u127 127),(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1392 32),Z2362,Z3488⟩,⟨(R u71 Z726 71),Z1546,Z2586,Z3759⟩,⟨Z951,Z1886,Z2786,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u70 Z1950 70),(R u120 Z2835 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),Z2280,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,Z1468,(R Z2404 u43 43),Z3566⟩,⟨(R u1 Z802 1),(R u1 Z1659 1),Z2656,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u71 Z1999 71),(R u120 Z2909 120)⟩,⟨⟨Z433,Z4041,Z433,Z433⟩,Z1312,(R (R Z2323 u105 105) u125 125),Z3373⟩,⟨⟨(R u6 Z647 6),(R Z4141 u115 115),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1493 32),Z2465,Z3619⟩,⟨Z863,Z1736,Z2722,Z3873⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3980,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u57 Z2083 57),(R u57 Z3123 57)⟩,⟨⟨Z469,Z4061,Z469,Z469⟩,Z1379,Z2343,Z3424⟩,⟨⟨(R u7 Z688 7),(R Z4161 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1531 u96 96),Z2511,Z3708⟩,⟨Z902,Z1852,Z2762,Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4001,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u123 (R u107 Z2215 107) 123),(R Z3233 u59 59)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,Z1415,Z2367,Z3501⟩,⟨(R u71 Z732 71),Z1552,(R (R Z2592 u113 113) u122 122),Z3776⟩,⟨Z973,(R Z1900 u69 69),(R u120 Z2791 120),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u6 Z1921 6),Z2797⟩,⟨⟨(R u71 Z312 71),Z4006,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u44 Z2236 44),Z3265⟩,⟨⟨(R Z576 u108 108),Z4088,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1430,Z2374,Z3519⟩,⟨(R u32 Z755 32),(R (R (R Z1585 u91 91) u96 96) u127 127),Z2613,Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3945,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,(R u7 Z1968 7),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z377 1),Z4027,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),Z2289,Z3321⟩,⟨⟨Z619,(R Z4120 u124 124),Z619,Z619⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2415 107),Z3575⟩,⟨Z814,(R (R Z1687 u105 105) u113 113),Z2667,Z3839⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R u6 Z1077 6),Z2016,(R u57 Z2928 57)⟩,⟨⟨Z443,(R Z4047 u127 127),Z443,Z443⟩,(R Z1321 u122 122),Z2329,Z3382⟩,⟨⟨Z656,(R Z4147 u115 115),Z656,Z656⟩,Z1500,(R Z2486 u108 108),Z3654⟩,⟨Z875,(R Z1745 u100 100),Z2742,Z3879⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3985 u91 91),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),Z2124,(R Z3181 u58 58)⟩,⟨⟨(R Z496 u43 43),(R Z4068 u91 91),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1384,Z2355,Z3445⟩,⟨(R u7 Z701 7),(R u32 Z1538 32),(R Z2563 u58 58),Z3746⟩,⟨Z916,Z1869,(R Z2779 u56 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1926,Z2818⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4012,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1174 32),(R u44 Z2240 44),(R u32 Z3271 32)⟩,⟨⟨Z580,(R Z4105 u100 100),Z580,Z580⟩,Z1451,Z2381,Z3545⟩,⟨(R Z786 u96 96),(R u32 Z1609 32),(R Z2619 u59 59),Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3949 u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z386 1),Z4032,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,Z2300,Z3331⟩,⟨⟨(R Z628 u69 69),Z4133,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1485 32),Z2435,Z3591⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,Z2703,Z3859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3970,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u120 Z2045 120),(R u57 Z3110 57)⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,(R Z1346 u59 59),Z2333,Z3388⟩,⟨⟨(R u70 Z670 70),(R Z4152 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u57 Z2496 57),Z3665⟩,⟨Z884,Z1752,(R (R Z2751 u113 113) u125 125),Z3883⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3991 u100 100),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1127 7),(R Z2142 u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z521 u91 91),(R Z4072 u91 91),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1388 32),Z2359,Z3471⟩,⟨(R u71 Z720 71),(R u32 Z1543 32),Z2579,Z3756⟩,⟨(R (R Z948 u91 91) u115 115),Z1880,(R u120 Z2783 120),(R Z3910 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u70 Z1941 70),Z2823⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4017 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1202 120),Z2276,(R u32 Z3280 32)⟩,⟨⟨Z599,(R (R Z4110 u100 100) u124 124),Z599,Z599⟩,Z1456,Z2392,Z3557⟩,⟨(R u1 Z795 1),(R u32 Z1613 32),Z2650,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3955 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R u71 Z1993 71),(R u120 Z2906 120)⟩,⟨⟨Z421,Z4037,Z421,Z421⟩,(R Z1293 u58 58),Z2306,Z3341⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2459,Z3614⟩,⟨Z856,Z1724,Z2710,Z3864⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3976,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R u57 Z2072 57),(R u57 Z3117 57)⟩,⟨⟨Z460,(R Z4057 u115 115),Z460,Z460⟩,(R u32 Z1376 32),Z2337,Z3415⟩,⟨⟨(R u70 Z679 70),(R (R Z4157 u115 115) u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u96 96),(R u57 Z2503 57),Z3690⟩,⟨Z894,(R (R Z1795 u100 100) u115 115),Z2759,Z3896⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3998,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z538,(R Z4078 u100 100),Z538,Z538⟩,(R u32 Z1393 32),Z2363,Z3491⟩,⟨(R u71 Z727 71),Z1547,(R (R Z2588 u113 113) u122 122),Z3763⟩,⟨Z952,Z1890,Z2787,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3941,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,(R u70 Z1951 70),(R u120 Z2836 120)⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,(R u57 Z1225 57),Z2281,Z3317⟩,⟨⟨Z612,Z4115,Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2409 107),Z3568⟩,⟨(R u1 Z804 1),Z1661,Z2657,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),(R u71 Z2000 71),(R u120 Z2910 120)⟩,⟨⟨Z434,(R Z4042 u115 115),Z434,Z434⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3375⟩,⟨⟨(R u6 Z648 6),Z4142,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1494 32),(R Z2482 u108 108),Z3620⟩,⟨Z866,(R Z1741 u100 100),Z2725,Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3981,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R Z2086 u43 43),(R u57 Z3124 57)⟩,⟨⟨Z472,(R Z4062 u127 127),Z472,Z472⟩,(R u32 Z1380 32),Z2345,Z3425⟩,⟨⟨(R u7 Z691 7),(R Z4165 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u96 96),Z2541,Z3710⟩,⟨Z903,Z1860,Z2770,Z3902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4002,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u123 (R u107 Z2216 107) 123),(R Z3234 u59 59)⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,(R (R (R Z1423 u91 91) u96 96) u124 124),Z2368,Z3508⟩,⟨Z739,Z1553,(R Z2593 u122 122),Z3778⟩,⟨Z975,(R Z1901 u69 69),(R u120 Z2792 120),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3927 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,Z991,(R u6 Z1923 6),Z2804⟩,⟨⟨(R u71 Z313 71),(R Z4009 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u44 Z2237 44),Z3267⟩,⟨⟨(R Z577 u108 108),(R Z4089 u127 127),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1436,Z2377,Z3522⟩,⟨(R u32 Z758 32),(R (R Z1586 u91 91) u127 127),(R Z2615 u59 59),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,(R u7 Z1971 7),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z379 1),(R Z4029 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),Z2294,Z3323⟩,⟨⟨Z622,Z4121,Z622,Z622⟩,Z1481,(R u107 Z2419 107),Z3577⟩,⟨(R u65 Z821 65),Z1693,(R u120 Z2686 120),Z3841⟩⟩,⟨⟨⟨Z162,(R Z3967 u115 115),Z162,Z162⟩,Z1079,Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z448,(R Z4048 u91 91),Z448,Z448⟩,Z1336,Z2330,Z3384⟩,⟨⟨(R u70 Z664 70),Z4148,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R Z2487 u108 108),Z3656⟩,⟨Z878,Z1746,(R (R Z2747 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3986 u91 91),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u44 Z2128 44),Z3198⟩,⟨⟨(R u107 Z504 107),(R Z4069 u91 91),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1385,Z2356,Z3446⟩,⟨(R u7 Z704 7),(R u32 Z1539 32),(R Z2565 u58 58),Z3749⟩,⟨Z919,(R Z1874 u5 5),(R u120 Z2780 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3933 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R u70 Z1935 70),Z2819⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4013 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1186 u56 56),(R u44 Z2241 44),(R u32 Z3274 32)⟩,⟨⟨Z583,(R Z4106 u100 100),Z583,Z583⟩,Z1452,Z2382,Z3547⟩,⟨(R Z789 u96 96),(R u32 Z1610 32),(R Z2620 u59 59),Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3950 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1978 7),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z399 65),(R Z4033 u91 91),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1274,Z2301,Z3333⟩,⟨⟨(R Z631 u69 69),(R Z4134 u115 115),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1486,(R u44 Z2436 44),Z3593⟩,⟨Z845,Z1705,Z2704,Z3860⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3973 u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u120 Z2051 120),(R u57 Z3111 57)⟩,⟨⟨Z454,Z4054,Z454,Z454⟩,(R Z1347 u59 59),Z2334,Z3390⟩,⟨⟨(R u70 Z674 70),(R Z4153 u115 115),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R u57 Z2497 57),Z3668⟩,⟨Z886,Z1758,(R (R Z2752 u113 113) u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3992 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z2161,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z527,(R (R Z4074 u91 91) u124 124),Z527,Z527⟩,Z1390,Z2360,Z3472⟩,⟨(R u71 Z721 71),(R u32 Z1544 32),Z2580,Z3757⟩,⟨(R (R Z949 u91 91) u115 115),Z1883,Z2784,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3937 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1210 u96 96),Z2277,(R u32 Z3283 32)⟩,⟨⟨(R Z601 u5 5),(R Z4111 u100 100),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,Z2396,Z3563⟩,⟨(R u1 Z798 1),Z1640,Z2651,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3956 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),(R u71 Z1994 71),(R u120 Z2907 120)⟩,⟨⟨Z424,Z4039,Z424,Z424⟩,(R Z1294 u58 58),Z2311,Z3352⟩,⟨⟨(R u6 Z642 6),(R Z4139 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1491,Z2463,Z3615⟩,⟨Z858,Z1725,Z2713,Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3977 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨⟨Z463,Z4058,Z463,Z463⟩,Z1377,Z2339,Z3417⟩,⟨⟨Z682,(R Z4159 u124 124),Z682,Z682⟩,(R Z1529 u96 96),(R u57 Z2505 57),Z3701⟩,⟨Z898,(R u44 Z1804 44),Z2760,Z3897⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3999,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨⟨(R u44 Z540 44),Z4079,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1394 32),Z2365,Z3495⟩,⟨(R u71 Z729 71),Z1549,(R (R Z2589 u113 113) u122 122),Z3771⟩,⟨Z958,Z1892,Z2788,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1952,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u1 Z370 1),Z4024,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2283,Z3318⟩,⟨⟨Z613,Z4116,Z613,Z613⟩,(R (R Z1477 u89 89) u125 125),Z2410,Z3570⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),Z2661,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),(R u71 Z2004 71),(R u120 Z2911 120)⟩,⟨⟨Z437,Z4043,Z437,Z437⟩,(R (R Z1318 u89 89) u122 122),(R Z2326 u125 125),Z3376⟩,⟨⟨(R u6 Z650 6),(R Z4144 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1496 32),(R Z2483 u108 108),Z3623⟩,⟨Z868,(R Z1742 u100 100),Z2726,Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z2117,Z3158⟩,⟨⟨Z474,(R Z4063 u91 91),Z474,Z474⟩,(R u32 Z1381 32),Z2346,Z3427⟩,⟨⟨(R u7 Z694 7),(R (R Z4166 u124 124) u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2548,Z3735⟩,⟨Z905,Z1863,Z2771,Z3903⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4003 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z3236 u59 59)⟩,⟨⟨Z565,(R Z4084 u115 115),Z565,Z565⟩,(R (R (R Z1424 u91 91) u96 96) u124 124),Z2369,Z3512⟩,⟨(R u32 Z745 32),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2598,Z3780⟩,⟨Z976,Z1905,(R u120 Z2793 120),Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446607 ok2446607)
