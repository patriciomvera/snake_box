import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214517814) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783085) (lf 14295916691) (lf 1024059)) (node (node (lf 10403111059) (lf 15705358438) (lf 10403111059) (lf 10403111059)) (lf 66524279119913) (lf 17114587295) (lf 3309863)) (node (lf 1302559) (lf 9298023808194401697964) (lf 66527500754985) (lf 1106053)) (node (lf 127005875364007) (lf 55531042054213) (lf 69826572574823) (lf 12080021521))) (node (node (node (lf 1220741) (lf 138550948364346) (lf 1220741) (lf 1220741)) (lf 12282388643) (lf 5839167513) (lf 140203773386943)) (node (lf 117110136316053) (lf 101716973658265) (lf 15369789635) (lf 3522871)) (node (lf 1318945) (lf 106115691372719) (lf 132506789404841) (lf 15301910628)) (node (lf 6789194545579406164104) (lf 126457663250566) (lf 140203773485263) (lf 1916945))) (node (node (node (lf 630801) (lf 1917000) (lf 630801) (lf 630801)) (lf 846777897163571364) (lf 120410684874907) (lf 17249050873)) (node (lf 1253401) (lf 103916399583387) (lf 130307766132933) (lf 3375461)) (node (lf 12013887651) (lf 9371806279240076607646) (lf 1071986469458690250) (lf 12080701492)) (node (lf 4094009381) (lf 14027432139) (lf 13577312605488242360368) (lf 15704719384))) (node (node (node (lf 1433759) (lf 15435874390) (lf 1433759) (lf 1433759)) (lf 855784546461073558) (lf 139103053766861) (lf 3482023)) (node (lf 981871590655615122) (lf 106115557187765) (lf 131407277777063) (lf 3375481)) (node (lf 8412490009117514285188) (lf 9445602264933595545776) (lf 139104127639757) (lf 15301927012)) (node (lf 7449468967) (lf 14027448523) (lf 9445818464106941382832) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 1744981) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 16108044400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279021593) (lf 14967087265) (lf 3457321)) (node (lf 6375596055) (lf 1564735) (lf 62129454227497) (lf 11275378728)) (node (lf 8486322024707362447494) (lf 125908377182403) (lf 69826572574767) (lf 12482723857))) (node (node (node (lf 188423) (lf 12885606464) (lf 188423) (lf 188423)) (lf 6863008549520194945170) (lf 8120868937) (lf 1153061708313116862)) (node (lf 7822230218758660702340) (lf 136902151184553) (lf 15504007331) (lf 3375425)) (node (lf 10805813401) (lf 105015911309487) (lf 136904835899561) (lf 1917061)) (node (lf 102815948431523) (lf 113813212455107) (lf 9372026984762366017742) (lf 16912449553))) (node (node (node (lf 1679493) (lf 17046683720) (lf 1679493) (lf 1679493)) (lf 846777897163456660) (lf 990912328639266970) (lf 17249050817)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 1062977070778040516) (lf 3539301)) (node (lf 55528894308389) (lf 11806208975238779568176) (lf 1071985919098699946) (lf 12483354682)) (node (lf 12684992683) (lf 14027432133) (lf 132507192107217) (lf 98967321215016))) (node (node (node (lf 139273) (lf 16912449622) (lf 139273) (lf 139273)) (lf 31339772813337) (lf 14832803997) (lf 3195149)) (node (lf 4093878293) (lf 103916399665325) (lf 1044962122311188646) (lf 3473785)) (node (lf 30239321546787) (lf 13356277955) (lf 132507057823917) (lf 1917063)) (node (lf 12819243183) (lf 14966972619) (lf 1728691) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (lf 8855234388183685070992) (lf 120960574963908) (lf 140754468831452)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719513) (lf 140752388325584) (lf 3391797)) (node (lf 14966595743) (lf 35738356211743) (lf 66528037642313) (lf 12483338298)) (node (lf 89464347826477860678582308) (lf 1026937276495052932) (lf 132507192090799) (lf 14227767313))) (node (node (node (lf 1237127) (lf 136352327729216) (lf 1237127) (lf 1237127)) (lf 1387139475112755220) (lf 122610379350227) (lf 17249067261)) (node (lf 30238650327059) (lf 9150449853405433594024) (lf 1876069) (lf 3522881)) (node (lf 2617548835) (lf 140200551866527) (lf 1080992019110461608) (lf 17046683653)) (node (lf 129205167055019) (lf 120410416439491) (lf 9372026984762097385646) (lf 92369177608216))) (node (node (node (lf 918828892453732484) (lf 126458065109076) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396146674501730326) (lf 68725718556701) (lf 9482770506747171700928)) (node (lf 828750302635262088) (lf 846779546229620890) (lf 1062977070777794724) (lf 3457383)) (node (lf 125905424130211) (lf 141300197744829) (lf 62129722662957) (lf 1105992)) (node (lf 15906250925) (lf 15906480325) (lf 141303419347177) (lf 11274879016))) (node (node (node (lf 1187977) (lf 138553095848026) (lf 1187977) (lf 1187977)) (lf 66524816023607) (lf 139103053717661) (lf 3260687)) (node (lf 14832345243) (lf 139100906021021) (lf 62129454243941) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 13624729795) (lf 139104127590573) (lf 16644104312)) (node (lf 16040452267) (lf 16040845519) (lf 141303956185273) (lf 15704948788)))) (node (node (node (node (lf 172037) (lf 126456320278586) (lf 172037) (lf 172037)) (lf 12550840499) (lf 120960574849172) (lf 2089087)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297241) (lf 140752388227232) (lf 3359031)) (node (lf 12819095703) (lf 106115691405495) (lf 132506789404901) (lf 704517)) (node (lf 89464347826477860678565896) (lf 56630151012419) (lf 140203907735727) (lf 14630469649))) (node (node (node (lf 684626317392527492) (lf 704584) (lf 684626317392527492) (lf 684626317392527492)) (lf 103915996995733) (lf 121510733373595) (lf 17249067249)) (node (lf 100615985504407) (lf 105016045559979) (lf 13134568226422339960868) (lf 3473751)) (node (lf 15235063971) (lf 9371810785588751548590) (lf 131407546245323) (lf 10201653272)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 62129856913457) (lf 10201137176))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552530086) (lf 14832853149) (lf 3219847)) (node (lf 120407194820755) (lf 68723839311931) (lf 1612345848116068390) (lf 3375473)) (node (lf 125905692598437) (lf 106115557171361) (lf 132507057873069) (lf 1106006)) (node (lf 8707709976289488486564) (lf 5436465223) (lf 132506789224625) (lf 126455112319016))) (node (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 35737953542185) (lf 14967070927) (lf 3178785)) (node (lf 12684861589) (lf 139101174472861) (lf 66528037642343) (lf 3408255)) (node (lf 100617059377319) (lf 1613893) (lf 9298240007368015970476) (lf 17046757502)) (node (lf 8781505959783715651750) (lf 16174948557) (lf 16712007864) (lf 102266795671606))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 14698569923) (lf 1040475)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 35737953443865) (lf 140202699612367) (lf 3375401)) (node (lf 2214846487) (lf 9298023808194401697948) (lf 57731273269289) (lf 1089553)) (node (lf 6715398561535624495238) (lf 55531042086981) (lf 62129856897103) (lf 12080783412))) (node (node (node (lf 1351813) (lf 139650460008506) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 8120885321) (lf 140754603065566)) (node (lf 117110136348821) (lf 136901614280873) (lf 15369789603) (lf 3359035)) (node (lf 10625473221738958618640) (lf 106115691372703) (lf 136904835915945) (lf 15435874309)) (node (lf 8560118009301034123428) (lf 40136939708425) (lf 140203773485231) (lf 16107044881))) (node (node (node (lf 9887797121271134814212) (lf 16107044936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 846777897163571348) (lf 999920078253867210) (lf 141304224751809)) (node (lf 2214797335) (lf 105015911276715) (lf 130307766132901) (lf 3391845)) (node (lf 8338730055520019054755) (lf 1581121) (lf 1071986469458690218) (lf 12214255623)) (node (lf 7315365933) (lf 13758980293) (lf 13577312604388730732592) (lf 136349643374616))) (node (node (node (lf 1695903) (lf 1917014) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 139103053766813) (lf 3547567)) (node (lf 1286173) (lf 106115557187757) (lf 128108608413863) (lf 3408249)) (node (lf 8412526037914533249156) (lf 9445602264933595545760) (lf 139104127639725) (lf 15435874311)) (node (lf 7449600047) (lf 14966989007) (lf 9445818463007429755056) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 106114751766697) (lf 121510330785989) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 16644915320) (lf 1220629) (lf 1220629)) (lf 106115288719541) (lf 17248805073) (lf 3522857)) (node (lf 10805829787) (lf 35738356244535) (lf 66527500738633) (lf 12080685108)) (node (lf 1384489) (lf 125908377247941) (lf 132507192090855) (lf 12885426193))) (node (node (node (lf 319495) (lf 125357211287616) (lf 319495) (lf 319495)) (lf 1482805) (lf 5704851481) (lf 140203706269886)) (node (lf 7822230220957683957892) (lf 136902151184537) (lf 15772442819) (lf 3408193)) (node (lf 12953329821) (lf 105015911309471) (lf 136905372803241) (lf 16107217008)) (node (lf 129205167038635) (lf 120410416455883) (lf 9372026984762366017710) (lf 16912621692))) (node (node (node (lf 1417373) (lf 14227783764) (lf 1417373) (lf 1417373)) (lf 1499191) (lf 999919527894007962) (lf 17249018097)) (node (lf 720660063086346376) (lf 855787295844221098) (lf 1062977070778040484) (lf 3359079)) (node (lf 55528894341157) (lf 11806208975238779568160) (lf 1941613) (lf 12885426183)) (node (lf 15906218155) (lf 14832771277) (lf 141303419363561) (lf 100066832859176))) (node (node (node (lf 270353) (lf 17046683734) (lf 270353) (lf 270353)) (lf 66524279136309) (lf 16980353229) (lf 3293453)) (node (lf 10805813403) (lf 103916399665309) (lf 1071984270166769830) (lf 3539321)) (node (lf 30239724216359) (lf 13624713411) (lf 139104396091597) (lf 16107044871)) (node (lf 16040468655) (lf 16040714443) (lf 15168323762) (lf 12080185396)))) (node (node (node (node (lf 1597603) (lf 12482953274) (lf 1597603) (lf 1597603)) (lf 8855301943827497320592) (lf 120960574963860) (lf 140754468831420)) (node (node (lf 83418980732527781374738436) (lf 138554572243056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136902151184567) (lf 122060556337312) (lf 3424565)) (node (lf 10671579287) (lf 69823350956087) (lf 66528037642281) (lf 12885991488)) (node (lf 89464347790445215167578120) (lf 8412670172895966150788) (lf 140203907735783) (lf 14228267092))) (node (node (node (lf 1368199) (lf 138551351017536) (lf 1368199) (lf 1368199)) (lf 11363464596172608667668) (lf 122610379350219) (lf 141304358969585)) (node (lf 47832446984211) (lf 1531963) (lf 1603340847951945796) (lf 3547567)) (node (lf 11208532131) (lf 140200551833775) (lf 1117020816129425576) (lf 17046741118)) (node (lf 129205167022243) (lf 129206509461699) (lf 9372022478413690945710) (lf 98966247473176))) (node (node (node (lf 253969) (lf 15705210964) (lf 253969) (lf 253969)) (lf 105015777091763) (lf 14832853205) (lf 3162371)) (node (lf 120407194837147) (lf 855786745484361882) (lf 1892455) (lf 3506535)) (node (lf 125905692565667) (lf 106115691389089) (lf 132507057873125) (lf 14227767303)) (node (lf 12684992677) (lf 15906611405) (lf 132507057856721) (lf 116559507521576))) (node (node (node (lf 1319057) (lf 139652607492186) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 1826911) (lf 3293455)) (node (lf 10805813397) (lf 106115557138589) (lf 66527500755045) (lf 3416479)) (node (lf 96218610196643) (lf 15235342531) (lf 9298240007368016167116) (lf 16912449543)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 17181909224) (lf 136351522422836)))) (node (node (node (node (lf 303109) (lf 15704997946) (lf 303109) (lf 303109)) (lf 12148170915) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 140752254009504) (lf 3408183)) (node (lf 14966579351) (lf 106115691405487) (lf 136904835916005) (lf 1089622)) (node (lf 101716168335525) (lf 127007486173379) (lf 140203773485287) (lf 14630920282))) (node (node (node (lf 756683911430455428) (lf 14630469704) (lf 756683911430455428) (lf 756683911430455428)) (lf 103916265447589) (lf 122610245066955) (lf 141304358904001)) (node (lf 711652314142883974) (lf 105016045559963) (lf 130307766132963) (lf 3490135)) (node (lf 11476983971) (lf 9371810785588751548574) (lf 130307900137643) (lf 11274616839)) (node (lf 1417261) (lf 1053955576194228418) (lf 13577312605488510992464) (lf 116558433779736))) (node (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 855785096552530070) (lf 121510733455565) (lf 3293443)) (node (lf 120409073901723) (lf 35738221977629) (lf 13208364209916567142438) (lf 3441009)) (node (lf 125906229469349) (lf 141300197728441) (lf 139104127639781) (lf 14630469639)) (node (lf 3288719399) (lf 6376005711) (lf 9445818464107210014928) (lf 15704850472))) (node (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 17114587355) (lf 3211553)) (node (lf 14832345237) (lf 139100905971885) (lf 62129454243913) (lf 3441023)) (node (lf 100617059360931) (lf 55530236715075) (lf 9298226494919463764140) (lf 10200743953)) (node (lf 62126769446959) (lf 1080978823360118928) (lf 140754200363192) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 15704965174) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 14698569875) (lf 1040443)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 66524816023593) (lf 140202699612319) (lf 3408169)) (node (lf 4228128799) (lf 9298023808194401632412) (lf 66528037642341) (lf 1187973)) (node (lf 8486285992611741450374) (lf 117111747289283) (lf 62129856897071) (lf 12214255633))) (node (node (node (lf 1613957) (lf 12885491776) (lf 1613957) (lf 1613957)) (lf 12550824099) (lf 5839069209) (lf 140754603065534)) (node (lf 6641530511650192507012) (lf 136901614280857) (lf 15772475619) (lf 3178813)) (node (lf 10805829785) (lf 140200686117039) (lf 136905372803301) (lf 15436128358)) (node (lf 1342097980676988962) (lf 4899512329) (lf 140203773452495) (lf 16643981329))) (node (node (node (lf 1286277) (lf 16643981384) (lf 1286277) (lf 1286277)) (lf 828761849185206420) (lf 999920078253867162) (lf 17249050865)) (node (lf 84626873552489231146975240) (lf 105015911276699) (lf 128108474179749) (lf 3424613)) (node (lf 1351717) (lf 35738356260913) (lf 1071986469458493610) (lf 12214919222)) (node (lf 11879686315) (lf 14832738507) (lf 132507192107241) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 16107044950) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 14832804045) (lf 3383707)) (node (lf 2214830107) (lf 106115557187741) (lf 1071984270166999238) (lf 3424633)) (node (lf 8412526040113757855876) (lf 9445602264933595480224) (lf 139104396091621) (lf 15436144742)) (node (lf 11879702699) (lf 16040730831) (lf 1859795) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 105565599039546) (lf 1597575) (lf 1597575)) (lf 132504104607917) (lf 121510330785941) (lf 141304224653533)) (node (node (lf 46732801122323) (lf 16913350780) (lf 46732801122323) (lf 46732801122323)) (lf 101717107974297) (lf 17248805025) (lf 3309867)) (node (lf 10805829783) (lf 69823350956091) (lf 66527500738601) (lf 12214902838)) (node (lf 26940786663461) (lf 954875284410613892) (lf 140203907735787) (lf 589841))) (node (node (node (lf 581639) (lf 126456722931776) (lf 581639) (lf 581639)) (lf 1387141674337476644) (lf 8120770585) (lf 141304359002361)) (node (lf 1237015) (lf 136901614182553) (lf 15772442787) (lf 3440961)) (node (lf 12953329817) (lf 140200551866551) (lf 1117024664621465828) (lf 16644087928)) (node (lf 102816082649251) (lf 120410282221763) (lf 8855513644349823500462) (lf 17046683665))) (node (node (node (lf 1679517) (lf 119860995244116) (lf 1679517) (lf 1679517)) (lf 1396149973103861798) (lf 1810525) (lf 141303956250817)) (node (lf 828746454143238280) (lf 855787295844221082) (lf 1044961022799544484) (lf 3408231)) (node (lf 95119098552483) (lf 11806208975238511067168) (lf 68727060930661) (lf 12886007872)) (node (lf 11879686309) (lf 15906513101) (lf 132507192074449) (lf 102265856147496))) (node (node (node (lf 401425) (lf 15705260122) (lf 401425) (lf 401425)) (lf 35737953558569) (lf 16980353181) (lf 3162383)) (node (lf 10537361557) (lf 139100906021045) (lf 1071983720075411622) (lf 3187075)) (node (lf 56628003282983) (lf 14161584323) (lf 139104396091565) (lf 16107233392)) (node (lf 11745452199) (lf 14966972615) (lf 2039929) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 119859250413626) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497287824) (lf 117112082825364) (lf 140754468700348)) (node (node (lf 99516071190675) (lf 139654083887216) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 140752388325536) (lf 3473717)) (node (lf 12819095707) (lf 69823216705591) (lf 62129453998121) (lf 1089608)) (node (lf 89464347826474012186542088) (lf 1026937276964839556) (lf 132507192058031) (lf 704529))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 103916265447603) (lf 122610379350171) (lf 17249067257)) (node (lf 47832447049751) (lf 11584834534455803985946) (lf 1603340847951945764) (lf 3424585)) (node (lf 11476967587) (lf 140200551833759) (lf 1117024664621465768) (lf 1187975)) (node (lf 837765199746654370) (lf 129207314800843) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (lf 101717107957927) (lf 14832853197) (lf 3187075)) (node (lf 120407060603027) (lf 1548349) (lf 1612349146718330950) (lf 3539303)) (node (lf 125906229436579) (lf 141300197744825) (lf 139104396091627) (lf 14228185172)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 132507057660081) (lf 11274993704))) (node (node (node (lf 1450129) (lf 126459138850916) (lf 1450129) (lf 1450129)) (lf 66524279136297) (lf 69825364451415) (lf 3195157)) (node (lf 12684894365) (lf 139101174472885) (lf 57731273498697) (lf 3359103)) (node (lf 100616656707747) (lf 14161633475) (lf 9298240007368016167084) (lf 16912539772)) (node (lf 16040452263) (lf 132505178595533) (lf 140754200363192) (lf 138550545711156)))) (node (node (node (node (lf 565253) (lf 131953878499386) (lf 565253) (lf 565253)) (lf 12148170899) (lf 5839167561) (lf 141304358887647)) (node (lf 99516339658901) (lf 106115288703129) (lf 15504023779) (lf 3424567)) (node (lf 14966841503) (lf 106115691405471) (lf 128108608659625) (lf 14630821978)) (node (lf 128104447402149) (lf 113263053914246) (lf 131407411994831) (lf 15301640209))) (node (node (node (lf 237585) (lf 15301640264) (lf 237585) (lf 237585)) (lf 103916265447573) (lf 122610245066907) (lf 17249067201)) (node (lf 819738705199775878) (lf 103916399648939) (lf 128108474425541) (lf 3318163)) (node (lf 12013854883) (lf 9371810785588751483038) (lf 131407411962059) (lf 11275395112)) (node (lf 3288703013) (lf 1679437) (lf 13577312605488510992432) (lf 10201251864))) (node (node (node (lf 1433735) (lf 14630469718) (lf 1433735) (lf 1433735)) (lf 828762948696850582) (lf 139103053766869) (lf 3416479)) (node (lf 120409073868947) (lf 68723839311925) (lf 1612349146650951718) (lf 3457393)) (node (lf 125906229502117) (lf 141300197728417) (lf 130307900350669) (lf 14630838362)) (node (lf 7449485359) (lf 7449731143) (lf 9445818464107210014896) (lf 131952670539816))) (node (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 14967070879) (lf 3277089)) (node (lf 14832607389) (lf 139100905971869) (lf 62129454243881) (lf 3539327)) (node (lf 127005338427555) (lf 55530505150531) (lf 9298240007367613317292) (lf 10201735192)) (node (lf 62126769446957) (lf 14698586323) (lf 1040509) (lf 12214403126))))) (node (node (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (lf 132503030849705) (lf 981901281160872082) (lf 745531)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 66524816023577) (lf 17248805085) (lf 3424553)) (node (lf 4228112407) (lf 9298023808193998979228) (lf 62129454227529) (lf 10201636888)) (node (lf 8486322021408760414342) (lf 125907840311491) (lf 69826572574799) (lf 12215001142))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 12550824083) (lf 8120885273) (lf 140754602934462)) (node (lf 7822122132367603810436) (lf 106115288604825) (lf 15504007363) (lf 3309885)) (node (lf 12953329823) (lf 140200686117023) (lf 132506789388457) (lf 1916933)) (node (lf 129204361732267) (lf 99135754491495030974873608) (lf 140203773452463) (lf 16644186232))) (node (node (node (lf 1417349) (lf 16912449608) (lf 1417349) (lf 1417349)) (lf 846776247694688404) (lf 999920078253801626) (lf 141304224686273)) (node (lf 101715631349909) (lf 105015911211163) (lf 130307497435301) (lf 3457381)) (node (lf 55528894275619) (lf 96716463925156082222497824) (lf 1062978719843958954) (lf 12482723847)) (node (lf 11611234469) (lf 15906480331) (lf 141303419363565) (lf 139648178307096))) (node (node (node (lf 927837191354318982) (lf 16643981398) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813353) (lf 16980353237) (lf 3178765)) (node (lf 2214830101) (lf 139101174472891) (lf 1071984270166999206) (lf 3449251)) (node (lf 1368103) (lf 9445602264933327044768) (lf 132507057823949) (lf 1916935)) (node (lf 11879702695) (lf 13893198023) (lf 1859763) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 12482838586) (lf 1335443) (lf 1335443)) (lf 7084346957107568115856) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 17047568510) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297269) (lf 17248788641) (lf 3375413)) (node (lf 12819112095) (lf 35738356211759) (lf 57731139051561) (lf 12482723845)) (node (lf 89462576903014139050622984) (lf 1026932878448541828) (lf 132507192090831) (lf 1187912))) (node (node (node (lf 1122439) (lf 15705047104) (lf 1122439) (lf 1122439)) (lf 1387141674337476628) (lf 1794139) (lf 141304359002353)) (node (lf 47832447000599) (lf 7084382990303170461848) (lf 8634112179769926238370) (lf 3473729)) (node (lf 7084274890716363292816) (lf 140200551866543) (lf 9150666052579048063144) (lf 16912523388)) (node (lf 129204361715875) (lf 129207314784459) (lf 9372026984762365821102) (lf 17046839422))) (node (node (node (lf 1679533) (lf 125358553464916) (lf 1679533) (lf 1679533)) (lf 1396149973103861782) (lf 68725718556749) (lf 17249018049)) (node (lf 828750302635278472) (lf 855787295844155546) (lf 1062975421309026468) (lf 3424615)) (node (lf 99517145063587) (lf 11806208974138999439392) (lf 62129722662989) (lf 589831)) (node (lf 12685025453) (lf 14832738501) (lf 132507192074417) (lf 105564391079976))) (node (node (node (lf 663569) (lf 136354072559706) (lf 663569) (lf 663569)) (lf 35737953558553) (lf 139103053717709) (lf 3211535)) (node (lf 12684861595) (lf 139100906021037) (lf 1908841) (lf 3219847)) (node (lf 56628540153895) (lf 15235326147) (lf 139104127590605) (lf 16643981319)) (node (lf 12819226795) (lf 16040714439) (lf 206716307046456) (lf 12080300084)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (lf 12282405043) (lf 990909030104334484) (lf 139104060407996)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297257) (lf 1153043565163184288) (lf 3522869)) (node (lf 14966579355) (lf 69823216672815) (lf 66527500509225) (lf 14228168788)) (node (lf 89464347826477860678582280) (lf 56630687899719) (lf 140203907735759) (lf 1187926))) (node (node (node (lf 40134926082057) (lf 14227767368) (lf 40134926082057) (lf 40134926082057)) (lf 101716973740197) (lf 121510733439131) (lf 141304358969537)) (node (lf 100615582834835) (lf 105016045559987) (lf 1603338648727093284) (lf 3359063)) (node (lf 12013838499) (lf 7084410014100092207262) (lf 1117024664621449384) (lf 10200743943)) (node (lf 1053937981860438178) (lf 129207314768067) (lf 62129856946225) (lf 105563317338136))) (node (node (node (lf 647185) (lf 136353669906516) (lf 647185) (lf 647185)) (lf 105015642841255) (lf 16980353243) (lf 3195139)) (node (lf 120409073885339) (lf 35738222026805) (lf 1612349146718330918) (lf 3285391)) (node (lf 99517413531813) (lf 106115691323553) (lf 132507057873101) (lf 704519)) (node (lf 15906349229) (lf 1695823) (lf 141303419314385) (lf 125355600674856))) (node (node (node (lf 1712273) (lf 15705342052) (lf 1712273) (lf 1712273)) (lf 66524279136281) (lf 69825364418639) (lf 3424537)) (node (lf 14832378013) (lf 139101174472877) (lf 57731273498665) (lf 3383707)) (node (lf 127004935774371) (lf 8338874188302428700867) (lf 8855504637150434525356) (lf 17046683655)) (node (lf 16040583343) (lf 16174948559) (lf 17181909176) (lf 139650057355316)))) (node (node (node (node (lf 1122437) (lf 136351925076026) (lf 1122437) (lf 1122437)) (lf 12550856883) (lf 8120885333) (lf 141304358887615)) (node (lf 117108525703317) (lf 136902151184565) (lf 15772459235) (lf 3473719)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 136905372803303) (lf 15301640197)) (node (lf 128105521160357) (lf 126457193447558) (lf 131407411994799) (lf 15435874321))) (node (node (node (lf 368657) (lf 15435874376) (lf 368657) (lf 368657)) (lf 103915996881045) (lf 122610245001371) (lf 141304224751857)) (node (lf 819742003734659206) (lf 103916399648923) (lf 130307497681093) (lf 3514795)) (node (lf 15235080355) (lf 9371810785588483047582) (lf 129207851638955) (lf 12080021511)) (node (lf 4094042157) (lf 5436448837) (lf 111225344864161882050265136) (lf 119856968712216))) (node (node (node (lf 1695879) (lf 15301640278) (lf 1695879) (lf 1695879)) (lf 855785096552431766) (lf 121510733455517) (lf 3449251)) (node (lf 837756402579759250) (lf 95509714830349899919622172) (lf 131407277777095) (lf 3482023)) (node (lf 6641602578041397330052) (lf 106115288670369) (lf 130307900350637) (lf 15301640199)) (node (lf 4228243495) (lf 7449862223) (lf 9445818464107209818288) (lf 136350717116456))) (node (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 31339638497305) (lf 17114587343) (lf 3211559)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 66527500755017) (lf 1089543)) (node (lf 127005875298467) (lf 55531042021443) (lf 1957999) (lf 11274616849)) (node (lf 62126769446953) (lf 14295916739) (lf 1024091) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea108c07707f5029601080a48153008405440a78042029a055c021015501d603a8210841f01d4107421580ea0852097c073025d00e6017803891e300d447840bb806202ea05ec031017906260198188830700cc0c140bf806202fa1c6c0250719084e03a821282cb008c0b241878066061a0c2c03303090e4e0128392871f00941c74395804a0e520b0c02302c1058e011816282bf008c0af49ad878626b2181c0250605279e02783068db3193436c49e58aaa184a2f1c5dd07ca178a4f1c3b5094a16742a049e18a4617e24efc5fd10b11b9e29485f88d271b9c34949dd81d60d8a4edc117059927662ab855900a1275e458861293ab06ac165466d8cda0162335c1cb036d078e0f181e10499010e02186bd0cd5274e2f482cc93a317741e685e08caf195c0004947928e0b2a4e7c2e70c25273609e813b0595272e0e382ca939306cc165415b84320b2a093c15b1291047e09380db023d1b6629585f48d971b6436549c79096108c41b457585a60b2c07788c08ae7152c2e145678ad2159a257c573009e15d2043c087095d27162848986938705fc13049c1809a012c2bb49bf87fa117430a89710677110c0eb80ef11ca014219cc33b00c20ce2330c66109b5262610f85eb05960b441958988937b07c40db49bb88e211bc02849b988d611b402849b7809a013c17f4323864602e412d48f991f226d601284cc936709b4185824c936318cc49c493d806624f24d7c599065e18924cac021004a1052268c52509a1245e0a4891713291bb63b8806686eb11142238375077519b6376866c922f245c11649ad86d60eea4a8c4d512a212ca4d5c02101f21b924d4c021004a105a4d3c32d04c1269631686228d8b1b9c36246778dce19da4d1c6370bed1ad632689388d671b9c35a46a18d661a8229fc53f05a5268604280de8593156c164499f842e17aa4bec21f0bd51b7e18482588dbb1b7c36e47a78c8212623cdc2190bd51e5e32085f28f27004406e897c859317a41db88bf0592112a3c7c78f0f4d1bde3c986f70f56114c2ff879a8f1f1e3c3cb46d187fa17aa330c6d10cc21a7c126478f88461e3a37bc4670f251b6637b86d8933b16c42a0499b84320b324ccc0a101a123de25688f68cdf022c3374997861216f42bf8624895f12bc2f54995829212d24c9c51b0b6126462a584b2931f023c118498d82de135a34ec6e70d391b3e37386ce91fb0524116891711f912be0078011095d262e0ff81968f271e4c3cb841d0f1d262604380e0930f07fc2de4985880a037a4c1c8dd096926060bf84ec92ff115c30a497d8776112a358c62f0c21198e33186b092f70a3c10b824092f302bc4bbc30b049d25d60b784d88caf1bbc32b46698cd20162333c2d70695195633380428ca719543294973811e08ba181c36b07860e4a180c30300960c024b8c3fd0889249e323896f123215ac493496f8c2a184c23886e492330be448c496d8b2a05f4273496b8c22184c236891892d323941dc4967879e0e324b2c3cf0725258e2778023004a1c54281850f12c31c94390895f893a13324aec2f90c291f664ae883f0a1e1f624aec4f509ee1f42462c4631189252e17a82428d2f1a5c4a585ee92b70a942fa495984c617e24abc58d11dd1ade37b86b692ab0a942fb495383fe06624a8c9010d81253e1cb84d4929b127c2f5494b8cc61baa4a4c21905c209024a3c5e70a85251614785f892870bb430b494181ba0b4a2b3c56700a11a2e331868a8d0f1b9c34346e58ad61b9249ac319126924fe2d28622927b07cc033493b8a4a17ca49cc51f0be524de14785f68de71a4435546a58d4a0b7a348c6f30d211b0e37986c28dcb15b402846a9916a1a0a34cc6990dee1aa232fc65f0dc924d610f825a9267165c1fb85de9263235426b492f87160142496c695032a1a26330868892570e1420849298ae20142493c46f0c211bc637986f0924b193c2f949238c6617ca488c9110d1124862bf84e6923b0ff448e491f876e112a48ec4530889246e331869692330bdc02849178d8e1a5248ac6e10deb1bdc37a49138dca1b9c36d49118dbe1ba2351c2930be9199633286a2921f0a4c2fb490d8a3617ca485c55b0c25242614f864d0be9236e46d8690920f085c147825c920b147c481c64b0be5240637b86ca91ff0f3c02848fd870212da47dc6350bed23961e288e491f3133426583d1071923c61f788f091ef06cc2a448f582ee148c27448f38b161522478c1f700cd23be319862291db0f1c0e5805091d706b416948e9878e1122473c26509e207fc0b7814909ae064436586f70d0523961e3861091c717a415f844491c3128c2f548df8b2e18bc31148dd8d86236e37986e291b3093426b88d78d3e235636f86d091a710042f548d181ba1112363c6610d8d233e057824e919b05bc12648cb858617aa32ec65d0d2208ba464c4a50bd5231e2c68624917700040a588ba918b118402848c385e222c2460c5430a92075c1e380508cdf0de420a46698cde196602186590cd1194e3298000917f12ac1db8546917b000445dc0430ca61bb433348b9849a22de37088b58dee1a62459c505096922c62b1856100a122be1da8483088522b610c82e1059922ae337805891530dbc1b58540914f13e42f748a58a0a17ba451c0a10829228613e87fa913f22743fd827d0fc9227613582710fd1) (ReplayFast.packedGroup 6 0x1afc47e8714808f011c0228219054a0c144e748bd87060dfc45e4ae78a961534267872095cb0fa42244ae38bd22652570c55f0aba014256fc2a515bb02841214adb809a012c2bd4ad985f60bf402848ff8c26184417d82fd11fd2b5e17782f1137601441e8861095ab26fc22e86150c220bbc17883d100a12b2e0e98aca959b2b344354ad381ae1122568c4250f8d2b3e21087c6959b1f1c2128848959703bc183465d8cba1a6a564c2cd03920b4a563c2d90ea9244e2dd89130bdd2b1608584929587266c16881ef0cd52b060a48a909547179455184b295231b1425a435988ce184430a81d7152201441e6849109360d64088c111025d2a4607a80f915212afe19682ca9177051c45d4a3f894a28fa55ec28f04b12aee14e8948957316943154ab7894e12a439a492f8826105407e892e956b130c26283d4941b179c5064ab38a1a17ba558c00b001a00c2557c12d01a12ab62c584e6955700840128418955310b42128866954f109c41c4aa58a961842551c37908212a863228610953f08342ef4a9d8c8a185246dc8db045d2a6e3e9841f0fa92a663278a24952f15342e14a958c9e243a549c517108525ce13d8972952319042338419093612541f183c904212a3e0eb82fe85f30ff4229841285ef0be423682f68b8301bc03685c0951b21042148852925315bc49446f7833205243ce40778042009438b8467083101ce03980770dee126a545c42310810bde17c89d705ee26e2544c4670c292a1e43488470846225a51ac2d7146929a61108a68950b1044541c36b15030f0c1c74a7f88ba104232dc65b012529f61e1844894f70e342674a798a3617e233ec67d088529de2a984c894eb133c3ac854694e7101451d4a71844229be25685ea94db0884470467d822e112232dc65b0cf929ae0c084ec94d305ec12c4a6781da01f40524a658ab6185a45cc50102de22e42f747838f060024006800b0e09298e27b84b694c3002c35f4a5f80161cf252ec49f099d296e1fe841294b30e242084a578c2a184c2b888c494ab127c2654a53827606d20f0c8350616202a0ccc06900da06620eec1dd03c20642528c4cf093e1ca24aec46312b9293e390855b0e510246048822e949b00340048032946f13342648133146d291e24e8553148d292e24f855f099d292624e8a478a32132a34bc6970459291607c84129487052425c433b8c2a184419d844492d70be4230846312d5281e1f489ac937f117430a861103ae0ff44d489bf148203e402888e5089201f45034a4187fa11742094a3f8b16139251ec55b111d28ee11185ea8f3f1e7c3b186688cdf1b0c34884b70cde08c251cc4cd099228de0ea815e946b07fc1a44a338ab628cc4dd8610946715c424f861303a6072426785430a8e0e241f58968946314942654a2f855617ea18ac315049d28b61f7839c9457127428d84e494530a642fb496b916225aa3aac1ff0ea9289e302860710e50be6308861505f222c2512c2ab0bed24c60b789309447218c2cd886094432884142827d0f9128863e782810fd1287e50f827505021f9250fc7c904d61f2a3b2c2d70ec920563028603102928760d38544943706cc2ba4a19822e038250bc38b099d28560f881f50285284e0be84ec942327642a04a0f80ca0fa4506c5490eba06d2505c601103528262ff886c861b0c3418a87fa940f045c06f49f393e622224dac023136928163f1888712ea202a501c02300420912500c5cb0ba215024ffc60113fb17f441149fb87fe12ac2f549f9823602ea4fbc11b017d27d625384e480e3090c124821b02c100ee038803a93e7153443b49f1882a03ec20848d3843a234a3b8c6f708b61dc24f7c5ff0c0220524f6c1c50a85245e1b58385122d1db6007821d0ed927ae11480310066097a4f4c04d01bd273e01180210491270e01a803309d9245e2a0875d0af91de62678759826a1d623bac5130bdd1dc6219845f0eba01423b6c09b0ed3091412181d302c11d9613c814904591d861db83768ebb15040e585488eb3071c0af4755861609b40b7824d0d331a641a4475189ee245a00ac72b00291d3638d87588e931c5c3aa47458e261d323a0c70d0e891cbe397875c8e7b1cb43a847398e661d2239ac7290e811c7638a873c8e0b1c2c39c47018e0e1cd2377c7250ddd1b5e39086d68d7f1c2435f46bd8e221af235dc71d0d75019e38280668ceb1c1433a402f803e00ba01dc01f007500e600f803880cf1c04033400d801a019a005c00b00cd00260048066802b1db400a47598eb200523aac75500291d363a680148e8b1d1400a475d8eea00523a8c77100291d263bc80148e831da400a473d8ea2005239cc74100291cd639c80148ddf1d9400a46d78ec2005235fc73d00291af63a480148d771d7400a46758e6a005202ec05d0029016e02d8014806b00d400a403380660052017c02f0029017e02f8014806300c400a40598d7a0162000c6bd0001196e36b865a8ce71bbc33a46718d7e1aea02cc67300b1196e33880588003196c00048fd8a1e23f2043c085010d1e4e202879292db08844e1432385220c8a479c4a912d9048e25288f2812701ac09140198032024a0b8c02b02e123d625488f492cf190c4e7429b853e2522093c29b024d2596012896687f700944b2439d806a0e721cfc035073d0e8601a83a0872300941c8403b805e)) (q (ReplayFast.packedGroup 6 0x77c0ed8348802f010c389870d01860c4c3998003000e001402286310c721cbc00a8007000a000c00b854d15ce1cd424f8720802f001c002800309761cf420380250dc61bc437488d5003e1c2c02380210046091c16a84f90dba1c34021871306261ccc188830f06121c0c37f80170c16019c226862b0e6a2aac2bf859b0e2e244c2de86ef08a2113c0fe84d50cb20f64455404581861c3402187130626011439944bb8e1a010c38983130e6618d402240c38186101e00f870b008e098c50140c3803e1c2c0218713008e008400380050006008c061869f0d3a1a8446a86ad0dd600943968245048e0a8c16a86bf069207fc39584070c96258c49c86ef09b2001c001800512721bbc38d83970e39009602380210046007c3858245000e001400185ef004a1c241508427884e1c02061c70d000e0014001824f01861ab432f84bb0e7a007c38580470042001c002800300460914290870705421afc2f780258a1a009439045218e1a001c0028003148512ee386824f003e1c2c0238021000e00140018023048a0a9457140c38e1a093c00f870b00861c4c02380210046091c16a80c2880f007c38580430e261c340238021000e00140018023048a091c15182d50d7e0d240b781ff0e4a241439541bd837a0d22185c52109cd0a9e0d882d2803f000c0038005003e1d32024c1f7067d007e15387070e1a001c0028003155e294415686bf0d261ccc31a86fd008a012438682a70e0e2abc003800314a20ab434987330dfa18d42f987110e2e010c3898265008e008400f847b13ee101c0658b0b0bd612243538611139e12ec298404580861c4c3868047008a001c002800306120c2c31386250d7a11fc240847b0e29019e0238045000e0014001847f090211ec50c80670d76181c39a86bd0f4f06c419782d2809318d42f984ef0092188c313857f03ee236439289390b4a019c10881250f4d1bf655786930e6618d4003800500061cbc30085ff0d7a1cd435d847b0c46189c2d085a30662019a349c007000a000c52782de831b0b7418982650df61bf4349869d0cc608b4126818d1611293e00380050006293c30186ba9617011c00380050006232439a4a4f955e190402187130e1a0c4c003800500060a9c3838a51055a1afc13284570d4e18442a58a4f049a05bc392890d12721c8457b8014949f190422b86110d4e1a6c348822d0292293a584c2dd06912abe3888717000e0014001841f0e7902d61328311016a093a048c2db0121199e132830b0ccd1c460038005000601de20480770e5e2aac229871094a3008400f8003019a03444afc10d017d1ca615689e08e2b286403381f105a51c462ff86ba855f17dc2f98529055d1a9e003800500060b5416e872f0c821852280c70108421d32021c0430e5a001c0028003155e1c04153c71b084a1c52021c711008e008401180430e160b8412341fb830613b2021c7110e1a07ec3998007000a000c153804305bf17f43974025804a008c277850112bd010e003800500061afc0218721149e00940118a5080870acc0038005000617f439782e70085070e1f384ec80870524286826b0bde1b8c3488231045a26d40748003000a001c39783430e06005c2a581c305be1a9c021854f0e56191c30942a7800e001400182a70e02001c0028003084f109c3a642a7854e1ca2582c3fd082d2abe15587288e231c440fd86050e651ca6010801f155d07ee58281fb0c7a1ca43124b078d4209420fdc325064e07ea582c7290c7a188a581c3530929258615588fa89f313bc01280230a0a13e44b0495f92be1c9257fc48508851ca63948aed864e18f424086268e531ca457648d982de2bfc46c4b01863e0b9c1654aff808e098c1338a030e1511de2c384770c35030e061834a95fb18c43114afb857a06d20fdc47f00cd078e0fd81e30b792be618f863d15e711ec3134ae7804a008c5734af18362150a571c701148702bc3a640c3824202b4010801f0186032c383499586260932023c007000a000c2f48047132926d628681491307260c2f748df88fe237a023c007000a000c02389a98e7a107c3a64995932a1d224bac2ad0bed08d631a89a8808f001c00280030e362b8c38b8af5000a000c00380470e0a2b8c38b8a43046a1cbc010801f00922bc415582990e260b744da85f3139e00544ba8121019627dc05f849900c608424e7c525139e1c824bac9b50be613bc38d8af105321c340028003000e011c38282350e5e0aac38982dd055a1afc52181ff069e1ab434986cf045a0524390851b0e2a1bbc1cb8974936b00140018007008e1c1411a872f15e20aac38982dd055a1afc14c870d1486179c31a864b0be21ccc00a89b506261c842a68af695e3000c010801f11f603440668733024a02fc10f86050e21011e11a8021003e2bc43838047054a2aba578cae30e2e108438d4a4384c6000c0028007046a1cbc47d89a98bfa1cca11ac6410bee1904579861505aa18442a585e913521c5c38d8007000a000c13182350e0a2bc439084210e0e0ab42f986bf09de052411686950d8e1c541c08a4295ef052428481ff15221ab41a44af588421c02579c007000a000c38e84670e2e107438d4af18bce001c02480230962293c53d47298b461ca2577c39d09d92bb603385a10e512bae18f86370c4d2ba62a68014939f001c00280030a56) (q (ReplayFast.packedGroup 6 0x1a9a34bc0730d2d00e6039803891e301cc478405180e60142349c0730d2519d603986748a0301cc28044bb85a20b2c08a84ba93b701cc2d58009001a002c01a84ea89e713cc259491b80e6117c22d80508ddb17a41ff8401048a053c01846c9814203d407b8add0bd2104a352c27d114d19ce03987710c26075412345c780e6003452f43dd80e6120c24286ec8797189438a8260868b125424c83cb04210ba603982e8849b075c0ea824880e3027414e8070846319cc33d421380e619d42a141bf8b8e084a083c073001a2982074c11d13b5005e133816f09ee052425b86c10d92240445a868b1236135c26c824d04a2005c0c8822d04620f7408381bf068a03a433686a49667179c27489f503ea060a232c07308ca11a40284b318626186a597cb29080a100c596c72f165717f439c4b299652226c439c5ff10e52ca62fe860310e1260e2828982836b151c2a081f103691af6039800b0012003435e4b278a822c9c2a24b2580e6230c59282fb0e052c9e25681ef03692c9603988c308da1c92461c0731186184238bc0730c861c5a591c16f0a06136236cc2a90db12c861f3837107712c7e03983af00a211640698444963b089c11287049637169c3154b1981e604ba58bc0d705a1195621187ea83c719540f1866c962b165c3114b1382320222588c21109212c3e1c08b0d872e13d44a84b0b878a0eea4bbc26512ed1f2e13282790f952c26225844301e2037a583c07300121cca57dc29715ef0b4c09d8184946b1d943798a3495cf0ccc5714ae58b42188a571c5a30c492b860fb85ac8cbb19744674abf80e6002c00680090e5d26d631a86228e2b07d42d5c0730e290e1e25583868b5301cc0768050875316a403285aa80ef09e457b401b803601da1c3c3a9070d245e14089b48f3f0dbc48b47238e461e7a507c3f1141d284e2548a1294a712b449c44278b36109a2c4c21f157d14860f68a52897f12fc2c44141828214822dec1350b792ade2528ab695b301cc0058009001a1bba3a2c073001600240068744861f02041874ad780e60024006800b0e1124f6039893c8e2b002c38a4ad585ce185255ec2dd04ca08b2558c31302de23024c7c2250bd524b601b892d131d24262928908955f14944914aab811e09a41174aa381420a841224a818626230252bc13d030524860b3892094a32c1c36a4161826a0582527c1b30a8529362c6863b063e1892098c13109691aa612886a9032908ce34882329487085c55e4a33850a2aca50dc5510ca91a8613684f702de135c36a86a1132928462aa8610922f0e2448b4a038b62150a4fcc2990bf127de19f813b05a527ae20185ea91a3101446849538a2a00dc141895287bf029c12343db87b60f7c2dd49d9876e110a4cbc9970691275e31886148f5f152c2db861705aa0d223d5c0dd05a11e3e46e8aa280e71e3c03986410c6a1eac2fe87ae939f0dbc1c949c381ba11224ddc36f071d16261b78238862f0c5c2c4861a93730ffc52c49a981a2033c03d80be92df028420943878aba0e1c2a083ef06ed25ae10c82170ff60b643fc415b85da056a4b1c8a9150124e60d98546925f091412080f9125d0ba617482eb00a124be0eb8050925308941138740924f0cbc2d1862a923306c416581f70a8523fe1e980fd00a123b610c8adc91b3231423687030dca0bbc30948c58c2a184417886e4918719d417e86148f0f0c9c31344b98f0e002c004800d0e81007600e801b09711df61fe8ae512e1020e04189f88e031df4005800d00121c02460c265049922ee2f4825904ba046405d4003800623fa458c00315a922ae0018ad68ee3000c56c473380062ac2396c00312511cae0018ae08e4b000c4eb4721800624ba1acc00306b10cee001833a8e37000c52b4717800625aa38ac00314991c4e0018a328e23000c50d405d80060172386c00314211c2e001877080b7000c02d4031800600c202fc00300bd00ce0018032806b000c01a47098006270a383c0031375159e00185668e07000c4dc4575800615d237fc00313b11bf6001896e8dcb000c37246f18006249a35dc00312311a9e00188c48d2f000c476405180060142349c003118119d600188b08a03000c461435b81fa03c4167423987a20e3a0eec2390bd20d6c20883d1071e077411c435b800608e433a860d0c1e11c4280423988ce184432086170c220d6c3a285c9002a08e439e465f87860ee2290c1c915f508e600185e90bce00cc01a84130472197c382869104fa1b8c45385210bdd197e16a808b04721c1413e822e86b7000c17a835106b60b9c4f5460b81de037a2e4c467154116f60e381b48a4313bc27486ee8a03275c39a44f981e60d9225dc0f101c111461358696884f1294276437f8e7a1d3417bc4230e3908d6121824705460582003c003000d07762ad873482db18c4308407787060dfc45d401782da077426b40078c920bda002c4270e79000e0038005000601dc4d480170469113e20e874c846b001c00280030bee190411a872e802f01dc00b8007000a000c14c850080ef001c002800300ee1d22226c52b1205101e252859f15e10dee2cd8624862318bc312430f822602ea109c5c9092d077e22b861083b70dec25b40c38c5e189a033c443008f0fc42a040458b42120c315404383d2084a012c62b0b96189a011c12f09310086211874c803f) (ReplayFast.packedGroup 6 0x2d9e2718b1916fe2d9c0054b7f823a04544b84b7d90922dee211886a96cf2d9c5b5c4ad16e12d9e0308b1907fa003c5b38b4a9633138c0098b6b1632128c2628b7b0016036c08e8447135a0ebc1c64b7b844a07cc5bcc1ad02852dde1978331001527ce4f9888c96d7138c5b54b7593fe2dce302882096e307dc0f7854296df1f8c44c87f705021f8c44388991172202a5b5c01307220e3425184c5009a0f0c5b58b6d823a04542234b6b801e002c49e80df03de11242f4814296d30cd4199800a96cf104c5acc0ed01bd138e5ac84e300c6003c3be80df01da296a5b2c4ed027a17aa5acc0131632128c2628b59075629ea5b0c8531116107c4314b5989c611e40318013001e2d5622388e181be01341c643518c2e0d44308478f8906111a271c22509c60ff4470847916aa138a30fc6390921138e23c861f0f1e004c1c683c909c6172c248478f88f2004c181878e8c3f08945ac83fd11c22d643be82bb0c2e187c5b083e916c7294c5adcb5b11192d865ac8b5587fa004c5aa8442802f21f43b987a9110a1f8440480170fe92d7e25485ea96b32c6423c8b5896bb06240a14b5b8bfa223a5acc4c50946187c1128013071a138c1e18a53088e0ea416384e102852d561d5838e8d4b11e422142a18482091c15080a68c3f08940328013065a120c352861f16aa128c262851b0a5217ac0c483fd02860e3416383c3088d2d56241822516320ff422185eb075626ea58cc01307211a9635283ab0e311a9622382bb0c2d187e11286a509461b4435284830c3e24fc009838d07922d54311461f8906187c271c4c509460894009838d07860f2422383f3058e0e7c27181428d4b120c00984ef0d4a1e3e22183fd07211a9618f8483044a018c1da83e106060ff417c85eb09262c6405084a911161fc444689f3105e220444488770f1e1a925abc2f100a12d560fb8b1f09261244087861f00160ea41da8a528043017c01085c696a7035c07c82d08e1b01441d7870c96a308642a185570dfe2c5e1748b16969f046408982d2832b052413c8194969b089c16949d98806276259ac00b166915b617d856d0c252d2e1fe877d135a11225a4c45d07fa1c6c308855b0e5a03bc07c877d089226b420b4b478bbe176c0f281c50a4e083a5a2c59b0c550a46148825e862316641884b43807206825a0c333066a00324f8c41513e20292243c48708212cfe23f8afc8617164c1854b3d801a1cd259bcb1f166d2cee18c82cc9673084424d4b37823a0fc40fb8b358012003439c4b1f87e204740fb800a9603167c2ce8b068e9b0034004800b0e992ae6028838b08212986108849286c30554122435b8076033a0e8c47d163d01d61e9864300ea0d9407b805103960b3c165810b044e115c070407587a6074402880f106b60b340f2822500ea15540db420b85520d841b1820b01ee0142379c6f3088928b61fe89710de7110c06b83af00a10d262f285490eba1482116c3490de608b24eac2ef13a9275e23389d68223126c08884908ad71bf42b58a238c261844237877094331854308856b8ad61dc250bc4e7145a13a24b4c5a310c525260d7800a85fb169c312415b82b6204c1fe860710b909de0bf81750a6908be13b82fb05fa08ba13bc5e9048e09dc206872d0c2d23b624985d7092922ee12e833e84ef17a4051824682b70ff442e815b0bfe21a20fec2e505c601420adc1fd02b609dc42f440b8bca133c1c5840b0e33185c1ebc2f1077b0bbc02842778c62119c30a861105e21cb2117c5e500a21cb450b41fd90d60ff4301885c82b70ff442e815b0c0621aa0adca6110d2056c31788ed0dfa0bbc383415b94c221a44a488bb0dd2235420083ff0e9a0ff42f485e510ca14140fe854b10c6150c529857f0b46168451189690016135c30f816705960b4c0ad814305aa044c3f7814504c2114440041fd929217a4530886907fa10040fe82cb05a60bc450c86310c4d07f64328505129217a45308869160220a445d86eb0cc61b8445a86e90dba1b8c348827708020ffc3a687950eae1c64184832d06620cbc400800b07ae2ae416a82f105da0bbc1a5834900a21fbc0fe83bd045e093c073810303c52ae620085e907fa12ec4eb4a6187fa17fc42e4a5f8c72188a4a4c40107fe25243a648ed8c5e231246cc64511b122ee45d84ef11da21842f28a5f09d20ffc51684e694bf23b4430840107fe1d340bb87d50a2e20e24a4c1b310c523b627f8838917709dc2f746ed88fe2ae213bc6ed100209ac13b87ee8ddb098c20083ff0e9a17a437687ef050209f43ea882902ea0c6412c46ed84c610041ff874d0bd223b412e825911760c6405088290dda0a143ea48ed84c604cc0ba89490faa0a14414427784c609c413b88290f7a0b8447641c1872e11d441d41bd838206f247fc1a9059501ce03988fe925f01cc49748d980e62362462c0731189001e0398006800701cc00148b180e622c2455c07311551dc603987708e6701cc399472d80e61cb2395c0730e551c9603987248e4301cc390435980e60d6219dc07306751c6e039871a937f01cc4df471380e61c4a388c0730e211c36039870c801701cc005400980e60022006c07300191c1e03987068acf01cc2b3470380e61c0a2bac0730ae91bfe03986fe935701cc4d546fd80e61bf2372c0730dc91bc603986f08d7701cc35d46a780e6)))) (q (q (ReplayFast.packedGroup 6 0x20725fcc60510312f7e5ef8abe834f069c02e8173028513ce0048abf15b2002c36b80150a9a13ca0a6c14d02852e6e5a284a513c60dec242861d084e150c0f68ad68e67111c249810b01bd05e6399817904b2098414a8b9a97ef108c4244bf5901a0c4c3fc4bf3950619f25f8c4ad1292150a5f7cb3708251a8635084b8970b23745314b378886045c2244a9f84b60964018817b160d045e08b8b5892c71ef421187b892bf0604130473380121ccc2d582608edb03443b6895f0199232e223849302162e7a454ca83071e0f3c22144e382921fd2163c00901bd0b0e16183cf12c622a459b840306d60dbc16388cb09c613144be8b85175e2a7c19f896716b52a7e54f82ef16b52fa623c83f2970b100c5f48b8497db002c39a4beb844a1cd25f1c21917c52f36292838e953f07bc0f481d89153258c59b8bcd058f0dbc1b584030a8e2dc445482c70896047454f4be9865e120c0064b85970a112a5f3c1ab0a8d2f96293838e919704744654be3844a058a5f0c547076a2f7e2fe8b3494fb086453e4bdd83521cd25edcb710356150c2a383b50b612f6635382ef0e352f5e229896497ab180440f4bd380121c04210874897a312f44f1851d1192166c5ce8a5709d90d062018340979f09d445c434180220edc1a0496389c62cdc1c4896316d92f362718b3707122d825d7c45900a1258e23d896294b7017452d496385862cdc008840312c52db65b68bb7175e1074302880e979710743f54bc990ae219c20e8844978f2044407841d10252f0e42c8ba1908e2e6620e8868971b03ec07e8246966f0b0c22984e3098a12f459b82c286ab0d4c1aa849896ff050c02e4b6d9022181442d4b37879e29ea146c28d17412a7e1f8800c89c70b0c22984e2941f193454f4993801a002c5c6496386d60d02465c063022a26b422544e385860e4e1e7839486830d04225435190b221a420f8896868303c408a80de8587138c1a8834112c612f45b882c307120ff45bf899307260fa402f871d1722149428d85b11195264e1fe83930c42232e465854287270ff44b882c512990ae653282ef05e20ae402883c30a8d0b0e1c9811d06820d444b184bd16e20fa416184e3174e283c1f8800d0e3a264c5c842c392c612f41a0835107261884507854308760b0c4a6439386820d444b184bd098a27641c983af14f529f6174824692c70d044b183fd166e185c17782f1057629f40284b379732258c1a08b6d17860d445bf8a83141e0fc459b8bc58bfa2afa5ccc34116da0d443108b9897870d041a881f717332a0c5074b6d92c60ff45418442964f09c42f7496386820d44271830316da270c1c98963141e0fc40068390941f15042a285e5058e11224b1c1f7115201721c9c443088e1794163854686830e4c4b1838909c62dfc1a884bd16e2273c50780090e3a2c9c19e8341152a2e460048020964f258c5bf8a1d88f6273a4c9c5251325258e1a88393097a2dc42718a1d023a283c006896294b700245de85c6943b0d441c984bd09c627644b149e9822a016c202844492c72e9c52d838c8727258c271835107262dfc1fe89e900122e643be49e989c60d441c98b7f07fa2a0c22480df009a012c4dd81b4939f0ff45cc844492c70d440fb896314390e4e1818b6d143a0e4c5c98443141e0fc44e7804f164d0e4e18189e9001a11241c985e514b7013c0da4a1d83ee2874593435189c6296c1a88b9107122d2c06e87349723138c52d8351097a2e9c4e1873508062e425c0c8d117022f064688ba308850fa600483e9138528ee39a89c3880a270a1a8ca3b06a2282a5dfc8810b0222225dec479001a00243a6841f0e912eee2d78ad6938f2d9c4e34bb796aa216a581c35516052e9e1e1836b07192c6640f8605113128ee5d38a5b097a138c58c8339067a01945c189ad176e185c22480ef1476037a5dcca210bdd2ede5d38b19067a138c5c181e903de296c2628bad07120e2c02e84130603026c04c830103b201425dac8211767181444d4bb1883a21025d7c60510252eb64298841083a218a5aac849083a21aa58cca5b097a138c5aa83fd08f62c625aac47b16a92eae21287b49753101439a4ba780c626b45b64b5589c62d545d38403080a2e0c02d8336974f11142218115135a2e96032833696ab296c25e84e3066a2c64201840517462d5258cc5eb088a110c0428ba294b72c6452d84e3169603745d182bb0c2e2dfc5ad832f172a2cf25d1c9ad06d6017a5d0c21704892e7e1fe8b9e92a30e5c4a84b9f9732111a5cec36907392e6e04080ba97332d642094a5b96322d2c08a8b5914b507ee29181fa972f002400a4b1996320c0c1c8840306de2e462248b85858a17aa5c0c4030e69228644e880704ca20c244ec89d11412d9e20f842910712c662718b851631252e10b894a96330c0c5b68b9106820cf45b38b19060611242f48403080a00c40198b8104b92e461818b9513d22e425cac48308862e4e201840500bd2e463c78b8e93d3003400489e907252e3e0068b8d80121cd25c5c60b0c2d2e264478b878c0a206a5c2c0610606138c5c18b6708912e061aa8b8096b301f45ac4a0b941622325c1c403080a01725c0c35309352dae42c841f10d12d9e1c88395002227a258cc3c907290c16026804f0609138e2718b1916fe002c5b58b6716322d2c15d861709c62dfc005832f16b5) (ReplayFast.packedGroup 6 0x69e08d808882f3121411380dd0f4e0fa20a6ca0103ba0684607800505860de44688443088a1bcc4b283c3076a036c0d5814d034e2f940bc82cb044a2c7439e805d0dde005410381d882f306ac06d88d111c60b8c0e9817911c212b4596417981b6249c00585c715b21e0c0bc8015113a076627988dd114d069e0a680051402303c0d086f30356111406d8443076a0774161837909de14bc0d382cb128e2f8c2e781d8834f234447182e303a6069c2568711142a002a0d3c73d0e0a1b5c37786bf177205245c2414d9402303c0d086f30356234416184bd098a28ec0a682cb044a0dfa0a6c443076a111406d86f30356150c38a88d111c6069c0a68b909477303c50081a10de606ac25e8543098a110c1da81dd147607642e781eb0b622be410a4a3b9402303c0d08443076a111406d86f3035612f42a18715098a259446881dd11c60ea4397805d097a150c29a858d17c1280644589cb9516218a28ec443088a0f0c06b805085cf281c51d4207806200cc131826b04be1d020eecc0f0586081c4f1840703ba08940d9800b0563036c16941dd840e0ac425281a1181e0b9c28e839103ba17aa4b2c1a1181e1bcc177861685cf081c17382b10ddb303c354ca830c3f270c596451d844e17aa173c9e305860e745cd42b1840e068460782b1044a2532158c1a1040e303c20384a512fa147401d89e3000a187c532861105ce0bbc17882b10de60144246847d07160fa43a689a915ea1d2230fc1a1040e303c20384a512fa2f444a68519844e2cb201bc267006e02bc35442078342303c1038b4b01ba0f2439a44e387da0fc427643c98952263a103c20707210c0e2548a0102fa002a103c1a1181e12f4103830316950ea60d48142860703745f585ea840f303c0d084bd0a322e9c4e1867d0886081c2f582250479081e2f5822514b506861fe839107fa10146078ba70342294c10341a1834230642f281a107fa131453d83c9009e0134181839f174e1494607800505862ea457983a907fa17a42f2812717d2002c50081ad139a0b4c183843d0c9e125c096844f90a60f7e43184210f810c0e28d83908543138c3f0423d80ba017c02d8bba834310141fe81a1040f1d24227871c83430ff45d38c0f14a62d82041c1b305a5001660782c30432020c00283cf081e246c17489cb14f90016041800505f2026c1618af307fa303c0d0894315062cb44a18b62834308640b9c4bd0bd500e64028313105d001604183fd0826026c4b78c0f05860c0c01c8a83115219f40028479054100e61fe84130606026c4b783df150614cc01c88a90cfa11e41bf8219029e002c0d68173040e0b2c11e81a087bf14b4181c09b014608641c582e900a22e8c165408392ca020c1c842a1843212a400581ad05a610f42f5412781b611f42234083981e0b0c18189c3043212f426281270a4a146c2948a7b009a013c1e48b190536270c10c8af3183a020c4be844905820f7a041c39f15e60ea45f4829b1386086430f847d087a020c16982a102ce28045c181b68c3f0a6c579839f07522fa44e18219088e124406d82c10be22a7c1efc2a102ce050c39a42a189de223c5df882f108222043ed8863100a0e5c1368c14824f131460782c30606270c4a18219024e0e3402683c907be0a842628a490ca212f460789c309222dfc23c8b9d0c3e1bb42f54a0196f2002a376cbfd17fe2eea30fcbfb17bd0a864e1847b0dda111c5a28b1b01b62fb2093cc0f05860c0c4a18127071a013415083c9009e12f45b089c30e1a28045fd8a530b1e2dfc5958abe85430e341e482a087bf08641708abb07bd0a8623d861e824f303c4a184bd05860c0c29a838d024e0f241508c1a983b294c02f8bdc98371944248847916c22f762a08bfb0b610a86607838d009a0b0c18189c30a6a131410c82a1097a11ec22382c10a8e2d825d1c1ab17b90c0e10c83c306060ba426282cb133629f406e85a9035606a45d14c07980e02ea607cc1b0e66303a608c05b17bd2df6608889a8e671ccc5be8c1b0c822d2260dcb7d0e66259460cc6410c21305e4118887112a1f8c41a875510153056189866096fb2df46014c1387fa2cdc5a589ad173f018c5ac43e38422018c1f18b9e933b2fec033899c9823208c44388950fc620d4563880a81072a7c0bd829901052fbe1fe8bee8a7b14f42f54c0f87fa2a0c1c783cf17dd2f5e2d1800a96fb0b0c57987329633091c12082a5014d2bce31a8af2954f2a9c40849b382de26ca399cbd70e662c645be8605101e108c4094aa7883e204a1b3c5d906cd258e4b18aa9154d30362d58b0704bd302e040803083c307844114c078236301a604c3131019301e0898446980b00245c8cb910e390086010871c980727fc5da4b7f88fa111c085849695ff211443384250f85298604f841280cf0ed40334a1d92922382023c3b5008d268607789a08d4b0ed435248e18a861c545bf85b082f717a413085ab02f600ca399c8e1143a0ff4202838d174e01341e48732943b2384242844515fe0f0c50e810b00c6298250ec48505860092470ca1d11c1277607789dc81930ac40644c01872e2c8a470c47b180210144708ba7088d300623d8ba7088505ee2f4817b04c12ffe2f48a15170513e607c84f894b7120c52d4bfd95ae284c38448db91b617ba399c47d0e652fee2a081f10a8d2fe65fc85810c0a)) (q (ReplayFast.packedGroup 6 0x22400446a9876e0ddc2a083ef17b907d652981b302860ed42a181f50b61173e48d84168a33017417b443188060b7e222844301ae0eb402842c381ba23445648732857b001426740c9800a149c2e780c9093e1bbc3de8b3505be127c37787bd166a036c161808305790b0e184832b16dd0af626780e98eb20b0c0af40c98192173c24f8527000a0af410c84cf02ba055428c80e905d60ba438683af0b9a0f5421885ea8a33127c3de86ef001a301215ec49f0f7a1bbc3bc88bf0a8e10fc5e2811d0106146416940c98b9e127c3de86ef0a4e001427782bd118e032416fc219099e0554354408982320222064c49f0dde1ef446384cf01b6127c0a28759117e151c46e83af02be0144470822501062d4c5168b4f06560c7408780c905bd23863ac88dd02be014411280fd05a123760e9815305a2089c39e48c78012171a15ec5cf093e001415e84cf02aa086424f87bd0dde0bdc354c94d0806101402d408981f6022215ec5cf0a4e001427782bc85ef002c006800905ee1d3215ec49f099e147415e86a8914f1ccc37942bd8eb2150c2bf86e911aa17f415e489d843e24a23dec59115e11cce22a8bae8ddf0ed42c7854085230c6414846ed938e14761fe851c8d532a6c2f78b6705021fb230fcac91235173e5b0852f87fa001428ec453082113ce1d8805e87f70ec400643938942128c39a4385937a2d1a1a8c99b05a207bc0db42df9106215c3ef88450fe6201c3e1826702de24b2167c1d3060d0b0e0e982ce835312842518030800b019c0d48005079e114c16f41dd8806003406d844a8353001422b8005079e0d440ee40678352019c1c9800480cf0fec1618af3000a0f3c03381a9070a1ccc201836b07f6081c00884bd089603c406f806317ba2e221fdc00508ae0d42186c30d03c1032601d80c886a30e140d4835117920ef63008aa6872317a421b8ac8870b131425e81a900ce00141e78a7b174e100c22580f100a22f9c5d6430385d2086458c42e78fa605bc3ff42e387ee2fa215ec869108e253c442417397ce06ac21c83b502e62b2415e82ce85bf146c1ca42078a4a0e52102c1c90a8d019e03382c315e6001422b8207040a0012103c0670a3612f41038005086611e45ee8b5a840f00140338525040b0f3c0eec4530729019e0d4806716c106a6229800480cf019c002843306de2fec0ec4067800a0b0c6078067079e0e3421a891b02e62b24113873482e708940d482d280cf00141618c0f0866227403385e7044e151c5fd873d00b606ac48d8bbc80cf10d421882d302e606ac48d83fa800b0014008840306d60dbc0338617089219f42f582bf0c15076623c847d0019019e002836b06de0084161806715e62d6a0bcc179083a10843dc4179907210ac3de4067800a0dac2018443000a0dac201801100ce05e4224867d1715068623c8b3882f30014033836b06de0084505414d8fda05243e941398c2e0e141de4067800a0dac1b78021027200141b584030892035c03383bd0c2d019e23d80668273222c1c28a8c80cf00141b5836f16b60086201867d00ce2fec006400580420684607814d02f2001422184451782147447189ad05822d7c0e98065115212f429481d8800b008460c8c0f02f206840a68a0708920afc06b867d004200141738b5f03ba120c005820702e617ac09c813f071e14c4027830712c208141548b42840f18cc4d741dd829a2d6a0ecc97d16b905e60a681a1181e0b0c0bc8bc10a3a089447f4179940e19f41738225059606b423c800a829b00840d08c0f058605e40a688d108861114379896511c6036c0e981d90a7a18aa0ecc3c3179a0ed46078b2d095a0c0c50e414d804230641618c0f113a05340bc802115e60b0c607889d0c3e2a0c1618c0f113a00840d084bd0a36019c15e894c829b05e401081a1181e1494541839108920b042a2858d0b9622c40a641798042068460782c306fe05e430b81d911a2110c379805d00be06ac4a38af30b62146c54141d98586008457982c3181e0dfc35481790586303c1bf8021034212f428d8067133a10fc16682cf044e06c460841798586303c1bf80210c2e053431988c6829b008429286ec804328040ee81a1181e00141618379029a008444e81d905be05e429f89c3089219f439e870500ba1bbc00a805f0582081c45385450dc616c4361861d0c2213ca16fc2c3181e28040a6889d05be14fc29742df9402068403381dd03b20b0c607814d113a185c17141d98586303c500814d113a06842e781d917ca0f0c4e18449058215142c685cb0e72184416f489d94a610fc041474188a21d0229fc5e7087e14fa2e7c14d1402303c161837f03b22f941e1852f9386185c39785fd08f61ce21bfc225139107660ee85330043053450081dd0342303c16184bd098a019c010852703b205e60bc83c307ae11ec0d3c179087e020c03382bd05a606ac0d8805101f22cb40d383e8857b089c15e805d1405076653281d905c711ec0a0cbdd087e14641664021898a12f40a68a01181e0b0c0a08a650042076611281b3139a050a010c47b0c3e10fc16682cf044e06c402d8020828312f40a68a010342303c16181d9028205e41e1843f174e020c1eb851902f210fc16981ab148a01420bcc4490582151a0a0c1a1097a019c607858d090a05e42a18bf100ba05044a641d983ba14d2041c2250105) (q (ReplayFast.packedGroup 6 0x7d2293c927114e150c46381b3034d0096033847b143a207c47f88450a4e1f7c44181f900ce285443383970c5200943de88310ba2231c50189bc8f7b201c08588828c53165c31487bd111517462cc83250c510b1e1cb810a804b0b1c0128335118d0b1e1998024821726cc46b8b228113159408540478112011c2e286228113022403384a1094626bc0d38b8e8113019c0fc85d1008e12842518089034e0cbc5c741a786621eac02d410b8c5e069a075c10b01d60b1a52ec10b16b11ef62c685530f7927264b88b05022a2d623dec49f16e2150c2de84ce87bb0f7444587bd0ba226ba3dec1b10b320cbc3de89c90a891e3e1da878e94b7166431246ef8dfe1bba501c58d111523fe033863908f623fc501888a943b28744e54a458016003436b48ff91fe287454648ff80ce187e1fe847b08a623fa21ac4350c3d28ee1998624945b0cbc388805c943f0ff42228b59082d2876033847b00ce2854501437386e60e7a50ac63900cd280e2c68622804312ac1db802093ab150c2f382d2939314fc01242b780960ada4dec327090a18a2376c4030dd9267e1988b77001a00243a449918206024a4c3cb371609118e33a84630a02185200dc4b5003612ca4c2ca67169525960d5814088c311841eb8612928f037402f493388c21842497c3b700b924b604f82f8925319d430b478f8eba1e3a126c24d123508ee135824e80cf019c11d852c870b17f4434406780ce0e1245cc55711710ea611283a88ef3089416843f383de0b321eac3ab07e60f52372c443130a111a1f9c5c507e5175e22e86fd1422184437289ab01de2d2c58245cb8d86172a119c2330dc50d960fe831b06c9019e2eb888b0bae019c5c489c707fa117446285d10ef123fe54284428baf175c033c0671116272c033c06716e9238e30287e680cf237411d83fd08a6061c0338a8315a61bfa470c5cb0a391aa60fe86a891bb271c5e445d987f2176245dc91b0192110c1d785a9160906762ac86ff01ae1ccc0ce80f5092d22e61d78a528587089c1618b130011229e25583b70dde1ef40ee48a381ae112a3f5c219162e0142388c4ad044a1c423d5c227058514ce11d85328f1f246c5164779800a10423b0c06b00da0d32083c009020d0f661ec84d48e831aa44ea8b568e1b1dc430b47058f22107c3ca46f385d20864354c2cd0596035c35445d98aae00142ec46ed89561d82354c1ab00a117662ab83af08aa0f522ebc4570b9f191450845cb89de0de44c8806682c3071c0b045c785b60d2a28cc10b09e703ac097448787fa29fa1fac06308fa0dd21f4c9870fb50e1642482c196f6226211dc2c1108a07e411d886685bf130c2ae892e859f0ff445142c183f21bb215dc7eb04d61ff215bc3fd0146173a11dc41d0a3a215a0fcc4c100cd067637984470bd214ec168418787fa10420b9c21f1675032648d89708113009425184a10bce179404480dd159203242088b608193246c5b04089890a120c02e8b3c808f02240238005099e03240aa8173065e0cc40c383e911a1061e1c98b3c82e7001426780c902aa057410c8089008e05cc17482e1047606742eb83d5030e0b4c0db8b830bd5061e17483ab02aa037406d82c10882267c0c3419d808e067416981b7070a2e0c1e08448833b037406d82c10726061c4d78c0c830f149c0c38b3d0b3201740fc83ad0bb22ad20b9c21906a20b2c06e80d7036e0e4c0288b8300ba0eb40ce40c9800a133c0448527008e1d6415b815f019218e40af800f0eb205cc197832d063e0aec16f820f0f1e165c1f085de82e704cc11282d301ae036c16783f50016120c0b943f58b3208240fc40c9844a001406482d10bae035c2f5805108820f5215bc5270eb2011c0e98153028216241c982b705bf0c24197833105bd0e4e2798b9485bf12e456c85c7179e041a15bc47b004907d62418b148113011c31c8088839b1094380419d87420dda044c089111505ce2cb862881130014267808902ba1cca044c089008d032611282d10596035c197831f16ee0144107859707ea177a044c5270eb211ec39981cd03a605042c48a1f004a0c2419783311266041c56c88b90971011e0028047033a127c26780c9034e07d404481730d4e29941788051075e270c60e4173893e074c5ed817314c907d624f85270b961d642a141a797b218420cec19d008e001422b86110bca0e4c468848716c106760ce888a833f0cac194800a833b011c00284cf0192051427781a702a205640ce819f0d4e184430b864905aa0bc402881f505be0adc28c848b07aa10ec2438a8c8a3323444f4805d006222ea16fc2df0867089c20285ea85bf017c02d805d0e0a30343a041f588060b7c1d6848b1569069e29a88d9008d050611387aa8193250c0ae86a6808f00140648b5b093e07d40d380468113100c35440478112011c0a08b71023a231a0fac49f044a294c0d981f5075e0ed42a1815300a216c406b8b71010502260448403080a1cf2044c6a901121cf20d3cb5b093e032428c804717ba10cc1db814116e204741f4800b172105060238bdd076e10fc21d8433075e020c0d381408a332d6c24f80c90ef2100c2028c1d076a110438685188ef303245ad849f000a1aa40448c1d076a297428c8153114d146602d85188e1b06cc041854316e216c2044c22701ba0b0c468844b17b62dc41d783b500a2) (ReplayFast.packedGroup 6 0xe0400b4a19844a29ba18ac24f062a302250acbf90c0a2fd430d4a0b88962c2c2224a0384ca09b43e449e984ca093a01cc03913d127f60eb830691d3075c474446388c611824f5c031006609724cec49f133a27ac224420b82c20b2a03ac20b00e927ae06b872a93d32efc30d48b9843212b40d9892716a2163c00580db05a222e417449278b2206c45a848e98afa249c4744579809a012c2bc49df93861ce24d3c4cf000a132a0d3c7a7008a069c56c489d8b56003458384b9113a269a4e7c7a7008a069c3a241b7959206da4e2c2970dcd26f624283310c4d1c6e316871b077b0ef41eb446188c218424d7c331034d23b64d781a70e921e9e476822701ba1e9a0d3c0db0106069a4d7c32f16ee0cc400689ae834f018424289b3034d26d619783310e8926ce1db81dc91db168c0d888ed09560edc2a4499f865e267a12dc21f04b62bec13048a3895627aa377c3b511461bba104c3b70366016a077cbc701de0f4423d820908ae19044618b88841308241e849a1893e29da4c0c2a30dcd253e199894e858f0b1c43446cb89e21b2c4e2497988ae19042ad861092c728f443f48cb891a26a21acc52b11950c865e3835908f20c844b187171759258e32084570c2218540eb822b136e0bfc07a8b390c82115c308855517590c861ac820988f6258a055c64f0dca04b4155852b007626a406880cf016e2c1c0558209064213e24b4c9df10b5258e3008bb292771d34192893a92c30c94571494f8c66296a38ec009001a002c38e493b92d218920a6c83905ae0532389c63f12750d661e88bc88573156c15c42f38c820d6203ac07512cd01c6179807089eb13d44a7469996921c4a2b6c6450ada1c0c50c41e38b3618d4311847b094a11fc312811d127a13b456b81ef0a922dc41e38b20803b00740f1403789ea00da161c0dd058519ce132869886cf0d9c372435184320d42307c4a916c901d63078074809f013c3394071809601c24aec2191585149e0068526838f127c0e3494b881e304a499c11d13d123e60098b3291db168c51643418682276246bc4a913010c36159830c8777128c1dd48a184562282145c28b1295197e2f6896286c3086c1b042bf857e268232ec61916e918de1b5865e80e7075c039458580d601b41a744d78ab6295200fc585003e135a1e8c0250f2e18da044c5e5080623e2023c457008e25fc30881d707a226dc04482fe8a6714cc4084269853e17e2047c08f04d21972460c00d11811fb642384250f8918de31b87ed176913ce24b84f3088d232e15685fa8b7b2fec2de8546907f0ec431547ed804a1742372c64f145d18de01286010ba227f2137c26f12f1174631a85f28a67204c21087b487c300942f940ed83a60142053c07d01da029a1bac2ad0bf10b9e28187d681df1fb45e587ee810f021c033c011080a019c225408981de03d41ba844707c2125a012c02501120b9c320845712fe18440eb83d105fe0f8e07a849487a325fc22b895d0d7623941e68b7f0dc90b9e0448025008f190422b897f0c221dc41e383cd16fe011a044c08911da0b9c04484530a3a2a0c00283d107c6232a044c533011207e428e82e7004a022431b81f9107e18d42e888d712c2113a2e8c0250c6a188c0fc85a107421bb457986350c4616840fb89b30ba22584460c74d00162f4a41fc6351452113c31a862315e60cd447881f70b421bb43a68b6917a51a6634c88c08c6f02240fc851d16d9022604483fd08a614745f989ce81132f0c173883f1266009404488770c6e2bcc31a83b10c46168c4d9c33712a3043c1a240899266009417384ef0112153430088131022203c1c089510afe26d241fc933004a0b9c57986350c462f0c19a8333107e21dc2d08b4116d226be00486d6907f15fc41f80890a9a18044098b0f101d26364498581113524ce4ff8bc2924f0f4c2be48ff90b62b3c43548ed83f2147246bc6270c460ec457048bb80121d3438084250e39229e0058b9690ab0f04108483f8c022042418c86510aa107442146cb8d96263231bc6370c4e188c19283270b421d260048a448c170024005874d001a1c7420e87488a6720fc428841d10c10b9e29980250c16255c1738bb68edb0284152876c8fbf20f4427841d10bd0b9e012860b12ae2dd20a6c7d510521fbc13c88fc806f1f4c3ff82e70fda053401b87ba86cf192c295803b055604b40678499135204641b347bd883a10943dd4787825a033c4d4811906c5182e5d6853387fa114c48e88ed14ba104a296cbb110a50b1e41088470fc220cc163880888bf043c24c433b87fa117419d43bd8ade24ca012c025111614b40fc853308be00945e443bb8ae2054c267406787d60eea012c3bd00ce00943c3863108ae2bf431487df080a25fc313860b0f7a2b823efc4570c620cea3dec3eb088d0ec60318ba481bf018c00883b101be112a3c3c3bd00ce18c422b849515fa16842d180eb088e14e40b6463d8e1a0ebc2a0437787de0fac1bb805e8c53018c03085ac877b0ef450545d18c7a1e1a29ac73303a2110a1dec52d004a14d41de8b6a8a6b07e429a845f87fa22ec0ac8a4a838f117c48d872b1496071c2a1452d804a14b2293c00900162ba436b43dd88a6273a044c6011039011e02683d30dc900960338a1d004a0f7403388ff004a022450e8a150ba2011c24f858d0aa6149a2e8c067142a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec2308af3065a0cbc57586350c4617cc29481f9031202f41f284910e6603bc2f28b9302a60ea2077c3eb131e112c06e803706ed02f6198832f06121e0c5bb89b5113a00340048ad9157e041c05e8014819f192c1ac40bd85ba07fc0b786728173221444d889310120e043f0898d0d3e13f4498408f85ba023a055c3f30282089402e40378942128c02f4031844e250200bc5ed01de00c43258017006e086414d82e1053e090c0558319121202e405382d10db2058205cc6e5019e14ac01d40ab85c222b41b1812d014d00de00b80310c9602ac18e8319063602f436c803b0222230407f803707ee0f7c2c7819d023e02e205ec64b0a4a0e1446083f708f202e408785e30ad2159c399812b037d02e61fb84790bc208341ab8733092d02ae01888d90172071405540bb8fb2073c41e40ab8062005c05c832100ca018405583a1120602ec22740b9806202e400b864b0db202f401d811101fe1134460858f089d04fe42f883d10ea200c60087d6821f192c1068733092e0d7c2fa40b98062005c32586d9007602e405e810f0222113a01bc84b10a220dc01b884e823f0fdc3258a0f000a1ccc2188497073e04ac1ea805082230d9c23e81a8821f1b6401d85d903fa1aa406785e70bd203fc37782cd118102f610f8293145224d412c830f15ed02e605c88d90c961b9435180ff0f56043c05e811f11820fdc2f085db041a1ccc2bd843107561a82087c0ff059a23041fb819d0bb503fe23c847d118102e632585250db202e41fc81fd01fe1774087820d0eb2057c11282ca81ff0fe40fe85690ace1754399812b01ae13e407f410f8a4a134410084ca817317842ed820d0ace1ccc095849a802f00c405c80170b222eb200bc03111b202e400b8365077a192c08781ef03d204445d689271172176425582e902820172088c9d10bba0ba43f58141009604fa087c0650742043c05d8bac821f044417483f90c96256c08741118432266c16580d701ba058458c410f80ca0e8432585e10bb60794101810f15b61ccc08841cf85ce21d200bc0b90062236400b81c58b222d6a00bc0b9077a00c446c83650566005c05c8065074200c446c83650c9617cc5ad80bb83621764087820713aa037405d410f8aae1bfc1ca80d7169a02ea00bc329002e17f43c340bb8e221bb402e40b9877a0d94018864b0a5a123405c8219126e02ec2e6810f067e1eac248845508b20ba41058302821f171400285cd00c611341d085b3021e22e42ec86ed09260ba402d89650e6502ee018864b06ca0ef405c89370a5a123405d83f907ee174c0e2833f0012003400586f30e690716174821901b6071416884590e6605840d58793163102ee10c864b01760cfc3d584890922177c22a84590e6604fe0ea83028177192c22f80db043212244cd8ac905a6177c17587330d2e049a05cc0310a5a123432580bb027e173405c845f067d02e601888d90a5a123409f85cd0c9628a405c88c107d6008e2798459004504fe15983bd06ca00c446c852d027e1b9a0e2c0db11a2049c1fa8445041217942a1413f91b2192c10f8a29017223041fb82610bbe083c0e7804b038a04fa130c3f711b202e43258a29043e067456d866b13fa04fe09782d1092610e421b82e306e625f205dc03111b20d941de852d091a0acc32587ab06de15fc2e6844d09221ccc1c880bb002e1e1c239858f175902ee10f8a2912fa02ec130813f03090dbe01888d906ca0ef429682b306de1b9e00b86e70f0f216c424883510fe202c3fb87e305ba280c47e46e7856617f400b466b8cd61a5c009800b0d430e7c171436f91b21eac325821f145202e424488c101760fdc130836f0bbe061403989cc8a5b11e423e860a8a33209c4168829104a2c3c415448d920600c2244c20f038a073c1654473820e1d143a486a115b1113603182cd0b650ef62268030871b004c51c436f892e1464097844501ea274a0e6c74d039a1c721b2c03106431494481420186de0e32018c5ed006203be19080ee80631c9c23c847d0062193c1de848908aa115c3998bdf04020d921dec0310c9e2b5437343858dca0aac09689a90a5200ea0d4c2ab025a26a2067c64f05561e1a018c03108ae1b9a05bc49f03561cac2a34031819e223c05b80cf00621904227818d92ea14c42f940cf80721b9a05bc52d070900e632084628063033c393847d007200c44ce844e8063033c5ad849f006100e6067872708fa11cc4bc825b007602dc447888d007220bc0c68955054a232a0c6c7f1100a06343ed40cf8c820ef430a40b788fa11e45148299091a033c05b81a9160e25f41948a69170525e6393847d12f2127c018899d943a253450c899d044e0edc5964a1d8806101421e843b165a23dc024808280631c9c23e8479043e25f453988a3087a00c24b4c9750a611fb63b384c9078e01420bdc15d060500c6018819f165900c6041803102f51d9e26681d509911c9e23086e792d22e844b485fd16a90c1e3f68868859b0b3406d87ab0106016a166c06100c626ca12dc2ad0dcd02e606d8061043e0cac12d82d315921eac16680b90e6610c4603805b041204ec1fa8a43009a0c1a230c64108ae25fc23083d7079a12422bec04d009615f2334c7270ece1e84334471f8e3e1d7c3ce8668931f128c4c743f387e60b421c0c8850fea20cc3f08ab11011005e42c887d108e) (ReplayFast.packedGroup 6 0x17ac47c82a3045100e628e80331506008c2418485173a08545f74033804626c428e8a8311f6008c1fe824d006602ac45484a700720772019c8fb0a3a09341fe802307922a0c2418485173a08544e18032849b17c400288b1095d00ce2f980ef0c3a129c01984ea842b116c22e89bb095e001407741b98c560454505844b01bf0dc44fa407b8b4a20fa033c02307fa093403384a50b362324539897d0e120edc506875d15ce253c48d862d0f3e261a033c3fd0046093447d8299051e019c24e851b14e607ac09f406791f6008c1fe8067150601ec06f8483173a06e422d8bee83730e3c4dd82010b4e29aa06fca8303f222a425380df168217ac31382550be213a203dca8307fa008c126824b12fa129c4dd88a908b6120c24289c300ba2272033c28f052e0a6412983fd004609340b18487082210544f8845b14ce088c03d806709061214004833312bd019e00881e907fa282c033806511de06e410a84af0601094e1478299065a087c1fe841113e210d43d5424d84422d7a11ec8330fc221f44108a350fe9008e31a8022841709e43d842018906121400641f986d222a20f3c3fd090616841da878f089612ac4a341cd8ea21f6a0e3c7c110c6109442041bf820e12e43aa86bc817b025c20a404587fa25bc05082a5049a0a9416780050bf1008e022820107fa28643d389bd004625d423d86230b4206fa022c47b07c1008e100802304962b9c05e89bd065a011444e40bd87fa08040118ae7145202f43138045090a07320d3c1e70e9902f6573833508f6188c01285a10bea0024129853d1611008e57980230402071c231820b03d2069c31185a10179069e24180bc804708041fe81c714321e9c23189bd041607a410c89fb129a008c3128045139e069c2bf889d157e002408388ed0a4e1b2c00a4023804611ec31140238afe168401141c7937e082c10081e90be6009424281c7090618945eb823c838f17cc012820b040218841fe85f30a6207e40e38410847b189c3128045090a168c55f874515b20024083800d0d7a12e45638014841b2a0c10485448417080423d895684132a0c25f854884030ff410084830c460fac2298442840f0b1c442420187fa114c28e847b135a110a0fac8b1090d07ae1c489f083d3114c23d8af3160623ea0f3c4250e3906fe00688ba815f0e5c0b78273015e2944591411f8a3e047a0dbc39d01dd011e3208046835b167c2a44189806a00cc02e813f09d612942d740df8896110c07880de806f00c401b833115e5047e2c989da823b004c005839d0b4e284a088c39d09d5043e254822500162ddc2d3811081570cbc58d40398b4a0e6c27240378062005c0f1863508f62bcc49f832f006d00c600b87270062129c25484a50072036c08e80aa80731c9c23c80170062179c55b80dd00120fcc00b8031094a2d6c320845707ae23944e14031802e00c435a80388157018402d8227036d00e6393847d00621c9c01c843d080a100c2f4801708f22a540d68b83005e062201cc03100721c9c00b871708f2043c291851b015600ec2d58b0711820a440d4410f88f2055c077811f08f207d40f540398e4e005c01c85e90806101421e823d08f206b201cc031002e00e4291803b0bd6087c0df4039924a00c639380170072147c087803111e611f400541c590660c4c4044031802e00e4393847d0a3e043c0ab81c5027e00240e78030838b147c087800d0b2a079c32581e90bc1043e1f683f109c900e63938017038a10cc01c8013044a2d7c21e81ad00c2047404185af073a043a01cc017040210cc1038403007208f2103c2010e4e11f401c8017086617ac11e864108ae25fc1eb82bf075a1122100c1c50e4e005c10085e9080610f410381ad00c204741698083027616bc57741ad801606b416981f7073a284a103cb2f0403005c1e480170402146c0e2872716b6081c055c4070b3e06c42a4843f076e23a4055420788fa2f7a101c1ed03e213b20dbc1b705a5080600b81c50e4e11f4077815703d62d6c0fac59f0362152401883b7006907ae23e81d9001204fa0f3c1eb03ce139a0f4c48b0be5073e0f681f109cd0716393801700ca138c1f683f109ca148c0e285eb12fa295a0e2c06500c617a45c9843d02fe27da0dfc1a9089d06761ce84e4831306a4460417b809a279a0afc3eb07ce235a0abc0ef127a23c4273414187e60b0a09fc033006a13a2095c1ff0ce5047e388859f00150446273817d02760ac44ed410f89da2ff409d82b081df13a438a84e4810f148c1ce88f5010d02ee1f583e709c9023e27383ef09d1021e1ce803309d1008e198832f16ee26d444e800d0e92002456c8abf020e00542a686ca802f005c23d83d10c6a2bcc198832f004607d44ab803796ee2e3a011c01708f60f4423080370c6a188c2bf8af306620cb4575818d0046023c2d083eb07ca27cc279851908aa11643998831010e0c0c0a28157017603bc36286cf096a04fa077c6db07d1023e198832f0e3a2ddc4cf800d0e92002456c8abf0e9a00542a68b0e804711ec3118331011e0fac1f28022806f005c01b8aaf01dd00de00b847b07a22bcc198832f15d618d431180ff039a0fac1f284f3006e115422c8733080a05ea07fc2a511f503be00b847b01de0f4201bc44b01ba0b1401b85ea811f0cc419783090f06267c4da889d157e1d34047870081df)) (q (ReplayFast.packedGroup 6 0x19419f405d851e090a027c2390831012e32082ed0c2a012c02e802308ba00c2025c2ed0c2618541e980b70432003c025872500a2257403e804e8097012c07d823480bb0bb4309861507a602dc10c84bb03961c1c028815301f604d411a405b80be017402d8008816f086417686130c2a242c396857101e22e340aa8350806b20e43dc8421106d00be318816d03d2184a00ac55b093e29d2006c24d0a020982004cb07001a002c2d58009019e00d40dc81a70e020054514829913d6097c319864d043e0cf200ac1a70e0200d40dc800900160034067874d002a12e40178745016e2cd408f8633124625d44aa8ad90e3a1494083878302de0e5c36b84d902921b3436a86c30d1612dc1d28194805f069c380800900160034067802f035103a62338a10816f00d40dc860b001a002c00485fd0e5e19142338a11167900d60678035016e23ec3208bde816f00d42fb80ce806b04ac38e860b001a002c004802f160e1d342128701056200d439784670c2219d44c940358256033c38e8009001600343a684250e0228943a282ad020e07fc152878304c616d400a803505ba02dc56c81110dae149c12a85fd0d5a1b6c4cb8b34816f1e0c30580cf0e3a0024005800d0e9a10943808a250e8a0b7408381ff145212e4583802f056217cc2da84d302de06fc0c6867300fe0c24070899301d2127c39584cf071618dc05b805082571c743a684250e02033c31a8b350be2002c00685b50012062456c864f0e8a190455f89f9054a0ab425c8783020e05bc18982dd02550ac604f81290195075e4eb846703ae05b214fc4670825033e17b88c6802b0a7c56c8015118e13fc38e4015853e2b64005800d0012033c00a84fb0e39033e38e829f15b2003400580090a061afc3a68425019e1c0214fc4ef0016003400482f70e7a17cc325800d0012002c01a81110dae0054283871c8537159435841ab809606ac10942978c8e2792102c0f7025d067603980fd0956133c1e7836b040a014208ac3ff0712105c03984ce81bf00844ef40bb8f32008c3d6407f800a1472012c0df004a02ec0ce4025895201fc012805f13b5012616882cb022a01220f0c1e1061a2fd2033c46700cd0a46301886c817b100405e42738a9e286a130c6150ac61c0a12bc1f90f8d09560a485090a9a2a42129c641049b184c30882ef0e0508de0398a228453148c2fa4215802202fa104c611079a126a101c3e507e21262100c3ff08021ce20fdcacd04b600ec068c0a3054a1b2406841f9884a21aa0f9c6410c2618440f4c46b0ee1070e4f08016823b127428d808f023904f609e85e90bce023c273859f0a7219f400541b5893e1cac267815d02aa06d41e28050820b0414081824e808f2c9c48a8b308047011c30081c30046005c01b81e31035011e0e1847b0046005c01b81e3008e22320e1c1c300462f220f3c55913da17720eec15d0995070e01189c683730034453419b865a189a0c3c1ff02d6196c1a641778b4e188a0abc5991475054e5c68b18829b0b5c15a413f900209ac3f740a58a22144c3e84085810a224443c850b1085021605280851089029628280a4823b127457741118a36127407740eb8ab60af426b40d9829a1fba03dc61500f61842055c7810dee1dfa01cc8a1113e1fca019c94b1481009625384a900b9008e011802508f600e444b8bd5004a03ac01187a7022226bc463402588f603ac012858d14bd009608e80eb08f6114c4ec891d00660ff409f802502a614d406c855f0156016a0a9c47b07ba04fe23d80eb08a60ff4457891d0f4e036c17b411d87fa03ac22988af08f6110c1d78211123a2b1423d83fd08a604fc08e80ea827f03ac22983fd115e1e9c17b411d93b222a450f41118b420ed447b81e6821f03e404340eb80462802055c4a302a6132a043c72d00a2185c0e984ca80f72704547406791561852019c3fd0066114c23d891d115e27645a28115073a24f4213403380660ff423d8067015612742f5807b08a600e4075844280f7164c311862b010e139c31d825700f503ae24e80bb135a13242bc87ec815711ec01983fd08a624742218a831392189c58d862b0c721694075885509250296288883c80f718ac03d80a5094e055a052c62b066e01ec0f98110810f018c0dc40858a0e21ea03fc4a70952016a033c4530c3e061c002c4c1000900e6318833a806700e4019859308f6297a019c3fd08f600cc4c7845307fa2f0420840338066008c29b847b01560ff4229891d0886234406d8ab707f61cd408e81770b4a070a019c47b01560ff4229891d0886234406d83fb006602ec25483928067043c39a4023804607a41fe8067006612942cd8085010e120c242807f15ae2e741018a2b0412150a043c59b094a2d1403d8341073a109c272860f03e607ea03fc033010a008c1fe88c90b36129424184850e16047456b8417166e01fc4974085804600e61fe88c90b36129450c87a7044e079c3848201136500ce033802303d20ff447d8033093a146c2f58039014a0e2409f807b14162e740db808509d201840438a56827f120c24281b6814b0ff43b384cd123608dc09b841700fe08a201cc3fd004612742f5851b07921c6c3cd8227027e0e243b384cd099228e448d819b04b6105c1858579014900ce01189b10066147447d806700460ff4126803903f222a40088013094e) (q (ReplayFast.packedGroup 6 0x1a9415a847d002e146c0db40258abe1ccc24f802500b6100c4ec83b703b20ad400b851b039e06b2012c72b011e0094044801701460be2044c1550436127c2f5851b07fa0222047c55f0e6601cc395855d093e16a406982f9002e146c09e85eb088203c42ce8349011d00962af8733093e02a41fe80170a3603f42238539004903f623e8479087603c60048949035902a62af87330e56112435281d10a7200240788017125a02a417c40f1802605f408e40a980e6008c2ad80a900fe1974064c10f0fed01ce03980c9006d01ce039872b01ae008c2af873308fa11e400481b101e20edc0868b5301fa2264435841f05f2216a07ec07308fa11e439580d70abe1ccc00480f1076e04340d88b530ab617f444b8869083e0be442c40f181e22e0c22440f181062c7c47b40c98e56035c2af83fd123611241db853b021a0b445a9872080e71cac06b807304de03f4011855b0aa6157c06487270aba07f432883e280e71cac06b82b1021a157c15980f100b601cc07d8405028103c61598b93076a112c07880dd00a20e1c02d410d844a089a04ec09d051503b632081f4817f125424d847f042102f605082a5007603444cc80cd021a02f405f876d043a0e2c56e80ed048902f606682a51332043405e80be839b028414641c383520bbc28087070c2106a630a84710e4905de2478998806706a4295864b0bf605dc01941a9806600c4257852f006617e40bbc2ad05460be428e8453130900ce0bb82ad038500c622b80af0066005c01180310352190448685f712aa0aac03d41a9806605de0118031170e23fa019c033090d054e07c81d3047e0bfa019c0750065012e025802316b62e2403ac64103ea00da025c30f035201d4316804b02a605dc17e82f682f30ab41144177861e06a403a862d0096066c0a9c627127e05dc198800880eb2824446404b83520c3c057862d010222044028153061e012c3f881a900ea20bc132830f00961fc40d4862d151203640bc825305aa25d443b854b039901d63168ad512ce0c7c1e9807482a72204429815310ee218c0f5857f04a6152c587884083d70c3c0d4862d134a18940cdc32f05ed020610f832d033618941f886290b5a0f2c0f8858905a60bc404080e083530a4444741798c82054a0abc313045904be21587c0823f080c1f281ea82172544085411b82361edc10587b28237046c13f827b0f9d046e3f482830f91042e1a280f7025d036605782f30bed02be46c80af0c7e0364085881314522eaa085c0d9015e055c31f8a290c0e0c7442e40d982ae047a057c2c501b202bc18840d9858a036408d83110a5620dc3e987ff104e212c1cb810b11b2204206cc11b0622147c42886f102360c4428f8851015f02bc295803b0e261db406c40af815e0c4428f863f0636046c2b58850815f0c6c31f856b02360c4429588370fa61ffc3dd80af1095046e0bc8333066e0c44295803b055606a41b3811b06190cce19983378ada0362199c63f121d0c7621287be86370364162c15711b2001c18741958d3e2354344869b0d8605bc5918149032a0e8c531411f8636203a06cc63f02ae036408f846714220c3a06cc8d902ae0c442958713178e0b1406c831b8c0e20ea162c607109903663ef841d01b220a20abc3110a3e18fc2eb8016823f18fc16286fc8187237c0618157023d0c4631f85f281870c4417b80c2861f206c303886c80b31e243a3805881ef0d1402680f716210c36096835a83e7230c088807303e5005600a8300836b086c10e805a816f1c0c0b64003816e156c461890b000603f40da41dd8ae2077217bc47f05ed0c2e1528a788607127c2a98a308603127c2ad890b0c2203f402881d3033a29ea00ac5610c2223941e7801485ef12040044227844e016a161c0130952285a087c82309620c0c161849f045613241c5830111360bdc22e8a41021e2992180c60110450b0e180849f08120c2c26484cb07160e240ac815100a2016c04c82c308250c2e41184b10607258c300889a8603208c1fe8a2685ef127c26484cb0b7a1d64100c63707d6150a0dfc22b10fe06fc17b83fd04020c04181896311350c0e11582f707fa21ca180c1b3093e1324170863714a506fe115887f04b60c0450c894d044e06fc02d430187fa08040a884d716510bde24f8a19129a28e4113838900b50bae04784e9142e2e741c642e98c8228a2173c4f10b060f642dd405f80c6017a171c65706fa1962170c5e50a860fac2a342cf8a8615241e383b8854f0ca415342cd813e03f420942c783fe14240c842c587ae18fc23788c4819b0a9405080cc858711a442d42bf878a2c8215ec331065e002203ac1fd0c8601d215ac25f0826296404c805a85672764468805a8563100c48f426f83661de2130c65f15fd097e2328ab884a312941e38b2104a10956202840300b5094629c84e4849b034c2244235894a2ab2102c6050c0e21ac011885c83d7081424841e981420a7a0e5c91b130d06fe2f481ea837300a401582510e85069e576863512c20626004847f15c9054e126872d08da0bc430a41358b6e0d3a095c0070c82044416a800d026a1a3c215880f0256209209ac97315561fea095c8b508561ff41378838823f0cd400441118c2a11b4392410794221c0c2aa86130392115c2c688df019f05b42a1854508d612ac1dc407d876218941f8862680bf) (ReplayFast.packedGroup 6 0x542fb890d0642188c3138ae106a6080a039c01d034e18d423f8aed10821f04212893a803b005431a890d0642071c069808f00e603cc24f83b116e20bdc0854015802a18d400e85930b4e1694074806385ee00240318950803b005431a85d101d6189c0fb801d0b2e173422f8008803b18d42fb85d1002a007429882a90216018c08f40eb802a0bdc2d1804a802b18d42fb85d102020054154853101d6023c02540158c6a17440808103020e14ac0c6801b0046042400a883a8213081401186070639041e31a85d1020e040408180230a6202bc4f78206820f18d4039804a820718940cd86228203078c02540eb864a0c9c00482f707ee0d544d140c787ae10640638208802b012c30380d30035000e001801481d318d417e817c81c7181400d40cf894a087c4be840701c2294c0d9815f033e00245a7896c816f2e6442c40b58c9628a2008c0110226003a008cc0b02260042049c64501d102463208b24811b0a3c10b87291452073456f803b03a603444cc805106ba1904182407380e6023a03bc4a100b501660d48237118500762e8863512d1006e00e801b003f0624187401d9042300c01189ee80370074003880d00b2208c3188107030e2c9440e87f90fce006c40f861103c602dc2358467103215fc1808811102e04ac47387b512ea1f3200dc059104618c40118007003a01dc381846b0036205c24f890b016e07240e985a10a8e06741dc401b80ee119c4088059104618c40038107103a203459287e7030e1fe4132870f0f121d1c08188a50dc61ba437586c30d2223543318091022202dc16a857f0b36168c2d0845111b6206435e8147011a135400d801f020209cc33683990ca501de02c8823003a05b202cc81508ae007460c881f00ee191402c4077803a077c40a401d800e00740c38823102a01dc40f864105d226fc2994077803a061c411855500b302c4553401d901a19d4071855b102e15542a587f900ee207c08181c5003a18c404980b4803b207440688a50dc61b0c25986eb0cc61b8445a86f50dd21b744c187f90f121d1c41181e10162016418a81bd102204241ed8383003902d62a5855b102e01dc40f81030ff207142aa881d101a229437186c309661b8445a86e911aa1b744c1867501c61e243a38b250fce052c067882306f6206440982e7016a00741df89130afe02da067c0b101d501de40686750ac61c0c2ad88170aaa20742a5864102222c9416a80f901ea1f9c067808f1046078440a807705f21f344088017025605e43da40cf867202dc3108494816f008c4f78821020e203405b854b0ab619d4071862501270c24409802313de20840c387f9102e044416a881d164a1f9c049881f03c606343da80d902562042049c2650e1e1e243a38103114a260c37186e10dd6052c36188b50cc602d4467823b069602cc04981570cf502de0888023016e072459f80ce8207142c40740eb8c0a2a9a058c605103a18645c488150cba0ff422e80070162185c081849f01d6054c14f410388ba185c16a8007101a0ff440b850514822cdc09883af04fa040a098c08b166e236c1d781038e1a1f9a058c007101a152c0058675102e24b428287b5050e229437186c309660de424340598cba205422b86191712173c189861b0686072c3f3865d102a115c30c8b89038a092c40e8a15062e12940b888170282229437186c3032a1bac33185050b0e0c4c38787890e8e04c433f868100b21ebc05881030b8e055a0b8c0eb14ca051416a822d0b721142098c5810626141445286e30dc21bac36188b50cc626543d78131122e05c20e5c65d102a115c30c8b89038a092c38787890e8e15b4003881d101a078450a8b31094a15fc2c3863d0a96001433a881701c6141445289830dc61ba437086eb0d861b7445a866309660c544ca81bd06f204c415b8811117a0e0c058801c838b09c4003880c837f06d412341ad845e055407041958aa2052c459418980462e220c3c63100e62b9c0bec2f70c4d055e25a84b3028e0b8a0a0c89f0c32078430288e3103a205c3fc88a5116e08ea09ec0e10bd5047613681868103008c040410f84ca055a06fc02301bd03fe287819481fb038415a40fb8592043207bc21f054d03861ff80f681370884070405b8136016a04bc09700b5025604a805a81bb037402d40f78802016a070c22300b5004600880e0801f003c07040f3806a14a42e84099806a14a404c40f1837e032201ac55b001600d459440d5838a226a01ac635011e01cc01a40a9825202fa039cae7066a062201ac0d3011e069c31a800b0e5615742a9849f00fa00d4094803b01ee02fc17b84810c4203ec0f78549019608541dc4035806a069c31a82ae806b157c395855b0aa601cc05485e9042e086410d8981034e03fc01a8469056900d601a87bd10ca2004434886110261f54563882881a718d40478331065e0622054c0730e5615742a9809909860b7c2f88b8d017e03d4079824681331744039408f8c6a189c31285a305ed022646989fb00b501ce2ad8b2900171cac0128089125a0982002c08900e6157c399872b093e0ff43528005049a03c2002c55f0e660ff4352807303a214ec005817d0822127c00284c7027a050a039c55f00e61cac044808f00b6026417c408f87fa0edc1c481ca81132374012c55f0e661cac24f8025001e004420280d5088a)))) (q (q (ReplayFast.packedGroup 6 0x16c252805700aa014c020803d007e027438f80d7017603ec04a809081f70b54036806b0d12180435787890aea1a4c18482e50f1609e41a340d780b6000c3d48a3f02460dc408686010f1102ee02d858b00061ea425286010f120b4409185430dfe035c1284091829201b403481930a1e1e3203ec781094a062c02b805500a6010401e803f0eb2024438f816302ca04cc0ea80bb00fa1e8a05dc0030f52016c252806d00de153428484e70afe16fc059cac10db502762a981008123062c3ac805b013a02444d087a281231e040c58759013a051400187a900b6129404887a5146e139c2cd8106813b131c25280b30046009445f8547013a0ff45d3409d81060272059c4a50a86151c2ce8636813b18143c440918502002628980090ee901c62f7800992220662001c0710f3a129402d855b0316000c3d280090122250c00e87048123135c0ee855b099216f41e18ba70e0e1c32004c18b00b601c43ce84a50ab6132426b80b30eb210bc4f185430a8e02ec2cf83c30c0a00243c4845708fa03ec15c874080e3016c04e87a512b202743d2809100e1037e02d84a500da01a435686af0d0e1b7407e407180b6001c3c580710f46142425884a5031601b4037878101561a1434486870d221abc36d87650b0a170c2e0878905aa152c2bf81ab0c2e13942a086a7057d027603887a30a1212c40c5806d00de04443c58113013a17bc37486eb0dba1a2433185c30b8202ac2a580df0c250276144827505021dec3c28781013a0bd43924113822219243c5411180e21e8c284805b094a01b40348285114a1ba436e868901fb1704490819680e3016c0c580af0f4a143403886470f160a1402d806d00d217bc06cc6e90d12065c04ac167046901c6252858b0aaa150c2a085dd0bb6079c0f283c1041e1aec14b405b831603f4085805b0f4a001c32080910f16046c51487cb0f01016e08580fd04c6016c252818b050a0a2413a82810f161dec3c2878105ea0a2c0388217048219d41918161012a036426f821282171ea408480f681fb036c3d280fd01221ea4084c015020f17f400240fd8316036c3d2851f0f4600fc020805300aa015c01e805b0e3e13bc25280ab0d0e1b6c07e87a9020e01b403785c10b8615fc2a585431832072438141078c82044207ec06d00de2a5a07bc0db0f49037e03582d505ea04d43c540d9894a13b4580825c812b1294270817f0302025400483b30a81016e3c6851b01b21e92027c6030eb500ce02d8412804b21241608005976e001407b888e800b00cc43f8005004a223a002c00508a6013c083888e809f05440ac80fc806714741fe8453000a12c40198a830d4a2fbc33e800910d604242a58a5301bd004e009804e820f127c4d34101894a01f207cc78d0f2a10943bd40f3860619a2078c0150f59036e3c680d988461e52065c2551702281c22440a381461cb2064c45301b611f44b840b3893e135c2ad8759099208042a34083821a17aa039c3ff0826104404f8675027100de0508072800b212400088950c962edc0028937017a095a002c8490fc6000444a8905110e140c057889b0c961fdc481852510fe0524435839703f21f1c514880b0166281441a86cd0d222af2000cbb70b6a223c000887f0006226c065864f106a00dc3fb82dd0fc609e400281ff093e03c401a80d9028a1d64099813701062df4064822d0be21b7a041c13714a6150c1f585b103ee2464565808281e31fdc43f851b01e103660028013111e000443f849f134e133c1c580d90366040206cc00110fe16d4447849f099e0e2c06584cb0be2146c4d380050026193c0018b7d044204040d7813b04b2097408c833c806f0014065864f111e000443f8003093e212401b81550436132c2f8836104820364050825681b3127c267801314f62e9c5298304806f223c000887f109200d4395830b03f60362002c88f000221fc0018037006a00145944037911e000443f8003159a300c0798b29006e114c010809681e72ca417c803681cb25f410f89fb01c206cc08082e101e5032e000887f176e223c00185f300fe2ca2059c849144a2b42001c6410d32000a000c88f10921f8c28a803b0e621ddc083889b0c820034003811103e6006c41a82d50fee07fc0a482790eca1a5434786910d8e1a2445a86650d56076c4a981910f8e0ba440581e110d625dc0b4816b068e02b405981210196194c00080f90cf21a3417f8991037603940d2814c820f21243f185150a9a041a084c379096221240d8820d0afe167c5868886820f1824258888f109227fc594803707fa114c352851d06f22a0c43584b3024e1b040048901036208342bf859f09ea221a080c5430a8e0fac1dc40f7802a289c594801b0c82070a079c17b01d103ae0fa801681d30b2c1958329001103663e3842b10b5031e32085f708ce019c54480c701b1023e10f88a3011d034e4c68884811f0ff44be8a710566037407b84490efa0024499853e801b1904006407d8b16150a039c07302ba1c8420a8243071206d2039c24500e6092203bc6d1006d017610b805c80e7179c08a81b4803b1c1c17d801c80c7128c03b401d88e21c1c396815d003a091c2f381b50712133a00ec70702ba11c4396840f099e0eec03b40158096005431a801d145217dc155890d0642034c04780f3093e01f45b88062803b007403981a70c6a) (ReplayFast.packedGroup 6 0xa644fc80030a3e00ec0108045042e017405081cd019a03444cc80570ed20584008848f07fe0b4c20c819f04720b8444640218006005444d80e3111a087c06784a50afa27f409e80770366262200bca9500032a6400080bd10661f84404888502de005444d800310fa1fd454080ff108d000600b8015113620243f0800310fa02f428f87f50542224c00085e50bd20ff407083ff111a2a6441981ff16e6043c0d982d500920dfc02f82ce80032a6440480bd0fea1f8413380170a3e224c001887d0542005444d80c1106603540ff810f05b60084342869b0d561be4163834d020a21a423b8000804313bc001866f10f9005e2fc82a50be6098c37280170c96224a00bc003002a03542da823d111a02e402584a50a3a114c1fe80c90d4a020c1b480ee8007005444d806b1066000c28d849d17860c844498307061627e412d87f505d628dc40480d50fc2059c1c481ff0c0619cc02a887105ae295c03b8820800722345e18099093e0054001802707fa00842f5810d1769000e42388850642224c27d806b002a005c06a8809106621a444d83070006096c3f04017802a2ed40358869108e005c20e8425138a21643e280370069005e00b851d004e0ff41c4808f14da00aa035c01516522f0c03f8924806b00d44464069809e022c2f2840d099e185c0a282d5046617ba032c5e50825018e00a804a80c31814002404b800a012c594800d1029017604680bc806b127c01a80e480b7001c445405782ee25ba01bc2a5014200dc1b080e080ab019403081b680a718345308674809f106420a870707760382004c5e9001100f60a984ce805b12b42a3402b81ba032a014c04b1115000e2c0816f04da19840e08b310df61a7446640018006000408e402788a6005a005c63103ae119c4eb81e908220b3445582fe80031d3c000876f08461d5a000c74f0eae00043b1802b004e002c01e84250e6e2a6402987290e961cec0ff80290d06262c0c9827904da051439f81cd0e8500a63ab84250e6e002c54c874b002a1ddc01588b5005211d43ad80450e7e2a043a182e9009d00a635b8757005200b420d404f802a013c3bb4053802a1ddc2778797009f17f43b9403d80021d8c482876a80171d5c20e875280031d5c0008777002a1dbc00584ff0e9d0006000804e801700043ad802b005200b4005876f007a106c35c88d509b10006000800b0edd000601187770002134c00b83fd08a6240c3b580530b020004015802d12de27e4372873f0e861d2c13281b90d3e235426e40538e6e10943a7400189a600ac01684ef00021d7c26c86cd0d861d3c20e875300a623843ad405380161dbc016802b09de136436986710052106c01ec475002a0012000c00b0ede1d3c292876b0a5213bc0158029005a0054000858109b61b4c338841d0ea601fc3ad84750835002e211874e8007042c06d87a500061e64076800a800703e401e80db0f4a000c3bf862d12e9010600e841707160e243b881be807f018c20b40099546053c070400381ee00243d48641000603ac3cc8015007b180c3d640098f2a00243d1805300aa00fc02b803d0082000c39184fd0f1a014c02a803f00ae00f40208723072e01a403780150f5a16042e086030db61e6435980170a3a0de41d3400980121e2c3c687950c9a1094512877a80130024141826d0ef602d43c2400980121e04001818b00b616143b082d505b20c243c4805d0f0a0c4c078405d843225ec5218133030a01940f680e880b700243c0805300aa00fc02b803d0082000c391806d00d21ab4343805b09de13dc3ce805d128a05143c2816f031d01760298055007e015c01e804101e5016e34386770f02014c02a803f00ae00f402080030e4601b4034806b0332065c0a2816702de1e1410b828f120e0914056808b018a1dec050800b8f1a1e4420e87948013014c02a803f00ae00f402080030e46062c115827905ba1614356868700121c7c27b80aa80131e8416e82790b0a1ab4343805300aa00fc02b803d0082000c3918303028a0664281878c8007015c02a8053008200f401f86690316016c005800304d21e943c6803b085210b43c8877b053a04b44cc400380b612943c5805d0f4a0a14001879d00121e8c2a98a49028a01c428b878c801301b4037851300121dd40a286e909961b742b9400380ba1e943c580030f5201b40378a330a1a1ba436e807d152e1e8a03ec06d0f1601743d2828500d2143402d80d91465017602d89050f46256404a800b120a1e8c00a87ad0f16016c00187a9094a037c2c2876105aa0b6418483130f120dfc3c2896b011201744fc80a71335002e00187a900da015c02a8053008200f4037803f01221e8c005871f0a9a14242e180030f521e0404887a3007e0104029805500ae00f4005871f0a121534059400b80fa000c3d4805b094a132c00585ff0f31025628a878c812301f40488a470f39024605d80950f02000c3d4805b094a062c11a81cf02ce04ec0c18091013a1e2c16e80d6813b000c3d4805b046a059c04886010f12087c34486e9094a0c640b9809d0f4a01dc149864d126a277400840d78d121abc13c85848177025403e878100ae01540298041007a00fc523871f03920b5402d806d00d608d40b3852101221a2435780bb0f5a29343c58279069d02ee00185fd0f5102761408ab2812b162c3c080030f52)) (q (ReplayFast.packedGroup 5 0x18c070815b08160e2c01581510afe01d403487f70fd21f9423a80468007005401280c100120004204805d0bde1b8437588b50cc600bc3fb8835101600840f0882313d20b5c33388db01ce264411880028043119c01089290cea0b5446d808b0826106403280e1150624e2017c015004a02c4016c467004201cc494867507ae180c013c06b007200765298096802b00942338015111e007400c860300b50076545815a80331044008838b09821c6200ac009000201742f786e30d86223c02e80090002119c3018063053e104404583790fe221dc00c84b2801300743b8846f004e00940048059005d002600e877108de00d401280a1004e0bec17682d50012017c02c8015083201945508a83005a07342de8054805b00dc5c4802d0a420b0c0588c1680b7018c02d841280bf11bc01c405b80c6005c0368410803b119c30b801d004a016605081e9007b016420c401d81460072013c77105da06b42b7838b004e00f420b405986da08e201ac02900b218c4002803503d201063018062806b010401a804c80ab180c4474009801207a2022c84900e2001201cc06308250066233854b0c2e00a416a80190c8a222446d8511108100662338aa48007000c00c400180720004022826b00b6008a01cc03900aa108c02f401780de045c00b406d940e26b45cf806c80ef12a4253809680eb029454987dc80e3108c0ad40458fde1954022401d835a007200dc32d0035003e217800e802f112400b406f8886005a036c445002d01ae1d7801680c70ff400b403188d6082200ec01d0061006e46c801a80c318bc061405f827e012a01cc2bb00990006000803880b7000402d405d8002021202bc00104ed01560008806809f0004448404d80022112025c00110cd01260008856808b00043f9404180021f0a01fc001110500ee000887a806f000429b402580020982011c023002e17fc01b4023804600942fe803780022a1a01ac001155100ce0118016800b001444c4031882e01041c584c70e1900ae2568a4e804f179400e838b007d0086026809f083201cc1c7401780c6005c437401581c224ac00a401b8c62061c08180810c4e169c17b40179076108c42e401581c200ca008c9b90826104404b809f0716128c043400182120002006c72d013e013a001c079049d0006000801b002a0182000c001001a2104001800d018e214a001c001000600340974003802a012c32085f7055625540578457006201d44bf8c19136e19d409481a10929000642380b7060e000c43e80010e52221400a83750a56034c4238869165213d428e85cb0d9900060088001145227e4001864b0a61004600b80011452) (q (ReplayFast.packedGroup 4 0x3d44db80be8007001400185650b91000e00280930052119c00180e11542004c2338a9d13561722002c00d000a010400680050002038c23380150096013c002804d08ce00ec012829f0822027c0058379007e1604586854b0052180c30b8139004e0f5a006c00d01620114008400d804a0044070800f0002119c004800d144201d402087f7111e156c5328a5300d20f0c1eb400d81c217a42f2829502ea054412c840b0752010c00684c103450046007800108ce00944dc829f0022104404d8097013e130426284bd00ae097c0a181c90c2d005600c8024801f000c031815b0c062fda001c02508ce002414f8411013e2a0c007801700aa19d449489b705fe0724001400f88ce00942088a83053e019c4e5805300e60072005c07712f90006233800102da275c00789ab05360094233816d007a002a007c467000205b431889d7001e19d42b080f5017d003e000863108ce05b4012800f0e5a15bc054400f801603842f4863108ce05b40eb8033001215dc03d89c1079a00c4248812508fe0bdc00782bd11d50006000809311b2007a000c001004a001401480e308ce00b4020801880072a0c4dd8546800300240008467002a000c53282d500421fdc42488950a22236c0458045082500862338025002a000c058855b14ca0024000801907ae) (ReplayFast.packedGroup 1 0x118001000e00a44e580070003000c0008049009a10740254003938e000600484670002000c03089d70036075c31889b700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h44 h53 h58 h59 h61 h64 h100 h107 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4067 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1191,(R u121 Z2100 121),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z405 65),(R Z4153 u53 53),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1390,(R u112 Z2418 112),Z3505⟩,⟨Z686,Z1529,Z2656,Z3898⟩,⟨Z942,Z1707,Z2811,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4088,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1257 121),(R u44 Z2227 44),Z3257⟩,⟨Z463,Z1415,(R u121 Z2522 121),Z3579⟩,⟨Z739,Z1565,Z2680,Z3926⟩,⟨Z998,(R (R Z1797 u100 100) u107 107),Z2846,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4108 u53 53) u100 100),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1317 u122 122),Z2320,(R u112 Z3302 112)⟩,⟨Z527,Z1462,Z2579,Z3775⟩,⟨(R u65 Z835 65),Z1586,(R Z2747 u125 125),Z3948⟩,⟨(R u6 Z1074 6),(R u70 Z1935 70),(R Z2884 u64 64),(R Z4027 u53 53)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4126 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1374 u123 123),Z2363,Z3335⟩,⟨(R Z628 u69 69),Z1508,Z2627,Z3858⟩,⟨Z894,Z1635,Z2787,Z3966⟩,⟨(R u7 Z1129 7),(R u71 Z1988 71),Z2910,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1198,Z2117,Z3158⟩,⟨⟨Z417,(R Z4158 u53 53),Z417,Z417⟩,Z1395,(R u112 Z2465 112),Z3512⟩,⟨(R u7 Z704 7),Z1534,Z2660,Z3906⟩,⟨Z949,Z1727,Z2815,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4092 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1263,(R u44 Z2237 44),(R Z3261 u125 125)⟩,⟨Z471,Z1419,(R u121 Z2529 121),Z3614⟩,⟨(R u112 Z778 112),Z1571,Z2688,(R Z3930 u53 53)⟩,⟨Z1035,Z1879,Z2853,Z4011⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4112 u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1321 u122 122),(R Z2327 u125 125),(R u112 Z3306 112)⟩,⟨Z574,Z1471,(R Z2588 u122 122),Z3783⟩,⟨Z860,(R Z1609 u64 64),(R Z2752 u125 125),Z3952⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),Z2888,Z4032⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4130 u107 107),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1378,(R u112 Z2368 112),Z3373⟩,⟨(R u6 Z650 6),Z1512,(R Z2644 u123 123),Z3862⟩,⟨Z900,(R u65 Z1670 65),Z2792,(R Z3970 u53 53)⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),(R u121 Z2944 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1212,(R (R Z2164 u108 108) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z440,Z4162,Z440,Z440⟩,Z1407,(R u112 (R Z2482 u108 108) 112),Z3564⟩,⟨(R u71 Z721 71),Z1540,Z2664,Z3912⟩,⟨Z973,(R Z1743 u100 100),Z2836,Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2303,(R u112 Z3293 112)⟩,⟨Z486,Z1423,Z2541,Z3619⟩,⟨(R u1 Z795 1),Z1576,(R Z2696 u100 100),Z3937⟩,⟨Z1045,Z1889,Z2857,Z4015⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4117,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1346 u25 25) u59 59),Z2348,Z3312⟩,⟨(R Z579 u108 108),(R Z1479 u125 125),(R Z2593 u122 122),Z3789⟩,⟨Z875,Z1617,Z2766,(R Z3956 u100 100)⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z2896,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4138,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1382,Z2374,Z3386⟩,⟨(R u70 Z668 70),Z1517,Z2648,Z3874⟩,⟨Z921,(R u65 Z1679 65),Z2797,Z3974⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),Z3096,(R Z4058 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4084,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1249 121),(R (R Z2169 u108 108) u122 122),Z3211⟩,⟨⟨Z454,Z4166,Z454,Z454⟩,Z1411,(R u112 (R Z2486 u108 108) 112),Z3572⟩,⟨(R u71 Z729 71),Z1561,Z2674,(R Z3919 u107 107)⟩,⟨Z977,Z1758,Z2841,Z3997⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4103 u100 100) u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1301,Z2311,(R u112 Z3298 112)⟩,⟨Z506,Z1456,(R Z2567 u58 58),Z3721⟩,⟨(R u65 Z828 65),Z1582,Z2729,Z3944⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),Z2866,(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4121,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1370 u123 123),(R u112 Z2359 112),Z3320⟩,⟨Z619,Z1485,(R (R Z2618 u49 49) u59 59),Z3826⟩,⟨Z884,Z1625,Z2783,(R Z3960 u107 107)⟩,⟨Z1105,(R u7 Z1965 7),Z2904,Z4042⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4149,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1386,(R u112 Z2410 112),Z3469⟩,⟨(R u70 Z676 70),Z1523,Z2652,Z3882⟩,⟨Z929,Z1693,Z2803,Z3978⟩,⟨Z1158,(R u112 Z2051 112),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,(R u121 Z2107 121),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z409 65),Z4155,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1392,Z2422,Z3508⟩,⟨(R u7 Z691 7),Z1530,Z2657,Z3901⟩,⟨Z945,Z1710,Z2812,Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4089,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1258 121),(R u44 Z2231 44),(R (R Z3258 u123 123) u125 125)⟩,⟨Z466,Z1416,(R u121 Z2523 121),Z3589⟩,⟨(R Z761 u48 48),Z1566,Z2682,Z3927⟩,⟨Z999,Z1803,Z2847,Z4007⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4109 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1318 u122 122),(R Z2323 u125 125),Z3303⟩,⟨(R u44 Z534 44),Z1465,Z2580,Z3776⟩,⟨Z840,Z1587,(R Z2748 u125 125),Z3949⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),(R Z2885 u64 64),Z4029⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4127 u53 53) u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2365,Z3339⟩,⟨Z633,Z1509,Z2630,Z3859⟩,⟨Z895,Z1636,Z2788,Z3967⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),Z2911,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,Z2148,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z421,(R Z4159 u53 53),Z421,Z421⟩,Z1402,(R u112 Z2469 112),Z3515⟩,⟨(R u71 Z714 71),Z1535,Z2661,Z3908⟩,⟨Z951,Z1736,Z2833,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1269,(R u44 Z2238 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z472,Z1420,(R u121 Z2531 121),Z3615⟩,⟨(R u112 Z781 112),Z1572,Z2691,Z3932⟩,⟨Z1039,Z1880,Z2854,Z4012⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4113 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1322,(R Z2328 u125 125),(R u112 Z3307 112)⟩,⟨(R Z575 u108 108),(R Z1476 u125 125),(R Z2589 u122 122),Z3784⟩,⟨Z863,(R Z1610 u64 64),Z2753,Z3953⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),Z2890,Z4033⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4131 u107 107),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1379,(R u112 Z2369 112),Z3378⟩,⟨(R u70 Z661 70),Z1513,(R Z2645 u123 123),Z3864⟩,⟨Z903,(R u65 Z1673 65),Z2793,Z3971⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4080 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1213,(R (R Z2166 u108 108) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z443,Z4163,Z443,Z443⟩,Z1408,(R u112 (R Z2483 u108 108) 112),Z3566⟩,⟨(R u71 Z723 71),Z1541,Z2665,Z3914⟩,⟨Z974,Z1744,Z2837,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1295 u58 58),Z2304,Z3295⟩,⟨Z490,Z1428,(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨(R u65 Z821 65),Z1578,(R Z2697 u100 100),Z3938⟩,⟨Z1048,Z1890,Z2858,Z4016⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4118 u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1349,(R u112 Z2356 112),Z3317⟩,⟨Z610,(R Z1480 u125 125),Z2594,Z3791⟩,⟨Z878,Z1619,Z2780,Z3957⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),Z2897,Z4037⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4139,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,Z2382,Z3388⟩,⟨(R u70 Z670 70),Z1519,Z2649,Z3875⟩,⟨Z925,(R u65 Z1682 65),Z2800,Z3975⟩,⟨(R u71 Z1153 71),Z2005,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4085 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1251 121),(R (R Z2196 u41 41) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z457,Z4167,Z457,Z457⟩,Z1412,(R u112 (R Z2487 u108 108) 112),Z3574⟩,⟨(R u71 Z730 71),Z1562,Z2675,(R Z3920 u107 107)⟩,⟨Z979,Z1784,Z2843,Z3998⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4104 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1306,Z2313,Z3299⟩,⟨(R Z522 u107 107),Z1457,Z2568,Z3722⟩,⟨(R u65 Z830 65),Z1583,Z2736,Z3945⟩,⟨Z1057,(R Z1901 u69 69),(R Z2880 u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4122,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1371 u123 123),Z2360,Z3325⟩,⟨Z622,Z1493,(R Z2619 u59 59),Z3828⟩,⟨Z886,Z1626,Z2784,Z3961⟩,⟨(R u7 Z1116 7),(R u7 Z1967 7),Z2906,(R Z4043 u53 53)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4150,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1387,(R u112 Z2411 112),Z3470⟩,⟨(R u70 Z677 70),Z1525,Z2653,Z3883⟩,⟨Z935,Z1696,Z2804,Z3979⟩,⟨Z1172,(R Z2060 u100 100),(R (R Z3104 u108 108) u122 122),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1194,(R u121 Z2109 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z411 65),Z4156,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1393,Z2424,Z3509⟩,⟨(R u7 Z694 7),Z1531,Z2658,Z3902⟩,⟨Z947,Z1724,Z2813,Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4090 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1260 121),(R u44 Z2232 44),(R (R Z3259 u123 123) u125 125)⟩,⟨Z468,Z1417,(R u121 Z2525 121),Z3598⟩,⟨(R u112 Z772 112),Z1569,Z2684,Z3928⟩,⟨(R (R Z1027 u5 5) u53 53),(R u44 Z1814 44),Z2849,Z4009⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4110 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1319 u122 122),(R Z2325 u125 125),(R u112 Z3304 112)⟩,⟨Z548,Z1466,Z2583,Z3778⟩,⟨Z845,Z1589,(R Z2750 u125 125),Z3950⟩,⟨(R u70 Z1086 70),(R u70 Z1940 70),Z2886,Z4030⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4128 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1376,(R u112 Z2366 112),Z3341⟩,⟨(R u6 Z635 6),Z1510,(R Z2641 u123 123),Z3860⟩,⟨Z897,Z1637,Z2790,Z3968⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),(R u121 Z2942 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1204,Z2150,Z3198⟩,⟨⟨Z431,(R Z4160 u53 53),Z431,Z431⟩,Z1404,(R u112 Z2471 112),Z3524⟩,⟨(R u71 Z717 71),Z1538,Z2662,Z3910⟩,⟨Z952,(R Z1741 u100 100),Z2834,(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u44 Z2243 44),Z3291⟩,⟨Z474,Z1421,(R u121 Z2532 121),Z3616⟩,⟨(R u112 Z784 112),Z1573,(R Z2694 u100 100),Z3934⟩,⟨Z1041,Z1883,Z2855,Z4013⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4114,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1344 u25 25) u59 59),Z2329,Z3308⟩,⟨(R Z577 u108 108),(R Z1477 u125 125),(R Z2591 u122 122),Z3786⟩,⟨Z872,(R Z1612 u64 64),Z2764,Z3954⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),Z2891,Z4034⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4135 u53 53),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1380,(R u112 Z2371 112),Z3382⟩,⟨(R u70 Z664 70),Z1514,(R Z2646 u123 123),Z3866⟩,⟨Z905,(R u65 Z1675 65),Z2794,Z3972⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z3052,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1214,(R (R Z2167 u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z450,Z4164,Z450,Z450⟩,Z1409,(R u112 (R Z2484 u108 108) 112),Z3568⟩,⟨(R u71 Z726 71),Z1547,Z2666,(R Z3916 u100 100)⟩,⟨Z975,(R Z1745 u100 100),Z2839,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4101,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1296,Z2306,(R u112 Z3296 112)⟩,⟨Z493,(R Z1449 u25 25),(R (R Z2563 u49 49) u58 58),Z3654⟩,⟨(R u65 Z824 65),Z1579,(R Z2698 u100 100),Z3942⟩,⟨(R Z1051 u69 69),Z1892,Z2859,Z4018⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4119,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1350,(R u112 Z2357 112),Z3318⟩,⟨Z613,Z1481,(R (R Z2615 u49 49) u59 59),Z3792⟩,⟨Z880,Z1620,Z2781,Z3958⟩,⟨(R u70 Z1102 70),Z1952,Z2901,(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4147,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1384,Z2394,Z3413⟩,⟨(R u70 Z673 70),Z1520,Z2650,Z3880⟩,⟨Z926,(R u65 Z1684 65),Z2801,Z3976⟩,⟨(R u71 Z1155 71),Z2040,(R (R Z3100 u122 122) u123 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4086,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1252 121),(R u44 Z2225 44),Z3245⟩,⟨Z459,Z1413,(R u121 Z2516 121),Z3575⟩,⟨(R u71 Z732 71),Z1563,Z2677,Z3922⟩,⟨Z981,(R (R Z1794 u100 100) u107 107),Z2844,Z4001⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4106 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1307,Z2315,(R u112 Z3300 112)⟩,⟨(R Z524 u107 107),Z1459,Z2570,Z3756⟩,⟨(R u65 Z832 65),Z1584,Z2738,Z3946⟩,⟨(R u6 Z1069 6),Z1905,(R Z2881 u64 64),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4123 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1372 u123 123),Z2361,Z3331⟩,⟨Z625,Z1494,(R (R Z2620 u49 49) u59 59),Z3829⟩,⟨Z889,Z1629,Z2785,Z3962⟩,⟨(R u7 Z1120 7),(R u7 Z1977 7),Z2907,Z4044⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4151,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,(R u112 Z2412 112),Z3472⟩,⟨(R u70 Z679 70),Z1526,Z2654,Z3886⟩,⟨Z937,Z1699,Z2805,Z3980⟩,⟨Z1178,(R u121 Z2096 121),(R u61 (R u57 Z3106 57) 61),(R Z4065 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R Z2112 u107 107),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u65 Z412 65),Z4157,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1394,(R u112 Z2464 112),Z3510⟩,⟨(R u7 Z703 7),Z1533,Z2659,Z3904⟩,⟨Z948,Z1725,Z2814,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1261 121),(R u44 Z2233 44),(R (R Z3260 u123 123) u125 125)⟩,⟨Z469,Z1418,(R u121 Z2528 121),Z3603⟩,⟨(R u112 Z775 112),Z1570,Z2686,(R Z3929 u53 53)⟩,⟨Z1034,Z1822,Z2850,Z4010⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4111 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1320 u122 122),(R Z2326 u125 125),Z3305⟩,⟨Z565,Z1468,Z2586,Z3780⟩,⟨Z854,Z1608,(R Z2751 u125 125),Z3951⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),Z2887,Z4031⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4129 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1377,(R u112 Z2367 112),Z3372⟩,⟨(R u6 Z644 6),Z1511,(R Z2642 u123 123),Z3861⟩,⟨Z898,Z1638,Z2791,(R Z3969 u53 53)⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),(R u121 Z2943 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,Z2161,Z3204⟩,⟨⟨Z437,(R Z4161 u53 53),Z437,Z437⟩,Z1405,(R u112 Z2477 112),Z3563⟩,⟨(R u71 Z720 71),Z1539,Z2663,Z3911⟩,⟨Z972,(R Z1742 u100 100),Z2835,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4097 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2276,Z3292⟩,⟨Z484,Z1422,Z2537,Z3617⟩,⟨Z786,Z1575,Z2695,Z3936⟩,⟨Z1043,Z1886,Z2856,Z4014⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4116,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1345 u25 25) u59 59),Z2346,(R u112 Z3309 112)⟩,⟨(R Z578 u108 108),(R Z1478 u125 125),(R Z2592 u122 122),Z3787⟩,⟨Z873,(R Z1613 u64 64),Z2765,(R Z3955 u100 100)⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2892,Z4035⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4137,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1381,Z2372,Z3384⟩,⟨(R u70 Z667 70),Z1516,Z2647,Z3868⟩,⟨Z907,(R u65 Z1676 65),Z2796,Z3973⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z4053 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,(R u121 Z1246 121),(R Z2168 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z451,Z4165,Z451,Z451⟩,Z1410,(R u112 Z2485 112),Z3570⟩,⟨(R u71 Z727 71),Z1552,Z2667,Z3918⟩,⟨Z976,Z1754,Z2840,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z161,(R Z4102 u100 100),Z161,Z161⟩,Z1297,Z2309,Z3297⟩,⟨Z503,Z1455,(R (R Z2565 u49 49) u58 58),Z3716⟩,⟨(R u65 Z826 65),Z1581,(R Z2699 u100 100),Z3943⟩,⟨(R Z1053 u69 69),Z1895,Z2863,Z4019⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4120,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1359,(R u112 Z2358 112),Z3319⟩,⟨Z616,Z1482,(R (R Z2616 u49 49) u59 59),Z3823⟩,⟨Z882,Z1621,Z2782,(R Z3959 u107 107)⟩,⟨(R u70 Z1103 70),Z1958,Z2902,Z4041⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4148 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1385,Z2399,Z3434⟩,⟨(R u70 Z674 70),Z1522,Z2651,Z3881⟩,⟨Z928,Z1687,Z2802,Z3977⟩,⟨(R u71 Z1156 71),(R u112 Z2045 112),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4087,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1255 121),(R u44 Z2226 44),Z3246⟩,⟨Z460,Z1414,(R u121 Z2519 121),Z3577⟩,⟨Z735,Z1564,Z2678,Z3925⟩,⟨Z992,(R (R Z1796 u100 100) u107 107),Z2845,Z4003⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4107 u100 100),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1312,Z2317,Z3301⟩,⟨(R Z526 u107 107),Z1460,Z2573,Z3763⟩,⟨(R u65 Z834 65),Z1585,Z2745,Z3947⟩,⟨(R u6 Z1071 6),(R u6 Z1918 6),Z2882,Z4023⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4125 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1373 u123 123),Z2362,Z3333⟩,⟨(R Z627 u69 69),Z1505,Z2626,Z3830⟩,⟨Z892,Z1630,Z2786,Z3965⟩,⟨(R u7 Z1127 7),(R u7 Z1978 7),Z2909,Z4045⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4152,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1389,(R u112 Z2416 112),Z3500⟩,⟨Z682,Z1528,Z2655,Z3897⟩,⟨Z939,Z1701,Z2806,Z3981⟩,⟨Z1181,(R u121 Z2098 121),(R u61 (R u57 Z3111 57) 61),Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
