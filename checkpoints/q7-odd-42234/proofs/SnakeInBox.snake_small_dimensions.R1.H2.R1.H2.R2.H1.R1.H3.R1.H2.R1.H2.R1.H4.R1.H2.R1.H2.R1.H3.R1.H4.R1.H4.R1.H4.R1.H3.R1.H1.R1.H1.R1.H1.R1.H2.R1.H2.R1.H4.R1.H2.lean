import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 14362001415) (lf 3422855203) (lf 3422855203)) (lf 4228358193) (lf 68725718605901)) (node (node (lf 647175) (lf 3211559) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 126455112319016) (lf 97318121808009) (lf 97318121808009)) (lf 57729259987013) (lf 141302345490649)) (node (node (lf 1237015) (lf 3227987) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 52232641470487) (lf 7584211025))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418941878276) (lf 10200743953) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 53331750395977) (lf 7449960491)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 136903762043093) (lf 811091))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 15033171985) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295802051) (lf 53332690001951)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 401453) (lf 131954818023496) (lf 401453) (lf 401453)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608667668) (lf 8855446076609772716176) (lf 1639371844128178220)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 136904298930329) (lf 140754200232120))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12349390998) (lf 1531274456545771588) (lf 7449927759)) (node (node (lf 6509830175) (lf 16912449541) (lf 6509830175) (lf 6509830175)) (lf 1135011022429913260) (lf 12765570287405265141786) (lf 140754468700348)))) (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 15033171975) (lf 6644097059) (lf 6644097059)) (lf 4094042145) (lf 53332555767837)) (node (node (lf 9961593105864873607174) (lf 3375401) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101424440460528091144) (lf 141302345474257)) (node (node (lf 10256524826167014998022) (lf 3473749) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288703017) (lf 136355548954736) (lf 3288703017) (lf 3288703017)) (lf 16040730831) (lf 16175145129)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 1540278906820018198) (lf 132507192074449))) (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 11611185315) (lf 12080021521) (lf 11611185315) (lf 11611185315)) (lf 111063963566275) (lf 139103322218701)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 13060772241828601151522)) (node (node (lf 31338296188949) (lf 3244381) (lf 31338296188949) (lf 31338296188949)) (lf 11289668610479358230546) (lf 101553310987325458780586000) (lf 61030076801099)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 12819341499) (lf 123709622509721) (lf 2039929))) (node (node (node (lf 79791760533807327459983364) (lf 3211543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 15704342545) (lf 127005338443943) (lf 127005338443943)) (lf 14295867589) (lf 6376087639)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 1053962173263995074) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 3309923) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 5704933395) (lf 62129856929895)) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 9150593986187843240088) (lf 2072795))) (node (node (node (lf 1286289) (lf 3522845) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 126454038577176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007486189767) (lf 1843297)) (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 14832738501) (lf 66528037642313)) (node (node (lf 87421711769747) (lf 3375473) (lf 87421711769747) (lf 87421711769747)) (lf 3825639465) (lf 1531274456545656852) (lf 132507192090831)) (node (node (lf 6509830169) (lf 10200743943) (lf 6509830169) (lf 6509830169)) (lf 1564735) (lf 14967070923) (lf 770110)))) (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 1441185969377509408) (lf 68725718556701)) (node (node (lf 1302663) (lf 3506473) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 12101532530700077006856) (lf 141302345441441)) (node (node (lf 10671562903) (lf 3408215) (lf 10671562903) (lf 10671562903)) (lf 91882494582086001678942224) (lf 14966972615) (lf 136905372803273)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 1116994424494424216) (lf 122609976533143) (lf 141303419314385))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 12148088997) (lf 13422362641) (lf 12148088997) (lf 12148088997)) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443753096) (lf 15570862244)) (node (node (lf 10330428896601853558792) (lf 3277151) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 29140480991253) (lf 132506252353743) (lf 130857655943338)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 123709622493385) (lf 206716307046456))) (node (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 16643981329) (lf 15503515811) (lf 15503515811)) (lf 56629748359235) (lf 6376054815)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 630859) (lf 130857454854342)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 6107586627) (lf 62129856897071)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 1794139) (lf 1794235))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 138548666662936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044291) (lf 1585320401457348688)) (node (node (lf 99516339658901) (lf 3539273) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (lf 5436465223) (lf 16175145191)) (node (node (lf 120407060603027) (lf 3506545) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 123705863954585) (lf 12080021511) (lf 123705863954585) (lf 123705863954585)) (lf 516143) (lf 999920078253801626) (lf 141304224751857)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 16643981319) (lf 29139809902627) (lf 29139809902627)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 128654940913716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 110514274869385) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3539287) (lf 118208171532435) (lf 118208171532435)) (lf 797232803100295312) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 999917878962077846) (lf 1153054011731804336))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 14362001425) (lf 25841275035683) (lf 25841275035683)) (lf 117111478853827) (lf 1826911)) (node (node (lf 5570207763) (lf 3440955) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 61029942616163)) (node (node (lf 101715094462613) (lf 3408225) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782372) (lf 132506252353737) (lf 8389484621)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 119311307448473) (lf 141303956054201))) (node (node (node (lf 630801) (lf 3490073) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 50029725442067) (lf 3457387) (lf 50029725442067) (lf 50029725442067)) (lf 12416508055) (lf 51132995625029) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 52232909840411) (lf 208915598639164))) (node (node (node (lf 385041) (lf 3195173) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 8486466154191170060422) (lf 1585320401323032608)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 118761551593620) (lf 1080995317913600174)) (node (node (lf 1008894837821472912) (lf 13422362631) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 12819325103) (lf 53332555816989) (lf 141304157634800))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 14362402902) (lf 6644080675) (lf 6644080675)) (lf 4228358177) (lf 68725718605853)) (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 128654135607336) (lf 128105521160357) (lf 128105521160357)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719401) (lf 131957099724906) (lf 3288719401) (lf 3288719401)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 52232641372183) (lf 7584210993))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3539291) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 62127843418185) (lf 7181459531)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 119311441764505) (lf 811059))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 15033573472) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 136352864600136) (lf 4094009381) (lf 4094009381)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 119309428007061) (lf 3539297) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447589) (lf 5839167571) (lf 1639378441197944876)) (node (node (lf 86441664369572614550798358) (lf 14228168788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 136903761928345) (lf 136904768684216))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 117657945423896) (lf 57727649128485) (lf 57727649128485)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 83418980840616371454885892) (lf 3260743) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 138552827412566) (lf 7449468971) (lf 7449468971)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954029718) (lf 1531274456545771540) (lf 7449927727)) (node (node (lf 2214830105) (lf 16912523388) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 14967087323) (lf 7449862207)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 15033491552) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010416) (lf 68725987057741)) (node (node (lf 1302673) (lf 3408169) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754491495030974873608) (lf 141302345474209)) (node (node (lf 10256777031044682629126) (lf 3490133) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 138554572243056) (lf 62125695672361) (lf 62125695672361)) (lf 13893198023) (lf 16712016073)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 1540282755446259734) (lf 132507192074417))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 12148056227) (lf 12080783412) (lf 12148056227) (lf 12148056227)) (lf 1613893) (lf 139103322218653)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 15637979301)) (node (node (lf 84626873552489231146975240) (lf 3277149) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482805) (lf 101553901283135817486237712) (lf 61030076801067)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 136903762043081) (lf 25233924200))) (node (node (node (lf 79791760605864921497911300) (lf 3227927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503532199) (lf 15704662122) (lf 15503532199) (lf 15503532199)) (lf 7822338331541218279556) (lf 6376087631)) (node (node (lf 84672462880915) (lf 3473729) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 123159530176596) (lf 11611234469) (lf 11611234469)) (lf 1053962173398212802) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 6107619411) (lf 7584211051)) (node (node (lf 14966595743) (lf 14630821978) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 9150562459341049888920) (lf 2072763))) (node (node (node (lf 1417361) (lf 3522847) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 128653061865496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 131956025983066) (lf 11879702699) (lf 11879702699)) (lf 990906280989769924) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 3441009) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 87046200935750735069642768) (lf 10201653272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 122610245001371) (lf 7382745150)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 1441184869865881632) (lf 105180088500219139439820828)) (node (node (lf 1433735) (lf 3522857) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 16040714439) (lf 136905372803241)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 122060287959238) (lf 141303419314353))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 12148121765) (lf 13422960712) (lf 12148121765) (lf 12148121765)) (lf 11953832472922519257092) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979623499) (lf 1605796)) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538930286613) (lf 123709085556937) (lf 8389533803)) (node (node (lf 4228128799) (lf 11275378728) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 136904298930389) (lf 206716307046456))) (node (node (node (lf 7379454313395251101828) (lf 3408153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503581351) (lf 16644186232) (lf 15503581351) (lf 15503581351)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 46731190509587) (lf 3457347) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 6107586579) (lf 7584211023)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 52233044189211) (lf 138554170359994))) (node (node (node (lf 1679533) (lf 3326241) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 98967321215016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023109831) (lf 1585320401457348640)) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 128657893703776) (lf 11745452199) (lf 11745452199)) (lf 6376005711) (lf 16712016103)) (node (node (lf 102815008776339) (lf 3539313) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 120960776315076) (lf 131407411994799)) (node (node (lf 123705863938201) (lf 12080701492) (lf 123705863938201) (lf 123705863938201)) (lf 516127) (lf 1810525) (lf 141304224751841)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 131953475846196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 14429642899) (lf 3359067) (lf 14429642899) (lf 14429642899)) (lf 1080961229026328720) (lf 53331750412361) (lf 1925227)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 34638576050203) (lf 122060220711062) (lf 1085498367650955440))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 14362484822) (lf 56627600613411) (lf 56627600613411)) (lf 13490495683) (lf 53332690034775)) (node (node (lf 1812127763) (lf 3506491) (lf 1812127763) (lf 1812127763)) (node (lf 368683) (lf 123158724870216) (lf 368683) (lf 368683)) (lf 12175328513094859710530) (lf 61029808365639)) (node (node (lf 119307280507029) (lf 3440993) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782356) (lf 8265082710607389065360) (lf 8389484589)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 136903762026649) (lf 136904835801273))) (node (node (node (lf 237573) (lf 3522841) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 630853) (lf 1908841)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 51132995624981) (lf 61030076833839)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 12765570287955625001034) (lf 17249050845))) (node (node (node (lf 647185) (lf 3227941) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 120960574849172) (lf 1076488969238724782)) (node (node (lf 1335331) (lf 13422878792) (lf 1335331) (lf 1335331)) (lf 12819325087) (lf 51133398294605) (lf 141304157634784))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 4228325409) (lf 53332555767885)) (node (node (lf 647199) (lf 3260711) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 131952670539816) (lf 128104447385737) (lf 128104447385737)) (lf 57729796874309) (lf 123709890961617)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 14027448519) (lf 16712081641)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 1540282755446358086) (lf 62129856716849))) (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (node (lf 11342749859) (lf 11274616849) (lf 11342749859) (lf 11342749859)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 401425) (lf 3227955) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 7181459523)) (node (node (lf 31338296188951) (lf 3178845) (lf 31338296188951) (lf 31338296188951)) (lf 3959840803) (lf 62128917192781) (lf 7181459499)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 123709622509769) (lf 679987))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 15435874321) (lf 11342766243) (lf 11342766243)) (lf 13758963909) (lf 6510338079)) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 368677) (lf 138551887888456) (lf 368677) (lf 368677)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 119309428072601) (lf 3228003) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447573) (lf 6107603027) (lf 1639378441600598060)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 9150593986187843240136) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3391773) (lf 630829) (lf 630829)) (node (lf 57727112224777) (lf 119856968712216) (lf 57727112224777) (lf 57727112224777)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 10404369013426366930962) (lf 3309935) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12752044182) (lf 1531270608053633044) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 1187847) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429847708) (lf 14832853195) (lf 901214)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 15435874311) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969646010400) (lf 68725987057693)) (node (node (lf 1433745) (lf 3424553) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 109963242962996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532526851584983048) (lf 141302345441489)) (node (node (lf 10268893331) (lf 3539285) (lf 10268893331) (lf 10268893331)) (node (lf 7583703085) (lf 138555109113976) (lf 7583703085) (lf 7583703085)) (lf 14966972619) (lf 16712016041)) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 12617996332616565440534) (lf 141303419363537))) (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 1900740)) (node (node (lf 10330320810210796666888) (lf 3342685) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661834789) (lf 101553901350691461298487312) (lf 58830516477995)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 119311441666201) (lf 206716307046456))) (node (node (node (lf 110512261243017) (lf 3277079) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419427) (lf 16107044881) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 6376087583)) (node (node (lf 1220629) (lf 3506497) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 1679437) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 5839151171) (lf 7584211047)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 9150593986187843141784) (lf 1925339))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 89464347790445215167578120) (lf 131951596797976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 62129453998121)) (node (node (lf 120407194837147) (lf 3457393) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 121510599237781) (lf 132507192058063)) (node (node (lf 88521357631641) (lf 11274616839) (lf 88521357631641) (lf 88521357631641)) (lf 4228341791) (lf 14967070875) (lf 7382745150)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 16107044871) (lf 93469629776035) (lf 93469629776035)) (lf 1597507) (lf 123709890978005)) (node (node (lf 1695879) (lf 3162411) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 123157382692916) (lf 58827831894059) (lf 58827831894059)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 14429659287) (lf 3473751) (lf 14429659287) (lf 14429659287)) (lf 132503030849705) (lf 16040845519) (lf 132506789159081)) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399003) (lf 122060287959190) (lf 132506789224625))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 14227767313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11953868503918561476612) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 58829979639883) (lf 15570862244)) (node (node (lf 10330428900450345582600) (lf 3342687) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661720085) (lf 132505178579145) (lf 7584178253)) (node (node (lf 6375612447) (lf 12080021509) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 123709622493337) (lf 141303956185305))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 846773498580123812) (lf 138552693194836) (lf 846773498580123812) (lf 846773498580123812)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 50029859676187) (lf 3539303) (lf 50029859676187) (lf 50029859676187)) (lf 12819308711) (lf 102157552558725185994768402) (lf 7584210991)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 51133398278171) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3457315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 7449747535) (lf 15638257865)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 990910679573102740) (lf 1080995317913796814)) (node (node (lf 725166411895472272) (lf 12482723847) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 53332555817045) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 16912449543) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 136351522422836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119310502125705) (lf 9445746396616225063072)) (node (node (lf 14429708439) (lf 3391835) (lf 14429708439) (lf 14429708439)) (lf 1080961229026295952) (lf 62127843434569) (lf 7449960547)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 32439015923739) (lf 123709622509781) (lf 1153054011731607728))) (node (node (node (lf 1122439) (lf 3522835) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 6510338139)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 88520954929289) (lf 3473761) (lf 88520954929289) (lf 88520954929289)) (lf 11363446580124630417428) (lf 8855378520966094717072) (lf 8389533773)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 136904298930377) (lf 140754200363224))) (node (node (node (lf 368645) (lf 3162395) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 102264782405656) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 761933) (lf 66528037642343)) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (lf 12752191654) (lf 46734814781461) (lf 7449960527)) (node (node (lf 2214846489) (lf 16643981317) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 12765570287955625000986) (lf 17249050813))) (node (node (node (lf 253959) (lf 3309861) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 1646665) (lf 123710025212113)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622761) (lf 990910679573102740) (lf 1974385)) (node (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (lf 105015844126878) (lf 68725718605909) (lf 141304157569248))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 4228259873) (lf 68725987057749)) (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077023300) (lf 141302345474265)) (node (node (lf 47830836371475) (lf 3424597) (lf 47830836371475) (lf 47830836371475)) (node (lf 7583703087) (lf 138554169589866) (lf 7583703087) (lf 7583703087)) (lf 14966989007) (lf 16175145161)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 1540282755446358038) (lf 13577312605488242360368))) (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 11275477032) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 123709890928797)) (node (node (lf 663569) (lf 3309875) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 18143619751945) (lf 3195229) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 62128917192777) (lf 7181262891)) (node (node (lf 14832345237) (lf 139269) (lf 14832345237) (lf 14832345237)) (lf 11584834533905444192282) (lf 136904298930391) (lf 203416228479026))) (node (node (node (lf 79790579942186610048679940) (lf 3162391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745435815) (lf 15436226662) (lf 11745435815) (lf 11745435815)) (lf 14295834821) (lf 52232909938767)) (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 117661971955796) (lf 499757) (lf 499757)) (lf 1053962173398221003) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3260771) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 5704933443) (lf 1957999)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 8265118743802991411352) (lf 2072811))) (node (node (node (lf 9887797121271134814212) (lf 3490077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128457) (lf 123155503644696) (lf 57727649128457) (lf 57727649128457)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 57731273269289)) (node (node (lf 10404369013426501148690) (lf 3342703) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1515577) (lf 12544200348022960848916) (lf 132507192090855)) (node (node (lf 6509830173) (lf 1187975) (lf 6509830173) (lf 6509830173)) (lf 1135011022027194524) (lf 14832853147) (lf 901182)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 68725718556749)) (node (node (lf 1695889) (lf 3457321) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023240) (lf 123709622460577)) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (lf 7583703081) (lf 16040714443) (lf 15638012073)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 119311441649815) (lf 141303419363505))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 11611218085) (lf 12483436602) (lf 11611218085) (lf 11611218085)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769480) (lf 1900708)) (node (node (lf 10330428900450345598996) (lf 3244383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834773) (lf 123709085573321) (lf 13355938164155175485482)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 136903762043033) (lf 25233924152))) (node (node (node (lf 6198790635083801870468) (lf 3326231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 16107315312) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 6376054863)) (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 5839151123) (lf 62129856897103)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 9150593986187708924056) (lf 1925307))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 136349643374616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 138553095848026) (lf 12819243183) (lf 12819243183)) (lf 5436465227) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 123705863954589) (lf 11275395112) (lf 123705863954589) (lf 123705863954589)) (lf 516155) (lf 14698504347) (lf 7382745150)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 16107233392) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 10671546515) (lf 3490135) (lf 10671546515) (lf 10671546515)) (lf 132503030833321) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 33539064422427) (lf 118761685827734) (lf 1153054011731804368))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 58829979607107) (lf 1892455)) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (lf 93089501971846011145191444) (lf 132506252353741) (lf 7584178221)) (node (node (lf 2080595991) (lf 12080685108) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 136903762026697) (lf 141303956185273))) (node (node (node (lf 368657) (lf 3473689) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 16912621692) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 663629) (lf 1071984270166769830)) (node (node (lf 32437539397651) (lf 3391851) (lf 32437539397651) (lf 32437539397651)) (lf 12819308695) (lf 1744981) (lf 7449960551)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 52232909905947) (lf 8389369917))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 1585320401457250336)) (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 5302214727) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 120960776315028) (lf 1080995317913796782)) (node (node (lf 1008894837821505680) (lf 12483354682) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 68725987057755) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 16912539772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 138550545711156) (lf 96218878664867) (lf 96218878664867)) (lf 119311039013061) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 62128917192783) (lf 7449960523)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 119311441764553) (lf 1153054011328954544))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 14630920282) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13758931139) (lf 6510338135)) (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 119307817394327) (lf 3490145) (lf 119307817394327) (lf 119307817394327)) (lf 11363464594523139899412) (lf 8855446076609906966672) (lf 8389533741)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 123709622395033) (lf 140754200363192))) (node (node (node (lf 630789) (lf 3195163) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 109961363914776) (lf 57727649128487) (lf 57727649128487)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 62129454243913)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (lf 12752191638) (lf 51132995510293) (lf 7449960495)) (node (node (lf 53328528793625) (lf 16644087928) (lf 53328528793625) (lf 53328528793625)) (lf 851282596235411612) (lf 12765561280206010400794) (lf 16980353213))) (node (node (node (lf 385031) (lf 3162407) (lf 385031) (lf 385031)) (node (lf 101716705222821) (lf 123156577386536) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453701) (lf 141302345490653)) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 1761367) (lf 7584211049)) (node (node (lf 2885984291) (lf 14228185172) (lf 2885984291) (lf 2885984291)) (lf 4228358201) (lf 51133398294557) (lf 141303889133792))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d45db833896e3040400289b1046e2f0408081b7000a26c45e1823700b6269c00089a3176226d418f89b902c22dc442f84ed100e2e2a5e1c125000a26c411b81010052009c5dccbb117712f064ee838506c12efe3b18088916720744594bbd8e121aba5ddc5a716cd2ed65da8904977326d419e8bb791562ed640a8bb393061eba5d8c37d06c12ebe40d890a975b11342cb4bab92162ea64a088b0974f23a45d2c99712092e8e3a687e697430e2c3e14b9f888e1ad25cec23106952e5e35f8b8d96b226025bfc5f70fb1221622a86be901f23b419bc96f1311001611b8125036e040419b800504be203c44289dd172e13b411b805b134e00044d18b7f02c2217c5c6836497370f145ccc7cb13c12dfe5b789b516fe0c7c454881f116a0ebc5ca839e972f2dbc4da8b7113720ebc5bf88ab102a231c2058b9587d20d92442c6db046e1b944e886d30e8e22145bd8b8385ca1f9a5bec9810f5d2dee4d38003134602241208835110725fc44148858dca274436d82370dde26f436a846916e226e432783ef1705203e0028337046e04940db810100b6269c00089a3138a2dec4ee810b16de2124425884d136a201c405880f10be20d44428161063e2e44454881f116a2df404482e517270ebc1cf4b7d846e2dec4ee86db0006268c04382410dc21b9c4ec89bd03d216ac5b389cc96f71b945bd89d0800b0cdc11b8125036e040402d89a70052009400089a3000a27745be8273111620544558b7f137205845b8885f06ca13b45c6c80707d22e2e419808905ce1f9a5bfcb6f172226d25bec237080e0b645b789b500b6269c00089a316fe0224419880710be058418f840916fa2e1e1cf8b85903e22d25bfc4ed16e22e144dc4b71970e0d92002c125005200945c58005024a06dc02d89a7000600044d182d916e226e40b0885f100e20cc44087b3011209044c0881f121e2dfc3e889c8970f26a44d283fb07f202725b8c2d9000a0cdc09089a51352008c12b804f024a06dc02f805b134e00ac01380250002268c5c38089106220cc401880711f6217c3d98163130626242a588151032241447681e9061e27344ec852d092215944de89c10a7216c45b84b87836e2e3420384090f66260440f88b5121e252c1cf87a30f4a2e1a5c6c2d900b6000c00089a304822204403885f0f66058c4c0854b0c8e207c48788e38b0a13fc3f24005866e08dc09281b70202016c01480250002268c085884910962134403880b101e217c41a888511c6058400289dd16de26d45c888ab102a222c5c6827297230c7c5c7c029004e0cf25c6c237170b2dbc4da831f08122df440f8407116a10241cf4005938a269c01480251346001411e8089170a2e2e1398b6596ca223a5c2c7b31302260c4c4881f102a206445a890511da2d844de8407024226944d4802304ae013c0158027081207a4187839f139a27643d285a50a7215944e08b718e0e0e5e22384b0800b271411b802b005200940028003134627441208397010e0b644de846104e62d8e2468b5f8736224244dc6f30f790e76246839b903623ba1cbc46b16c50cde11b8125036e0404014802705be2d7c1cd839d072e226c5c28b710dca27745b789b5066e22ac40a88c708152e262db87bc96e306dc5af8397073a04940808b70970f116c2c285010d7d2e1644d81b705be2d7c1cb839d073608dc092810100b6269c001800113462744120888111062214403880b101e217c41a884d02c60224085864716e22e0e36d86d30e8e1fba5b8c029004e0094139888b111e205440c88ab13122dc25bdc6db0dde26f45bbc46b0da923864bf88e0913706dc16f8b5f072e0e741cd8237024a040402e805b134e000c00089a304be226c0b18b77138a152c5bd8b7d103e243c4ba8b7f011220cc403889705362e0634f87a696ff152c323845b0b092df60148027115226045b8c33716e226d25bdc2df134e000c4d182411106202c41a80890c8e1fa25bcc44d0da92dde16f805d134e000c00089a30afe042c424884b109a201c405880f112e20d4442829b011209043ac87e696eb15142b24b738b3e165a5b2c81913121ec25b1c6f50da92d365a688aa96c300ac0128b629137097c16f8237024a040402e89a70006268c42f8863100e203c41988491102226c044829b16ca26d45b0894b103e26045b8cb6f0f6627725b7c38106c12db60f4830f139a27645b5c5a716d31be45b3c7f70f792d960928029004e0cdc454881f12962d825b1c48d09e212425b0c0030002268c085824108b61a7c3ac86be96bf017402d80030002058414c886316bb258c44d4b5b863e0eec19c4b599342252a5abc73d0e7e019a5aac5a10b292d4e28982fd01392d463a48af0969f252c4d08888969b265c4c14b4b94ce036c54a4b4992de25425a3c0cd0ac52d065a0890e968b20544828562968703542b14b41903e240a59fc6b30d5a1c3411a4b3d903e243c2c24b3b8db61ef259cc6c1046e0d9259bc5ad0b2d2cd64198b3380ce201c4134b318e921b02400c80100252cbe00980671002263c4124b2d88d6164a595c013011220144c88832965320cc0444b27902e2662592c97513422602591c383029d2c8608a8596963f1b743d64b1d84961b5258dc2170d652c6622086b2962f111c3564b1581ea15e2589c6dd0f552c4654b86dd15352c3e56686dd15a1) (q (ReplayFast.packedGroup 6 0x181c2fa8c1113c131460148027004a2d5431c87c118be206442b88af026a1fa4201834118a1317e3de86db0b2e1134015802511da123462389bc98ab108c23b4b9b820231545cd87b917970fa41af4b9b98aa06f41f489c50202269c00089a307de0fc44dc810b17ee212c1b289b5101620d404484ed179631744e88bd3139a07a45cd8c4098bb1d843f24c5b8c72166a62ac9c5020200ac013802518aa169c2d085ab139a27044de81e9026a214c42a8857102a205c40c8905127623b42b4860713c21fc44ec85270cee122431c8c59889a166a62bc527092131564e281011715314e1c087c298a30e044da4c4f931a09bc449c81d1125310e383879a97a726a44d2825317a522364c3888c97a72f4c04e41b7964e1f62001c003036e310c4ee439580ea112435941b7800604040db83e917ee0e544da4b27964e22b21cac36b18820e541e28b99973226e2624c36706ea26c45ecc70d0f7d0e761ce8952900f2c9c48341b7820206dc00188071892313c1b3836b06ea26d44d88b6f04961efc4e8871317b1313e624836b06ea26d44d88b6f049627443f48bdb0c7e2732626c5b3180e2702606c24b0da530060158029004a2dbc1c082370f7e1b6c606826f180226f2624c025004e04d442a881711923122601cb6f046e300a625c63f0fd13126208805b134e00044d187e90fce193c32482dd181d311e38587bc900f000c4038c4386f2310a622c46b0da1310e013802518492f5e1258bb0900f016c0db80011346042c424880710be0584001810113ba2f5c1f4839517ee26d41b58c418052009c0128135068230fe616885297af277402d81b70002268c0858849100e217c0b18161138a000c0808bd6987b0be404e4c3b920e19e461cc81712752f5e61c839306d60dd44da89b117ae2f344e64c398056009c012813510a6215440a881711562414464893b172226d45b78bf705f230e461a85a70b4227344e085f50ad130e61c9840d076a27843f983fd139a075c31e8b550ce617d44e04c37902a231c2064c3587021f02619cc2d118d30be42c881b185d30c6321867709eb13d43f24c0d8052009436d8717181930be4c587ae985b265c4554c2b8dc61ec2614cb751392309e32a8594984b1ebc09a8c23931630864a08858983f1c443de4c1d88d61662363c7570d8d306e22185729833205c4c2485d931e217260bc985130e232260ac7171741304e3f485010fcd30463e489c8981f02240b188331773264442f44bd897a10a22c0c7530fc9000e0018125020216042038403177130261c28bf584d226c25dcc3e90052009c0128bb90f5e27745fb89b5068222ac40a888b04d226c41c2835e97730fa40148027004a2ee259dc3490d6516060f489cd1676000c09281010052009c5fa89dd0b0227846048c03136a303c1e28340981f00a401288ab1162205440d888b1216301c4e085b30f821ef41c286db181b09bc4d84c09939a1fdc4ec8bfb136a2dbc1c08c05076a26e43e7873313a92fee0148027078a0d045fd88aa980b1fdc4ec8029004a301460389c10b661f0c36d8c09136209bc1878c0b911e102c40c88ca9813092c5ed89d0980f00ac0138bf8980b24145fdc815118e1f9c3c1840a8b03040401480270b0230145fd89b4980b1fcc601c02b0052009c0128b6f07021f043df85b30b7a1b6c4e089bd0a8615944828815111623a41378c01891a26c422b824b13a12ffe118870f0d5d2ff6224807497f70d041d787cb137116063f9802b004e22c440d890b0b0226c41c287c10b6627045fcc5430ac91606458881b121622ac40a888b0fe600ac0148027004a09bc36d87e90f7a16042d9856513812fde1c0835e97eb2cec0f48125036e017c02d802b004e00043d78983102a24144ca87e90b0219242b289c902c6217440187d10f9224944dc89e10c262fce1da87d897e320644474bed887a15ca59dcbed16752fbe303856897db06dc02d800113460fbc0b0810b10be26444244beb97ca1eba5f4c4710b352f9e3d88be58fb22f7e4c18bd5932e26525dcc9831312205440c88ab111e0d0413489b513620df41af4b3b938a2ee44ee8003024a06dc080805b0002268c0858849100e217c59d816097a316843e14b6d870a2f8259dcbdf13622cec4e883930052009c01281e9139a2f444da831f067a22ac40a888b16da09a25e8c5a716de0e041af825317a92cee4d88b3b17a12f8e2d087c0967700a401380250b4e2f744da831f067a22ac40a888b17b62cec1374bdd87022f725efc38517be27445f0c24b06c12dd6015802716e92f7e1c281e9139a169c5eec7c117b71fdc5ecc7e70e9a27625ebc5a7070a2dbc1af824717ab0ff45e9c65d0b292f460f489cc979f16ac3de4bb9938a000c09281b70202016c00089a30216212442588071016217c41a8161177e2ee44e84bcd8c7a1fa25e0c1e9178227325e5c6390b292ee65dc89b1178e1b6c37789bd08d61b442cd87470c721fba5dcc24b176226d418f8029004e092c5dc4bc993621b945e3c029004a2d965b2826e866f0cdc4474bc58cc2166a5dfc9a713461fa43f38501177d2f0e015802713062054482856513822f062ce8b8b8b2a2dc631c87e8800b08c43574003824a06dc080800516e226c411b805b000600044d183e905ca08fc440880710be05841cc839506c60e144ee80291762) (ReplayFast.packedGroup 6 0x2c943d84cb984a21b6265bc2510da932d65218cb38f961f245178a3f119f0fbc5e6481d903a233a658c7570d7d32be31f87e4995b0e041a54cab8db61eaa654c54d1001329e3e48666994b15143e48a3e994717cc215857a9943151c2a48b2e993f03341a74c9d93ca26a404f80d101b22cba64dc7470f3532660f180d7025d20164c88804992f07a42094c9583ce2cd659a808889731cbc26884b899271d5c3604c9187160a3a647c81f13021eaa646c0d706752fe606d8bf899170db418f83af067132261258364904b20940334c87815e02b43cf4c85878a0db45f54c8397be1eba640c733149d31fe2a18c7d81b6158a401c3730f5d2006401880098f7115c2c24c798f56036c4c58baf0ac531de1e287d8966f036c19d496581121d9441c893312c90a4e14982970bba176c0ad815f096e12cc59748f3822a2cda3f5c3ef0fd50f8e4c788f287c30f8c03783e098eb092c1464c7389ca1ab2638c76f049e1b4a5eec47317b931be0b685f098db13a42254c6b88e21b442cd876f0eda047404e4c6998d22aec2d38ab698d316ac2de8ad898cf0dbc632c0450269318e3e4863d15d9315e23486d0989b168c2cb4c49888e16e458a4c47846e09ba614c36d0f5d301611286ae9807205449c8672980309141b04bfb98321eaa476c96f11d92fd64c487aa97df196c233859897bb1db43684bdb87d21fa25dfcbbf180d2f4e31d8672979311043564bc784561aba5e1c625088e15f25e0cba513052efe485881b8f5a206c4c54b9b846e1b4a5bdc4470af12d861c387c096830e343e049bd871a1efa1cec39d0d7d269e2d787c2934b08dc1b048b5878a2dfa455c9871225211e5a08584907726844874819805200943708125861e09ca000c12513ba0de40004023846e1b12001c4570d7d000609289dd0052009c3d78983102a22ac5b08025004e04944ee80010f5e262c40d8859026a07a44e68983102a241460389c11302207c45a8003024204044da802307d21fa43f3864913921f243e887cd13c226e44ea83b50e420e8a011c9a9134a008c1af836506fa08dc4d8804f178e1bac37786db13b226f42d88539072d0006080812513ba271400083730052009c01287af1306262c40a881b115621641a0833d026a100c3d281e917862732405c2311779000641d812513ba0de44da89c5020200ac01380250002268c3d789831312262c40a8819103624144768859026a076c0d881e902162734425880b106a2e6c4e88bbf138215a46148b750be616944e489bd0caa2dea41dc12513ba0de44da89c50202017c4d3802b004e009400089a30f5e260c4c4898b102a206440d890511da216409a81b103d2042c4e688471096200c40588fb106a2e6c4e88bbf138230a42d28681137a166c226848909ea20ec29644f589e613d25dfc1e9139a2f042ce83e90b2a0d9432d8bd297372efc1f4836506be08dc1be8bc8973318943f04b7b8b361a64226851909112db601580250dd2315a41dc02b004a1134235883b137923be015802717dd20ee374848c902f24d4409c089102620ea092c1250202205c4778c4892970eec1d048ef91de2fdc5b783e906ea26c412589d118a22f6c4e648ef86d626d2447c94b1342239a40bc101024a041440b88ef0052009c44781e9139a16cc4e08c03136a301c485881b11622d861a083c516c1223e0138025026a215c40c888f11da30044da8c4118c62d861d78b9891df2d840f489cd03b630d44da802b0052009c01287c10f7a311c1c286db137a26c45b682731116224440a881b11562414477834109220f1428c89e10d3a17cc312856913812db6187870513b12d860128027026a215c40c88ed111e00ac01487c10f7a311c1c286db137a26c45b0848d04de09cc181845716f5205e0148025173627343f987f713c2276440b8bdd136a2fdc5b7838116da0fa411b85b31382301460383ad081224141a58815111609a411889b097bb00a40138025078a0d045fd88ab07d2101c40a888b06be0d941c2823717e92db65fb83810f860fa45ee86f313a1205e3f989e1004e009409a885310aa215c40a881710322414464888f18c626d46268b6c98c70f146204b9b97361ee41af8c5187d2312a5cdc1e917353026444826e97370094013813510ae20644478855102e24ec464802916da26d462083c513c21fc44ec863f0fd219dc3f283e907e2100428f874d06be2dec6044b6d805200945fb8b6f07020fa411b87c3081a1b6c1d6826f069609ec4d84125938a04045cd812516da31225d6c3670f812db61b58b6d136a0fa45fb4b6d975a169c4e685a113821ed41b3836b06ea26d44d88b6f16da31444e84c61987615a262fc905132e24e2628c02b004e2e8c4ec87f113c2181c2b48905120e205440b893913321f9c33c87d90e8e14641d6879b04ea0d2a5d6c9a9134a0dac1ba89b513622fdc5b782470b2e165428881d701392e6e4e281011736169c2d089cd13822eb41f4802b0052009c01281e9026a214c5fb8815136a22ac482833d18231e942b24bad8b4e27342d089c10b5626f40158027004a2eb46088569120a205447487e90c7219bc62c8488975b00ac013802518bd2e6e08089c5173631444e08c47137a31844e687bd0db630a40158025120a20544748bad091931860158027004a07a462fc13510a6205448285691823))) (q (ReplayFast.packedGroup 6 0x265652b85a11a4a288c52181e9011a022c4f3808f132a30dc3e087c30ffa1c4c3888477003e09541ae87d107f930de03489ab13ce023c1c080f90af2358462a4995811a022c4d589e708e2008412887d1145e0ff45f983b507de0d744ca8367186d360634f8d7091d7261c4754d1b947601a40368d6f1b0636046c28d1b0c6d361e2cf8b2c9b0b34bc05780ab1b0e1a6c2d48d849b0f34bc3438595022a36166758a229b071ebc6c0ca570be6260c4cb899501762fcc3e88a2e99bb02bc0568cdc9aff062c3394d7d889a04042cd4d7b84621aca6bcca571aef35cc05d4d7594ae35ce3998d718f9a292a6b7c7c90175354e2938d3d83d219e268bc45719df161435f898596922452489c0af0152279c04784af096210e423d48598292288a318cbf317be1eb205dc0bb0c6201a403686330c6a295c4898d2f0be6354c5298985148e345c42c8a2b19de34f43d648598be634bc42c4d178db61b8c68b4859930a291c52980af01561a6c4f3808f0b26165408087f91a36216423b8707072d216621184630af228cc06680f50dc6288c3d6898b1282216409880451a8e1ab26b6c7cf05561cc26b5c3ad17c9261652980af01561a6c52b85930b2a11ac2388a33130a28ac6b586f10ff1261663b8999130e261467787ae9ad7295c52980af015a023403589ab13ce1fe468d8005144e1bbc3d68983132e26545f987d9145e0eb43e7879b0d5e1d1c11587e700420ab41f480c90755354e05780ab0d361fdc6a98b549ad31d1c3f34d6787d20d726a9ca4f1aa628bc5278d2b8e6634aa6b2c6f30da5354e1f787e70e8e1d3452386f30da60d643e14913947e28ec69780af017602ac034806d0c6218cc34d86491226294c696c7f71a5a293a69cc7cf145d244e034806d0c6202ec31a8a3f1476152c3248d3914661fa43f283ef0e8e28bc6b28987122626146a94d65947e28ec2a586490be6247c2ed871f1a5534e669c87e49ac31c2c1cb4d538f56161436d86e3089a1b445234d39872e1bd43838a470e9a293a68bc397146518c63ed8d3914a6354c05d8a3f1a5e02bc055806900da17cc34d8a430c62345c5278d61072e28cc31e8d0c872f02bc05483969ac31b6c6b08a470dea1bdc5198a27015e02ac34d8a430c7a341449d8987130a0ddc3d94d61815e02ac34d8a431abf1d3467b4d39817628fc69780af0156354452787c71496357c3798a470e92358469c4d63861e1e1a4b6c96f12d935863f9869a9abf02ec3ed87bc9aa7354c3e3808d011e1de26aec1511445356e3d58d59978215826abc6f5162d34ee22b8d051a7616126a9c747017628fc69780af0156354c69c4d558e0e2c5a6a9c7f50d35354605780ad0fe2344a6a5c6ad088e28ca69cca4319ef18f43f24ccf889a164a05dc06900da352c34380bb1476167431a8cf7199d2ea611886f70d61242e4858ba9067533de05780ad011a023c3e387790ef63376378879e999f02bc05687cb0f8e28bc525879d149e2e5e3a587df87de1f9a05dc0bb14a601b40348d4b0b6618d42de8a330b82288c51b8a3f0a961a1c2f98649172e28ac51185f307021efc66e87df199d2e5e06d8cbd19ba240c4d0890f0b0a113422b8a4716af343c36840bb947e192405d4835906a022242fc4570b111ca65cb87aa87332f7c3d540bb9a9628fc2a5868713ca027c4d485f319ee1ebc4c18981132e26844828995123a25dc48785db0bba1f943f485850b0e0ba427f81bd083e02ec04488331322217c41388f5073228dc3128a571a721f64527818516ad0e6665e85610306133c0b084bb07321ca43d34d4f8de21ab267bccf71a9601a403686350b6a35361bc8a229a9701a40368a43196618ca6a4c089106e258c42681089a8f1c245134cbb86f632ec5134d458dc6291a49fc941127d12a62548a329a87110435686c90851350637986ae9a7f0eec3ec4d3d9306205640a899518ed34ee41d89369a7302bc0568d378fca1d1c3ce4d3596b2264a699c0f502a134be6998a4f0c7202bc056808f01161f943a38d2f0f3934ce31c8d2d8fd234b41f78a2e9a631ba43d64d2f8cfe178c3314d2d998234ae3e78a4a9a5319cc3ec8d2797aa24e2692c0ab01520454691c387029d34863a48d1f8d3e1afa68ec1310202165a68dc0ab01520d9c1bc8a23022a168c0a74c4d822a313268cc4030ce5345e05780ad0f3934562d78b409a271c143cf4d1198ea289a687c7470fc934363748d0518721eaa685c46b0dfe16ac2574d098b561f0a683c0db0679341629386709a0733fc5234d01949e33fe3a687e4929f261c4a74cfd81b62ed65da856299df02ac054836706e633ba67dc7cb145d33e631c8cf78f9628bc67ac3ef0fd133ce08a8a2299e303342b34cef944633b608a814e99d70de43d74ce980d226ac08a811b01f5339e488899712ed300e601890499cb02ac054836706f2338e0a78a2299c30de40f487af0ce630e661c898499bf0eb43ec4cdd8a861c2c3798a33148e115c423c8471979336e187827099b31134254481f921e207c49b867299af07a43394cd586f63342669c83b1301334637787b0999f033406d834d1455206e40d8916999b207c4878586999702bc0568c9b99361f92664c5430ac1331e2938cc58c7619c2661c38518e933063a587e4997f0e2c3df4cbd8a86158a65dc0ad01520d9c63a4b258f4e) (q (ReplayFast.packedGroup 6 0x26cc49048c39376247204ec9cb123500f64d588c2805b00b401e4053805a014a027c02d009d014601680508093028402440478142011a025c0a10095012601a8048808f00d4023404b806a012a00cc0190139005e00b809c802b005404e4021942e00824baca03004125be4ff802092c7287c010495d941600824a4ca1b0041251e5098020928b27ec010494193e60082499c9eb0041249e5078020924327bc010491d93ee008248dca070041230e4f380208127024c010409181220082021c043004101060208020807b00f40104095812a008201fc03f0041019e46180668027230c0094873918621ca427c8c3109d022649980888d53258c354482b92c620aa408c963102120364b1880c91ef258c47b486592fe21922aac97f0aa90ca64bf8328901325fc404487b92fe21ea425c97f1095210e4bf8842922f26444ae49019322249a47ac99111e9225e4c8889690f3264443c48419322210244ac98f112921fe4c7887e90d7261c43548d3932e362a0cac997032923464cb891c916f265c45b4869934221a245ec9a11235070e46881c2906f234441b40c391a2030a453c8d11179216e468885a905f250441748a59282248243ac941122d10864b78420841b25bc10647a792fa1e9a435c9790f4d21a64ba87a690cf25ec3d346a9928e1aa2432c9450d5120f64a486a88aab24042aa442191a61082194c8a5065120e64538328841b21d410641c390d6070a0cac865032920de4348194905f219c0ca40c3907a030a044c839011120ae41b808880cf20bc03348299052019a408c82b00cd004e4088012901b203400948099012004a6fec6dd0db61b9454282310dc62e7c5604c6b803231aa6fdc7af15ed366e0218d9a99330dac64c46c78d3e1b1a6ccc0431b310c46052831083d7028c0f540e1804e0382071c02701c5087e014821e844300a4110421d80520872085c0370215042601b8108847f00e411f42418072090222ec03b08b9118601d846088bf00ec22f4433805610ca21ac02b086914a60538528809300940244047804a011a296c0a70a5914ae053852a8097009402540df804e037a6c4c70b1a1134962d78d2498db1bc46c44c55808631522a0c03318d911ee021847a88eb010c23a4479808611e223bc04308ed014e01e80528a7f02bc2a0453b815e14ea29ec0af0a7d03e6057853c805f00bc07c40fb805e03ea07ec02f01f90c660568318863b02b418e41f5815607d20fcc0ab03f1013e01e804e80a300f40284b5380862d4a08fc03f023d112e019844a81ff00bc07f431b815a0c6a0fbc0ab03ed09560208254846b00c411a4dc3805e370a6b7c4e11add37e638687c29bef07a41b5840c9beb01cc1f34b8188e61b624bbc99712ee2e026f9c7990a121e7a6f8c04d095d37be21186d492b325bc4ac4ded9b662b426f5cc190f5d37a6026815096f308dc5bc4de7867222b64c388ac92af19245644833932e255a413cddd0eba02244198991104e1cec39c80669bcb10ec2144de38a962b1a6f0c1910fb120c641880889a3f115c68f4ddf891e124420b84349bbb18346edc3cd0fb1376632287e89baf035c1e6833a9bab064419d482d80ce24cc4164dd38c9237462a585849b9f069c34a4dcd8bee2b226e5c6ad0856121a6e4c301051d371e3998ad4900b20140094c5b889a316c3f248d992fe23626e2c2170d69235e4c888d69b87031c0cc80fc9b831d1c6dfc44d0da136f63e782ac9b77111435a4db98eae1f926dbc43b0d5936d631c85929b671ccc5674db18e2e34226d7c7170f8536b62a58ac89b571f3c5674da9888a1ab246ec98f11b9369e125835c9b4b09441b24da38dc6115c3d58cd30b1535fe4cc893b0c1a35fc3ec4da18ca21fa26cfca7f15ea2aa418783ef08153676098812f03d229fc0228aba9b3711d428285130f3536661fd8b528c5718bc31680748c5318a431580749b2f17d46cac63d19c1364e038807307bd36460eb83fc9b1f0d3c1a581a501f536361da8aac9b1725dc3d34d8188fe19c21cec045073930f60208c3c983f16ac60f4c3f987e0cea6bcc2ef0f3935de2d085769063263c4184d6f884a1312673caed0b6e2ae2647c7a719ce1612487cc8f121d344e18f833899972e9c2b049059ade35e452780bb132a241430a8a430e0a332a640c79b12a31d1c65744a9815e02a422684570951241652b89951902291c05d8d2f015e02ac034806d0be628dc31b8d770d3617042de8a231466115c6898a4f0dbe24144a88d810d7d25463a48d70920b150c04689e7129a25444cb896f120a24542b18589019a036c0808a2b16de0e043df834f0e1a08ac12a4d13815e02b46894d778fee35dc5274c8181761f346404d89815e02b43b3879a9ac316dc6b04907930e241a640c6f3190226543de8d890fee332c5214d89949632046c489950176186452187bd0fe2293c643c74b195d32063798995190e1a1c5218c81199718fc6654c819ade295c6408a4a990f35bc5258c871b13293c3998a56932b02ec3e4899490ab261c42a4d1b861e10424caca3b1a36294c05d8d2f0be6265430a85a7146e16546928ce91446295c03580691b0628ac1c0834d1b0b1f441f24d83878a036c1b58c771332261c48388ad06761e942b149959476346c52980bb1a5e01a403685f30c6e16845aa85930236265261bc7050f85) (ReplayFast.packedGroup 6 0x2a5212dc25b076e2be453f89f315ee0dc45db8acb14fe2b941b885451d1e38045da8ae50c9a192c5658a7f06e2151406a8e909d1b19343258e591d193a4652089cd14120c7c3d78983174a234c2b0841d13f63a3635388051d1a2ca2700cacb15ca29fc7478e7f06e229044e68a09063e3a4419d83b91c013a465658ae514fe3a3c73f83711482273450480dd1c0315143d78983174a23442b085dd0bb61fa43f2815d099e13ec7004e8f94fe39fc52089cd141217ec2ff8b331d22192c3268e8e9d23290450487e90fca1f1c1fb83f515e61d745944e898ece1b424f9c25b076e2b2c572854514fe2be418f89f31d1233d47328a6701b63a4445488b110d22ebc2b2842b0f8e2bcc34f8af11d271bcc3564e918a8a0c7c19e82170f8e2bcc7488563120621a434f8d4115e13a4618f833b0772193432585fb14822734504831f067a086c5998e8f8f8e2ca45798e8d87ea3a2e3af87e69d130d9c1b787c10b5e299a743c6f30e0a3a16578874d15e93a0e21585649cfb10ac58d4e798846166a1dbc31f04b627cc73483b706e233d431e86450c862b244e48a05147a2bbc3d78983174a30b473c8b29106a39f44698e7f1d0215842b1841d01aa20241018c8a9d0318243028b329cff0dc471bc31f1c6d39f65648a051392151c2a488090432322a1dbc3b71ceb233c57743b7863e33d431e86450c862b244e48a05147a2bb473c8b29106a20c446b884b1cca29941b780db1cea0edc63e890d11660ebc19d43b781b60dbc18f866d0c12181441283b704360d0445488b110d22ebc610856518ce10742194e758c86191431e86390f42151c2a48a051392201410c831f0afe0dbc06d833d1cea22c42d58c211572011473dc10b026139e61fa87e71cef1d7c4fb4e75947a28144e487bd0b2a164c36d870b0de604042268ab915ce011472886c30262216c4aa4ca18432086c6504e7391da215a738c5470a922002737c7c7142139b66828a6c9cd71bc46228bdd1c7e1e5a734c8cf14f9399e52c8e658b5e2d82731c8cf1525154e2a988089cc3105c2304e5b87ee1fa272ac5a10f79358e5228a0d1669096e4f98d6319ea18e412d8a0915f227345208a7f15ca2bdc54a87c706e2192c3268af31caa361c72d8af09cab0c7c57b8371148227345048abb0dde1eb44c18989185a39644b688ed1ca62bc472a8e4f9c9e2bd272acaf715761bbc52089cd1412155c2bf874b0fce0fd4418881311aa23942308e5f14ce011472a848d0a4610d272fc5a31cbb04542ca425b99ea18e46b189f30c7a19143218a7d15262bbc57683710f8e2ba412d8d870b3e2b9c37287570d3e1eb44c48b49199e1afa12dc7c715d20dc451e8a051392155c55c86ef0f5e260c4c4898b185a25b44768b491842096c5738e5d1c9e2baa72ec5270e96395212dcc2d063e28f450289c90eae1a7c4dd86bf11a608f411d844d08a220d440480bf0172164c19e85a304b604c45324e5b8dca1eb44c18e531311393e3788e4e9cb31a9472bc55111a53956377831f06e21e1c18583050e6a20c446a88251bbe0ee413083389ca72d2418f869f11a6154c2a88e510d821d6c41a8809052e08641064e51847a08ec5954e4f8d5e085c6454e4d9b722bc2725c75719ed39264f587ae9c8f1b943718b1714ed391629086709c87322c131840a9b9723b46e54e4188561ab271fcc730a7538f65438e1b161138ee187840a9927324c2bb4e39822a0d7a71bc3b71c63086c19c424184e609c40fe82409ac727cc2d087bd0e0a1bcc6b18aef15f22c2c6af8b009c230c3c4ba4d638b421ef437987051c6238424b4c9691ac538c6718863d1c6b2bd4719ce2f15e138c65758ae71c5f1d343ef4e118b421ef437987051c2138b65818527157d324e0668c93067538463f28e1119821d5c57e4e2b86ee1eba714cdc10fc92cf659e89809b8b10ac6e24e2781b617d42b14e2599fe2b02711caf916a22b8a710cb0b19fe2c0270fc2170d5d387610b8e0c9c370c3c1b4840a9c33058c070884310c1385e1078cb70da6385628984749c27111c38586ac9c2338443a687c7160538463e38afa9c1f1bcc3684e0d8e0a1aba705c6f50d59382622084289b7f1bc46df4e078a0a14ea702c3050f0d380e1fb8e0187ea2cd26ffc3710f5d362e3e38b0499270eb43f04c638b762d825a8c3ef189528fe080835e943f057c5974a1b8f8e2a0a50bc527091d284e37f87bc941f029c0518676941728fc00c8015002e0272009c4330026236a503c31f11a5280e4f7816093ff0e1c3df49fb8f8e2bca4fbc7c715d127ce4f38cf493df2ee459449eb86ee0db453949e793c62b943248ad893c718f431f8ad693bf318c57b49db95ee17dc57649d78a0e1444257451f8a4a147c59a49d386f6011413949cf85ee0bec10a424f849e1b624e5c7070d59271e37d86d09387010c01f8596937f1ccc53649bb8d3e324a4dbc527008a123a4d9c0970cc926be0ea85969357075408f49a196a22bca029c0a900a5265e2bc81a70ae5264608d835e931f010c02086d892df08444b749878dd61eb24bfc5b712fb1bfc3e1497b8b6e25e638587c292eb07a41ba841292df0b2c11a402193b600824b1c9c712e925764e1896e9293278c4b14947939e25724a2c9df129125064eb8946926726fc4a24927936e2502490c9af126524764e989269237)))) (q (q (ReplayFast.packedGroup 6 0x28e452286f31ca930fe61f87e8988322dc1d04c3f9a7e19b431f86390be60c7c1dd8c411e4a028451c8e5f1aee2d5451080cd020230fc0994f259a7e19b431f86450c720eec5c3860b1d3e0c7c7928811000e00dc01a8a0110c6397c0b189e9074204cc42a88b89d3f0c7c1dd8e9e9e1f174418f83bb1e1e26644c98855115a2e145c78d131c6e0cec1d0839f18961f9c3f48219016a0b8c322816310c2218c421884b16ba0384085829b0e5621ac2aa800b1e52028c05081329e1f174469f85f31e1e1fa469f83bb0c7218fc3368f31188331044e28e5f13593cc67908f251e5f1ebc50c4f239e460da47974e9f9bba26644c988ad170a3a7a797c9fd146a27042e8831f1e223cac796cf290fd13cae6ee8b271bad3ca63218645063e0eec7928999132622b45c2833b07420e7c3f38f27819e3862792c6430c8a0eec69f860b170e2ccc4168b2912be1f9c3af87550e812e1e18f8b869e23312c5b88f109e4728d44e085d115a60dc43d78f21863e0eec4c18bd5185a22dc69f8ddd07421fa430586451e0939163058e44817f162c2c280bf02113c7e31c863f1cbe29ea78ec0b30a9e161a78dc75715fd3c6628d86769e2f18e431f8e5f15c13c562d085bb14c53c4e392829a8003009c012800102613c465308ecb158d3c3e18f83bb14a228d405080a70f5e260c4c48c2d11da0cec066857b0856111c51886ef09213c3622385729e17344c71b8f0984322cba783c4410ae53c1618f8e370676204405a886302c53c0e3e68b049dfb2edc73f4eb7836619ca6fdc25b07de3adc53f8dfb1dfa0da43f4831f077606ec32883a115b222e4456833b01b63c067328a669dfb37ec53f8efd06d21f9c77fc31f07761d543b182e315ea2bc41cf86f9117222b470f8d129dfb29fc52089cd141217441b48ef89df70c7c4cc8993115a21ac5c283a1073e082c395829b00c2086c0b180d5067d3be66098ef7863e0eec415883110c63bdc69f860f0c2220945c3ce3705762e1c4544ef7863e26644c988ad170a3bd41d04dfb94fe0c7c1dd8af706e237ec4c188b7073e1f9c3908eed8f9a2bca75bc31f0776181c69f8993170a0e841cf87e70fd20b8c75b86071a7e264c3f486430c8a1f9c1dd831f170a0e7c17183a1133a24fc4cc88ad120e17444778b431dda28944f6882b1652218c0b180dd067e158c0ff8ed49ddb0da47764eef81ba0cfa776c90716861fa432286390fce0b8c62588ad063e344c7528e370676086406d8eed1d963bba75bc6430c8a181c69f8999115a241c2e8831f07763adc51289ed10622ca443b8bb91686058c03080dd067e07fc10e4eb78ba23ada77ac31f1d4a0cec06a81629d6f181c69f8999115a241c18f83bb11de3adc1b88a1914a22ca45dc8b4302c6037419f856304323b525a1c54916853ade3038d3f1332241c477899d127e3064456831f07761ebc6898ea51c6e0cec50c8a510432035475b48e38c9e238a779c4ff0b093bc63278c5c9ddf280451c8eb69ddb28844f48eb69dd70dc418f83bb130626045ea8c2d116e34fc73f8d131d4a0cec26e821901aa156c4128829101221a442e88950d4a058c774c29b07493ade2178e8f8c863ada217c831085e2ca212dc25b1d1e1f2454f4ee795361d3454b4ee595321d2c54d4ee381b204d2770c1e914b53b7e37d8c449dbb16b472e4edb90622ca47408edb1daa2ed276dc0d901a210be412842f10093b6631f8ea69d1f096c7478ed78f922be2764c75715e506061b483af07de0c7c45488b1185a2e145d788c707420e7c3f387e9081a102c0dd82e30a02060418488311652204c4368825177224d40f581630ca6036c2a78cbd09b21592762caf50e962bca747c31f04b63a3c7628a891d9229c41b783ef1d513b562a3854910093b4e31f8cfe9da310ac3584ecf84260aaa764ca8906d22a242e88ec9161a0fbc7328c4b15c53b3631c8ecb8b5e3972764ca55143a1ebc4c18c2d07de3b1e20e8c8a9d8b1f2412d4ea9875e3aa2761cec104a2166c32f8ea09d8309442398ea0994302840528272907b0b74173826a901b0b8c59a441d8f5e1fa432186450fce260c6168ea5116e2e9410c8029063e203445b8ba504360864014831f0c0a3a04650882d1652234c3af876305c620f420e839f066a1592406cebb101a151c2b08ebf883a234a406c80d1012218c41a81631d7b0b8c1d34ebb8a9203545da442f8a8e10bc2b04eb994de28844f487af130622dc1d08e19073d099648388eb18321ebc50c8a5115c204542cd8595089a16b456182650ac2157621586b284cb00a4650855d0a42122413284869d6f13d43384eb59d5a0a6a759ca231a4a28ea758c5ab14253abe11b89ba9d5b151c755c6a510d53aa606d8df718660cea753c5430b0d3a9618f83b91d47037419d4e8f84b63a3c3e48e909d43006400a80409d3f0cec0c183a09d3b01141384e91961a3a445444e9b9772225c14d83a5016a058a74cc89716513a5e02284909d2b1bc43574e9186e2295450e8ad507de312c3f387e915c6140431c86451c021eb437286ef1602361c5624e019306263461688b7103a0c7c1f783af1c013a3e12d87c915aa33d431f8ae31caa1c143798e63961638bc5804e1985c6303a700c33b0742102c6fb840d016a060418180e1108620d24f9c0b51c31096e12d83b691e711ac47943b79cc6) (q (ReplayFast.packedGroup 6 0x3af43f3466f8dea311220ec54514fe0dc452089cd14120c7c6ff8ebb1306234c74689fa84cb0c7c19d83a1073e03540dd8e18800f001c67a863d140a28f453e8ac915da0fbc75c400784ca001c67a43b987723752003c0070f922a22003c007083a19ba702c4dd166510761b7866d01b610740508a51026a308c6ff441d8ba210747024007800e19ba763c8970535001e335863f0c7238146ff8007131202845108a3911da04542ca859b0b5a113451886ef091d001e30286090c8619142e8831f06e2096c6ff8983185a22dc5c88e81104a21747638eb9000e058c77ac3af07413b1e1738e738f92287220ec6430c8a39cc1fa841c9d730dc46ff8983185a3b1a132c2651d7233d276dc21906793ae618f8eb9150e29e41b9880301b6260c5d28c2d0ad239f419e4eb99d7219ba646c31f0772323275cc36f01b63b3475c8ea9863e3aa220ec0db06de190c322831f100639cc4c1807f185a107419e4ecd814e028c0508679026a215449d4eb987ea190c3228e051ce7036c1b7831f1006096c4c1898b174a30b46108b91067a086476d8037006a04c2132c265150e29e467a89ed1362289418f86450c860fbc3f389eb075e3aec3d78983174a30b445b8c8b1d4a0e7c0ff82b905c610ba61cc98916921b12132ccf504ca19be3e48ad484cb0fbc3f38265014e028c5288679187237fa132c66f115a09941b48ea484cb19bc60c8dff14de22b431f8639063e0ebc1b48d130676085c132466f8cde0edc702c7c9161919be32186450ba20c7c3378a6f06e23aec1d78eb88cdf232445c863f0c8619142e8831f075e0da4205840d073e0e8418183090cde381450c8b291772058c77a8bab168538162e88ebb1bfe058c4c1898910c630b44768b4916ba20ac689803b001200d401c8a0104c60a6c24789bb13f223cc50643b786e21ebc5a68ea484b70dc477e400b8016096c1db43bd877a0aec1cf4d878eaa3812173c3f707ea2ca212dc00b04b63b3454782e7152a361c7398cf49e7f13d427f848e9ce717cc31c863f0cda19ac54885a116aa39546bb85930f8215cc08086db019a11341b381390856125c52d8a8d025e39cc2434d879d9a2a3c54a8d8714b62fcc4cf881d19ea18fc54885a10f820d9c796c3ef1e8d361e7668c63151d0b9e0058a9d04b63b345478a2913e226d454a8a731e7e0dec3d78983131630645ea893f05ce1fa46bf83f707ea361c3058f411e593c0638386ae9b0f1fa41fa83f70fb219c474783bd09ae2cd2173ca7306f61ebc4c48bf1130622dc2e88a2913e226d431c86450c8618fc5488f010c1618347a187e705ce2ca45dc8b33077a0aec1d1c39f07460c9c0b142e786f61d8c1738a970dde361c5464f43945227c44da83f51e5b3d245944f018c7e2a4432186450c7229cc1bd87af13122fc44c18bd5145227c44da87d9077a0efc7a18f2d0fce3c04173c2dd0ec60b9c54b82711b0e01145464f2d8c86191451489f1136a3cb22dcc5b91e193cfe52d8ecd151e2a5479f8cf49e932ccc39d8e689e871b6c3778b1715193cfe31c863f1cbe2a42766ca731e7e0dd47a18a9514b62a741f78c4b0fd23b345484f4393d63cfe54a8f3f153a0fbc7a1899f103a312c3f48a910c723b2c52d8f47876a3d160f4840c924f28ac00a8019002e249a7a1ca950c0e2fca7a0c7e50eba39a279fca950c0e1ebc79ec98317aa2fca796c3f51e032ca459987391cd31f3454c400b80163c047344f2197aa34fa780c3691e0137363038dcc9e03002c7808e699cd229fa780c00b04b63c841f78f2d1e022b2c3f387e91d0e39544f34f0195ca0c7c1dd85fd1a7e2664456833b0fd2036c78089e69e5b2b9457b8f3d133230643d687e70fd21b6c37286ef0e8e3cb44f34f3d87760c7c69f87af1e77260c45b83a10ba61fa2796cabb188a2bc2790c00b04b60fbc5e689c9147a3c843d78aed179a28f450289c91d3e3cec7968a649e772f346258e6515ad3ce636d86ae9e6f2b343a68ad09bf706f40d981329bd706e4782400b9bf6174412d800b14fe0fbc1b48c0f94822734504831f077637ac57b8f331332264c4568b8506760e843f387e91826060c05a8eff0376303a79acbb902c53cce18f83bb1a7e13745c38f25030e06441d08f3186763c8e45688b89bd729044e6831f07763c8c6f58993170a0e840dd87e89bd70c7c1dd8d3f09ba2e1c6f58f251172061c1d04f258c2620444954f2399060eec52089cd063e34fc6f588b90d520644406cbb706751aa626e831f0776184c492892d125621740338e3705761cec45488b3074a26340b187ad001a003c06086e50d5221a2005cdfb0ba2096c1f7800b14f2203479187e89237005c48d4f2386ce18fc53d8f2317c62a1a791c3731e3f3c7c52c480d8fd23a7c4f68a25063e0eec3228643101a26644c988ad170a0cec1d0839f0fce02d470c480d8c7e29ec32186450c723a7c4f689b1144a0c7c1dd8d3f0be6182c335880d0f5e2a1c2d08d771caa15cc2c980cd0db610ac2268497067629dc45788ed090d203618f8983185a22dc689839f0fce0b14406400b86d2002a78bc0b501c13c3e00b89448aab3c5c537400b9e46174418f83bb1d3e3c3c61f8999132622b45c28b8f1a2638dc19d83a1073e312c3f387e9043202d4171864502c62184431884316ba038414d87570e5621ac2aa800b1e52) (ReplayFast.packedGroup 6 0x6ec05a818305c602244158b29100a2274431829b1cb2058a1dbc3b707de1f9c3a58f91130e362a7cace3d075e3a7e46488c7115a22dc71b8d1307423a7c1cf4f91931a20747c1c3af1c753dee3128f0c876f0c7c3348b09142a29341b883ef075e3dec1db87ad1306263461688b7103a0cec1d0839f18261f9c206818903760b8c79543b796120fbc1db4f7b96120dc41d7831f1ef61eb44c18c2d06763d9c0668ad1178716c45e14f7b96120ede6ff8b0906e2260c4c68c2d103a0eda7a5c5b10c2a3c32596c5a5165938f61d78e3c876f0edc5844e69961a2c2c1b8898680170e4c0038a73152a3dec7c1800b19ea18e431e863f15262a447348f4b17e6267c40e8f8f1d96296a7a5c5f30c0e2a3c2d08d7716aa15cc2c980c51e96044c079813902ee3e442f8850b18a939a61f785ab0fce164c2358e689f271afc3d085849cd32a5c3ab8e689f231be43e14f8f86ea3cb2005cf7b0faa1ff40054f8d8e7a20927c5c60d1f130efc3ec4f87886a23644144f85927635fc72288249f073dec3ea87fb00153e0608485869eff0dd40f48410804711340114f7b800e3dec54f4f7d8d4608ec3604f7b800e3dec54a4f4587de3d127bdccf50f9218f45494f798e0a1ff27b8c1e918cd3d8635287409acf08dc6b34f4f8a8a158279fc7c913cd3cc62278f709e43079c0c886729e27111c77fc59f0ae538762d185769b3f0b6c1384c0f8c3e15da003c31f0016001c4f98a09139a290453f8d9f15f20eec79083ef06d2303c56587e918261f9c77f8f131c3a26644c9899f115a2e1440e8ea5074210340dd8f2b9e7e07aa70ec9cd14820da45048d3f0bfa060470e8b5a981f0da41f783bb063e155c67a8639181e17444f385a10b263bec2268d3f1332267c45688eb103a0cec5ad840b019a098c13085790856111c2468aba9e4327cc00580071b3e1ff278fc7cd15c93c4e1dd831f06de3d9c45488b3170a267c1d08d3f037617f477b4f1184163c4a77dc31f0be6174c6bb83a1019a3cc2777c8ad06753b362e18978987f20b444e83bb063e30fa6cfca7f1482282418f83930fe22bd41f783af06d2367c46488c7115a22dc71b8d1307420e7c3f48e9f98261f9c10c81bb05c63756594874b1d8d27ce00389f31baa29e41f78f4e9bd73d843684dd593e6375400383ef179a29f43f48c4b0c7229ec78f85a10b2604841b58f471e96231c2f98f2093e737541dd8007063e27cc1f78bcd1bd63b343038d3f13262e141d087e91896304c3f381bb0c723a7a766cf111bd70eec18f8f2b1bd61fa274fcecd1d3e3b5618f8993170a0e7c17183a1133222b47b6808910562ca444e88631df6152476a816304323bba7bbc6af0d661c2c2254f2b8c0e3d9c794cb271a7d37ae1b78deb063e3cac5e689c113fa3ca27bac7110f853d9e1b78b369d9b27a47658a009d3f28847658a389bd728d430380db1d9930fe5ad8deb1ecd27ce6ea83bb000e0c7c2ab8cf50c7a19141f78f7506d23a7c61f8999132622b45c2833b13e60e827bac63d06de30fc1b78f73933e20747a34f718a9a16127aac73d1ea93dbe3e68adc9edb009c014833e9e973d2c5aa4f6b8eaa0a6c44e882d0f9a292228fc0a70a3d3da62c5883b11cd3d9e1d2821905353d962d08f538de61f0a7a7ccf50c7218fc53d8ea91d962962754c36b1d5137566ea8a8919ea18f47004dd5800e002c6ea8f5315aa0fbc1b48ea914e23d3c67a4f63870e269a7b0c44d1ebf150c2c24461808a11827aec6ff18893d6e08b835e9ea70c7c3f887c91ea60fbc1d78369061e102c46488c7115a22dc19d8d131c6e0e843f487e71826060c10c81bb0c7a1d543a58a05147a3a6c594497d8b8625f2691c1150b5e348a7acc5c30dfe3c9e1c387c288c33a5c247842d08c139d62d58b2c9bab3c9c6ea8e749eaf22f449b4f5586de323471b8b329cc30fbc70dc3af1c35375673083ef0fd218e431e8dd49ea7233c5754e618016001c1b787f107de0c7c3f487e7182618f43228a05147a2bac1d78e4f1cc21d54464882b115a218c646833b019e058a793c3ef0f921fa4625863915c63d4c3f4864518261f9c52a8a1d0ba20c7c1b783af1c9e398446488c7115a22dc646833b1e4e0e7a7a7c6390c7e3d3a7a9ce5f14e13d462db8f0c9e9f3b2c5714f4d8b422d542c98f4b823616846bb85731d1a00bc21185f100e21f347a4c50b0989001e00580070faa1fea7a1c84301c13b5e4af87429ca7085c74a4e4f87de390e1d78df6876f0ebc7214007800e0edc57c8a7f19ea18e47278a671dae397c4f34e4f8f922b94326864b15ee0dc452089cd1412393c57886e50f5a260c4c48e5313f5393e57b8803130630b43e38af307de1f9c3a58e4e876f0edc67a4f41808a123279fc82b10e13bf633b84d50ce53af637780451e7d3aee12986d89d7304040984e91849a0d72746c199018e00ba1dbc3b713be2c32730c31f075e37dc1d088b7118d0ede00385571d2218f41db8e018f9229f21dbc3b706e61ebc32186450c7a001c2ab87c9140a28f47004e19808a123c7308490942f00ec01a8a1713f10ede1db800687730c7c1dc43b78c7a18e41db8dd593ce107672f8a64876f18fc31c87c914e2397c5714007800e2be457b8cf5159629fc52089cd14120c7c3e48ae50c9619341db825b1bfe10744c185fb0ba622dc59982e71652))) (q (q (ReplayFast.packedGroup 6 0x3d4a774cef913da28941dd831f0fd23bdc4cc8993115a2e141cf83a11f52304c0dd8b2910f227ac7744ef78c7227b44d88a2507760c7c69f873f0c1e18445998f0518321ebc1b98a591cba29ec328864f1ded3c1645c83a11f52304c0dd8b289e07036c4018efb969a0cea77cc9ed144a0eec18f87e91f521f9c609874b15063aac4cc8993115a2e141cf83a1037620ac0448845113a0ae45ad833f016a060c775c36b01c10ae60ff82b905353aae4f689b1144a3c0c7554ee9867207fc15c821c9dab080c10e4ec794ee3ad637487aa9d571f3453e4b878a86161c66987ae918b00cc005825b19ea2e1c1f7836911893a661dd831f17aa22dc69f873f1e060e8439e81871e4923167638eb51d563a6476a88c51f213b5669f86110e7e183c416889d07761ccc2fe831f170a3ba41cf8fa900120a6a755ce991d8e3aaa74cc31f1d322e3a763cba3148a1bcc7c888c9115a387c5ad4eab8cd23aac75acf97133d3aae1dd8d3f1e66192478189fd1df6280271ec0db026138de6bb8b55018a397c0174dd59ede2b5a5c3ccf5142a276452683ef1baa17042d98a6d15a20dbc5c34dd5949a276450a8dd506d22e1e1dd831f170e26644c988ad170a2d6c19d8e37073e0e843f38c13043203540dd82e3106a0224404889d1d692e1e1dd8d3f0c1e18445c3882d12be1d0418f8e01115a3ab419d80d51e15380645c8ec69bab0da45688a4d13b228541dd831f0cd237544cc8993115a2e145ad833b1c6e0e7c1d087e71826086406680b503760b8c41a808910123edc44e8aeb0536175c7554dd595a229344ec83bb1a7e3ccc3248efb15bd1aa6099885b1231096e01983bb001633d412d86a913ba28645288dd507de38f4700836f14de16a42da8ae115a619443278e9f1daa1f9a74fcd3f0e7e18443078ef89c7b1aa45288a1913ba0eec18f86491e062b844cc85a90b3a22b45378f6715a5380635483ef14a228644ee83bb063e38044cc8993115a2e1477483a11f52304c56981bb1d3e2ca2700c6a907de294450c89dd07760c7c3348f331dd222a47b38eeb14de19442d48ae09bab096c35486391c020fbc12d86a914a228644ee83bb063e38f4325864d1e0626644c988ad170a2d6c71b839f1f521f9c10c8dd49e0719343258d3f0e7e18043018ef996663bde7d48b289c7b096c3548a51143227741dd831f15da38f44cc8993115a3ba419d8ad3019a3eda71ec25b0d52294450c89dd0cd23ccc77488c51c793bae7d48ef89dd30eec18f8b8507423ea460981bb1ded38061b78a6f1cba2b84324825b0d5238045764c3f8e662c12354c3bb063e0dc43758987130626245ea8c2d116e25b469f873f1eda0ce47d483b90e7a1ccc10c86a9073e0e843f38f3b03763c147b58a3c8d530ee418f83bb1eda1f8c7d58825187e22542e98ee884b70eec18f8669161228544ec8a4d06e237fc12d898317aa30b445b8d3f07721374416895f0e821aa4763c39f0e421f9a354c98317aa34fc26e8c2d06e20ee445b83f707ea380c3258eeb0d513a7e52889dd0b6a3d545374e9b8a8603547c04e678c02180c7014e018e663c0a649c8bd0bb52eb6453899e96bf1f34576420b96be122a0c0c099023d00ce005803303022a245428cf50416169c7008a7a8e572ebc3d3420b8c721fcc4f68a25063e1f241f783af175a29f4325864d0c9229ec6498a790a8a1cac4548c2d170a21a4463839f1f521f9c105840b16521d2c1868ec68e5729ec1d7831f0e560cea59bc36b166d1cae06d8e66830300cc18f800b19ea060450e8a5516160fbc1d783691d3d060618f81810e5617042d985a70f923a6c5638a63075e0da47c88c331ecd1cae0c087c906d21cac74ccc2d118e3e42649c7f30c4a3e9c5aa8c93026e1a5a649c7f30c4a3e9c5aa8697018a067c017472b8fe63ee4326864b1c6e1fcc18f889b19263eec2a283ef075e3e0c68988c9118e086443588b7073e3ea43f3872b0e9a0a6c5068a451d313eee7178acc99270c7c3f98c929f730fbc44d8ba315cd3a6e18f86510c9e19245028a3d07de0ebc1b48f831192231c45688b71a260cec71b83a11f521f9c10c818316521d2c74d4181863e19a450a89d9149a0ebc7dc85c10b66169c5368ad115be3d9c32481809f730da41d783ef149a285418f87c915d6192c326864915be3ee44548c2d170a231c1cf83a10fce102c2eb82e3061221a4594872b04163b1a7dcc7f306d20ebc18f8c9315a23d9c7328a6c9f6f18542bb4fb5902e194a649c6251925286e3f28cc10e9a2bea019c03315122a141f787e70e96286a7d9c8fb0a5138063248e009f63197432d8ea09f5f196c2c94d8b885603342b2403380660da418f8d8a9d3f3a7c7c14fad81b6319a7d5c0a7014a1e1a7d4c3f51f331d543f34e69833e1a72697c431090d0ede7d480ab015e34bc34e403380160da40198b0b1f3239a2019c369076e33d2018c03100661aca7d4c0ab015e1a6a7d3c6250aed3e9601d80370b113e8e3a587e69f431f2451e4f7b8b623dea7cdc06711fd3e562f085db02be056c2fd8b2e9b1733d46c58f9b143229441f78f949f3f20ac59489310ca6151459984310bf615827cec5a91cb93e6e4c38f99931a3e5e40e8f9187de3e0a6c5c369063e2c2450a89d9149a2b041f783af0dde1eb44c18c2d116e38dc645833b07420e7c60987e70432) (ReplayFast.packedGroup 6 0x40452186950be615845d289830f5e2e0e1b3814f1976288a489c57f015e02a48668b83219e26244c08b491076351c5198913146e150c2c2844d095e1c1c6804d479076279405780ad013e26a422b8c7b0b163e4c3d0854f0a9a1d1c3a687610fd21b0c52781bd1ca2351c3cd49138d6e15fc4898707088e293c254874d1f25433e2bf90cd0f552e0e2bf90cd0f562e0c4c050cd8d6e02bc054808f0db61b8c23d8a3297072d6431f8a43011602340478649141602ac31c80af0d2a185451b85430c32295c2f9864f0ca2279404f89a90f56356c4c1842b174a2f5425485630fb2063c26d82c716662ca43b18b830d89432e30385f514ae1f2450550c981ea15da23dc4af08f612c2863c713218b0e143df50c3903a102a860c361208a0d7a85fc1a70a8242f600e80faa1770d2c85cc3d107a601d27ccc2db1f312e863808ba0877f1f6439e83bf10493f965ac883b1f2616142c587610f4215342a78fe49f272d6441d8f92a16f0e2c1c6804e86630b141988067104a234c4b082030e821a944004b2f885a157c1a0833b058a08041918b2ea16b16842b945538aa2154a501c5f10fa207140cb81768bc317842ed81b9030e280a859c6fd216309243694e459c8a19c4339851b03162cd2857c6151fbd42b664187d9215719b460b50a98fce304c82582dd1651429e4d68a211059429603389610e8123de25d88f710c5248651180170032005449050a383ce182433950a18e922a6284fc4a30a813f5e1868b34806300c47eb4fb180623ec27dcc0311f712ff60188bfc9d8300c47604ea180623a82761c0311d850e560188394812700c404940918062024201fc031007d02560188094808300c402049c38062270a021c0310085263e018898e8c5700c43154629806218a26c7c0311b1d2cfe0188b3e80eb00c403a509d8c921f9284dc4e109853fde1bc8ff6a133066c0bb50978d3e21aa84ac7470db10aae16582aaa12700c48494fbd89e63ef2849c7470e9a263c48e50918ca20fcc3f6508f8c7e19c2846c58909fa161a845c71120f942262de8a12a10f2f042b24f299e522d6a842c64919e913c60228e9709e21232841c6491981420637e8c0c97371d1c5cd507f8fe641f62de87bca0f7115c83cc54b0c76161283bc11d0cc2165283ac54b0c9231ea839c10106c941c62f98c76a0df1d343c3506d822a39742cd85ad08ed41660229058906f078c06c8836a0d719343f4506987de418a833c11d06c941961e680d7068141462a59050a0c71d5c3f3506186021e6a4d2c1011349417e0f4812ea0bb13d4296505b9042011a82cc4510919415e1608272a0ab181c80b87a518f9349e3398d2718ed2f2e0808bcaa0a70fcc59a50518c92161a827c607199141362a18588a09706cc0da87e8a0930bbc18d5047822a16a4613504585f20952821cbd5118d410612a8364a07f0df41a742d985ca0b6281ec20703fa0ce216cc2d9081513c6278852ca07710b459750398bfa1f6281bc5450bfa158a81ac30f2067149c3c34e31878238c2818c3c106720af615e840aa05f181c69f502d8b4615e2815c60718ed40a643d821ca04f13f435f4815902a231a812c7090f2d408e32487e8a0430f142054f0984363c22751c3c31d45305e3d78c170819407e32784530b09407638087c2a0371fa46098fb4a0330f147815017878a036c3039015867622b44cc8c769217036c4858c7ea0271d744185011816a0582807c7af201b334c2c448c190222302805c2651e4940262a290089d6f190475b500981b63f0a803c86913014016208818b0815400e26984d5199140067ff840d031a062465e4fff8326063c65e4ffd931624fc4c4896d0f0e101c33c4ffb8c9e16027fcc7671dbd3fde0f4840d119230646754ff5873623327f9c11303ed3fc6187826a9fdf1a643da86949fdb115c6904feb82a205340e381f69a77150c69d4fe983d2300c63f4fe785d22cd27f2c6c3020a39427f1c69f19dd3f860e581f69fbf16742bb4fdd871a3f6e07a834c9fb316244c286c2911f223c247445b88b2116c5954fd787b60f7403a4fd58a8a389a7e9c539095d11ee211847a85bf0b7c10282989fa30c3c37587869f9f0f240f184129f9b1e8c19c4fcb839607d24a3ca43002e00544a34d679ace1f9a7e4c38106b93f1601d8fc49f8f16842c94fc596663efa7e1c3bb0bfa3f0619d8bab0ac53efe27e8fbd83822ca2227c54d089e162277fc0cf06460cea5fec5770af206a45fe4b318d3e2cc2221c4431dfd3ee600b8019007d3e5e3258c5c9b831bc46e04f918cb631527c1c7670da53e0638e87409edf1f346b785f09edb165c2888c549ed71b943d64f558e0a1ab2799c2cf0d5d3c162158d4e9df311246a74ee9891a27e2763c0a7014212445184eab8c961f9274fc5450bb93a66062802e97331fd45cc4033863e002c01983bb118a28944d889ed150a0fbc7558e991dd23b1c54385c10b4e1fa47d487e71826296453d86510e96036c0448e9f113a26644c988ad170a0cfc77bc2b9073d3ba61dd831f130630645ea8d3f0e7e1fa4307861116663c12763c80314b216fc7634e9993da26c4512866914f216d42d98a59150e200c4c18e990fd13aae4f68a2507760c7c7748a870fd23ea43f38c130e961d345418a811d5626644c988ad170a0e7c1d081bb0112227415c8b5b06ce)) (q (ReplayFast.packedGroup 6 0x1bb4092c04506ea0492681cce5144604bc05585d1017602bc2bf808f0116199c34a86490a86155c6968a530b961fe46758707060b260c5d28c9a825f288c6728a57015e02ac046808b011e28ec4ca812f14a6169c18286950fee18e432a8a4f141635345158c530de6340a6a6c5fd01b6346e63b84cf900e40da097ca231a9a346c4ca8a3b19ca295c4f280af0156027c046808b1352023c09785a50d2a18e432a8a0b0bfa15143d78bb5130603645d28bd511a2158481c8e9f0bb61f943f484cf1ab904be5198a231a9a346c045808d011e36145058ce514ae1ebc4c58c2113062f545d2866913ca027c4d487d10f9a28bc5258bf307de1f7c3af875d0c221fa439d812f1f3d36166728a570a8a17f43d78bb5130626244c080db174a2f545f88a2b0ac240e42158431085a0b1c35686b3193a1b6c10b8231144e01141378209040e21a26aec2c7037213ec7f34d4d875a339452b808d011601ac034808f1a9a1ebc4c18bd5207236145054d1b94460d9c1b9837b14562e745134d11878e102a097c1bf036a04bc09980cd01b601145158a2704620d42672cce50fea293c680c7c70f96292c5cb8a2e99f71d545944b1d8dee2c7267cc30f0825339667280af015633e434c4cf390da07aa671c0af0156338c34a4ce58c3202ea671c655020e28ea666cce506f233ca65ec34f018a363a608c3731e06036c6084c8183be19ca607c2c1081509f61b2827d06bd2f0630f80ba92272f043d54865971a1eba42ccc2d17aa0f346f083409093260c46885db0e3e1f922c1cf9b0a550e5e821840c860b169c1db4239815a02a412583830519041e4898a47072e28cc64081010b061b6c37b8a27181e1ecc4c58875020e216479841078b061b6c64081011226291c37b8a27181e1ecc4c488ed17e21bc452783971466279405580a9013e023404589a9011e041c06680b30292288c082804510b216044248883060a2024493823901ae036c4188241146e0c2c686857d104a10ac2918e9690930e5c5198913148e160c3788a4f0db6320408086f7144e303c3d9810710b2160405480ab019a05245118045020a02cc4c48bf113ca027c41a8239109121662c18913148e1bc4046808b011e1ea4324863f1aba282c52183b70c321fe2083c5830db632040808913148e1bdc5138c0f0f6626044c18ba50de2293c1cb8a3310b2160c36d8c810202244c52386f7144e303c3d9898917e2260c61686f1149e0e5c51989e5011a022c4d4808f1982041c182892717062024432854f017a21a2182c883020227944d48cbd1446040c022880904720c3c1204107872e28cc4898a470b061bc452785810db6320408086f7144e303c3d9898917e2260c61689e5013e041c4248b83145632f45118105008a20d411cc305047209c265ec0ab01520dfc0a74b8386423b6a083c9e5013e041c41a875507e21fb2424cc810202244c52385830dee289c60789e5135220144248b82981f02ac0548ce297070e5c5198913148e160c3788a4f0b021bdc51386db1902279404f87b3131226345f8881d1706041402288350eaa0c143f682e504e12e0e08481bd0362346a42ccd5d0be6343465e8a368b070e5c4898a47190204045c187af130220ec2c18d5d0fca1d1c6ae857f011e2164356844108ea1b4242ccdeb146d160e42c8a57072e28cc4898a47190204045c187af13062f545d289e5015e02b404f89a90be61f6416385830fd21f940de874705d21e6c52787531a1a1cf45948a371ffe2cca2c1c913148e32040808b830f5e260405d883b0c7e160c5218615146e39046804859872e244c5238c8102022e0c3d7898917e2260c6168ba50afe0234045808f0d5a1abc2158217199a249c42c8a37088211d460780cd067a0c7c67d4c0f811a022c0478c0f141619245ab4859815602a42a18565019a036c42c4ccd8d5e085c356842b02022e0c51980ab015201b4002822b144e1bbc6668a370896150c2b28423019a0524511804504de08dc36a4ccd888200f40778577181e02ea5c1c0ab01522e0a640c3971466244c52380ad015233346888d87190228dc2a18ccd13061f945d2908c9b0f320451b8ccd072e28cc4898a470e8e43346c387aaa19b150c4c18981174a20ec2c3908d9aba17cc64dce410ac132066668397146602bc0568c9b017618546868a431902293a64dcccd1226291c6ae8c9b1c52162a6c3c6ef181a289a688c7ab0f5e1bbc1b38d1099370e5c51980af015a21d44c587ab0dd2326c5274ccd872e28cc4898a470de2293c6668d87146e34342b94d879226291c3788a4f0dee289c36d83971466279404f808d011626a404785430f56260c4c48981174a2f544b6883b0b0e41442c4908d1db219446ae8a0b148617cc30c8d5b14ae10c423f87d9058e3ffc5998d871651333636d842b219a433c51b8d5b0f5617cc4c08d5d1999433e8668913148e1bc452786db072e28cc6868d5d121e161a686c5f301761854521863f1a194336046808b011e150c2a58a371416433431f8d5d0c2a290a866c913148e022c046808f0a96282c3788a4f198235c2671c36706f6338a6aec0af015618e431f869514850e5e4898a47015e02ac05486f5072e12bc2588a37089a10ac2a18d01122221d45d2898b0aca1ebc066836719763572680c5431226291c05780ab015216142c486390c7e) (ReplayFast.packedGroup 6 0x234045808f1a02295c399873d0e7e292c3e68a0b0c7a02ac52185811276279404f89a91afe19dc3f28b33209633ea2c0c6430b01324638680ad01523242869c64318b9434607a838987120d3a648c2311921433e6bb80c516a943362dd8d45871e1f0a5abc0ab1486358404785a1147618fc5e4847516ad09ae16182bf04d533666a28a2e827702bc0548101027633642c448c191820f3a846c0ab148617cc3038a371fcf03d42bd4fd7848a0d727cdc01b01f90b6e206841305b60c42795c01b041e363a78cc63d1a8935ae6b587aa9db71f345054e9b803a00ba6f5c36f1d65370e6318d878f8e1ff26bacc2d0681357616082c70825340e26e84d70cf133963218f18825f0dac82a40bb884e11da055cd7514a635746728a571a0628bc1da812f146e19a404f89a907de02ac6c38a3a815704bc51b8d03145e02ec05780ab0b3a1a5431c8cf49b7b06342064d759a0628bc1f780ab017602bc0978a370b6635d26c3c1070b6a305c3d78a2303c6260c4c68bd5103a2fcc811840b09ba0b047924d5d825e28dc05580a906ce0de41b68a23145616d46994d039a0602ec0978a37015e02ac6ae8a3b0b3a1a546b8c6390fc93576681808d0116023c3f286491a8b1f445054d3798ca0c42681c7470f9e292c3a58757149e291c05780ad0de21e6a671c6030c022cca05dc12f146e185405d4ccd8fd232ee0de858698db0fa43f342398a86356a097cce514ae04bc66685a90b7e28ec519854318da260c5ea8b2f174a20f411c4b2f87920cc630887d8847331b44c6881d025e33342d48a3b0a86339452b8d0314a626044718d71024219a44f2809f13520cc45978811166620c44388d5d1b0e07ac3f38a470eaa0b74527841106ee289c37e823898db04bc66685bf1466340c5298cbb1a8a1eaa597c9e5013e260447188310e761cfc1f88a4b149e1f9c6368763148d0cc6198812f199a16fc51985a91476340c5298d7119ca295c0908669013e26a4410886d11f620940f58b2f06ee289c0238ce3148e32ec6d3823918320fa437e8a4f061a232469b4ce38dc6115c3d5898911da123c39f905c965f0f1c3d7898d05822074209483d8c1e10c42b0433199ca295c0978d711a06294c66685a9147616fc5198ce30c72150c1b387af1302238c41d898917e2260c6168bd5174a048433489e5015e02ac04f808d011626a4047838306fe289c49386ef078a31dc2f986110c1e2cbc34c85650ff203543be833106720c846de87e7182e20f47954dbd93ca027c4d483f11aba20d4402884b0212113a671c54306ce1ebc4c088e31076260c6168bd5174a04844f2809f011a022c4d4808f0fd20fc41bf8835124e212c1e28c771d3618443078b2f0ac933366818a5319ca295c0978557015e02ac054808d011601ac034808f020e28ec4ca8ce30d2a282c31c85fd0a8a33343f483e907de04541bf8a2f02920f9c6e180fd0756006c6de4ccd820e28ec66680ab015205440668bb49a0704bc05780ab0116023c48285c10d2a37ac1f78a2f1a4a340a6b8c3f31bd6294c6b887e89bd702ac09785c1120a02bc6bacb710d2935ce3798f26997704bc3d787ab06ee1b6c65d4d71825e0234045808f0ca2193451d8995141616a46714d3799ca295c334809f135221b441281eb078e103a183c3071fad32ee11c8a2685071ab435982830e31199e1c081658de61efa097c165015e02b40558667149e04bc34c86391a6d0ede7f288e6825f155c0b283b7025e15fc48285cb0cce293c05780ad0e0e1e7a333cce514ae04bc0b283b70a86288c2bf8557015e02ac04f89a90cce294c2e58cbb130626045d28bd5107637ac39f8d730c721a642f98d710fb2291c39e83c91666361a6b9c7e50b0a1d1c3a6844d148e1bd43684d718be6158437a8e4099771eac36d8cba8ccf339452b812f02ca02bc05589050d3215fc047808b1ae6199a681c7d10ccd05966728a571a06294c3fb8a4f0116023404781650bfa35d45054d0394460de409787af1302150c471812f19ca295c51187af130220ec045808d011e05942fe8a0b0a86279404f8deb1a06357459487e70ebe35c2681c5570f5204bc2bf81070b9611f4511854319ca295c3d78981107637ac3fc8d03131a20744c18c2d02ca183c30889e5015e02b404f808d011626a404788d716660f1c160873b058a102c52583f10e0e31b441a879b148e1d1c76d86e5144e00144938ef381b60d0276dc7a313122d244c18ba50a8627944d486bf0d8211641038433101202dc2b24deb820a19442c34d03825e1ebc4c0854311c6340a6f0c5011de5238e41d88e29a0704bc5118ce514ae406451585430f5e260c46987a91a061fe26aec9e5013e0fc41f98b289a07155c3d4812f0afe041c2e5870719ca295c51187af13122d244c18ba502ca183c308854313ca02bc056809f13521e6c3a387e721220fc441a8b2916661cec525800518da1ab45138a4708561b947be86a10aca034440441c384560d420b2cd03025e150c511857f19ca295c2ab809f1352357452787f714a6041c1bc8ceb0b962ed44c1898d01a203645d28bd50ac21f645f9842b09b60b1c4088b3310c605940e18d87148e1bec3564d8793ca027c7788b291b0b0fc43b187e683870414328904b07e6070a65dc7af0f5632ec36e8a469abb022c046808f1a06282c6728d749a5b))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c8508a969a03373456585fd15c933660898594996307a46018c7c994b091c1ae4c9181b60dac82f4c5783ee07e40cf804d029930f601e8017003200544a44bc183a62d4a52bc42b0959294e17d806a949f04742ca406b807a01aa462c2571189291e2a28a468eef0dcc78140078656001a3bac77501361dda525c5451f29116e01d845a948f0c7c7e14033865600ca521c0391ca128ee18f9008946f0de480c4a3393a2358a517c36b202d289e1b48e3093a71bbc4e94a238d3e32c24cac6df1fd924763b790b2920b029c7de45c980763efa254c59d1f4d0c1615d8f1085570bcc76740bb8a1602ea147c2110555096e57d873315f904ee01e8017002a006448e40ab98ae023e01e80150032005c4c7408d83aa0d92045ca8704962bfa036c03d187901ae00b8ea080d3181c5f3403d80d228cc036870b0e0e293c3878a27011e0234045803d124e096c5178d2b00d501b6036806b80d6295a054c85b121901b60368a370d5e085c0548a230156290c303808f011a022c01e892702763214529413b80d228cc056c3871d9902a6047808d011600f449383c50156290c1b580db06822eac82a403d807a24145298995007a0d9c0348a33015a02a4118870f051d01b60348d4a807b01a451980ab14862414529803d088e01b452b86ad0db61c3c38387b3144e293c4c1898d061e1ccc5ea881d14961f3c51783b517e625d48468a2280db01a451984470156290c5298bc10d5a1b6c38787071fce1ecc5138a4f1446263418781e9103a104c1d687ff0fc100f601e8a57146e02ac5218607120a294c03686ad08562ecc0558a430c0e0234045808f174a2f542b08bf30a8a3362036c06914661b6c38387b3149e260c3998bd514962fcc69c403d920a294c51b806914660c1436d870f0e0e1bd43d98a27149e260c4c6830f174a2074652803d00da32446c586b280db28ec4828a530db61ecc4c6881d130220ec0348a330dea291c3878a270e0e293c187808d0d5608ac12a84a906fe430409d806c895328ec0558a43144617247bf84a907d233a6839858880db0d341ae83ad07d2102a01ecca5120a294c51380ab148601a4519808d0116023c03687c9141617d45da8561019a10ac648822b007a118c21487c7098d32460558a43069e0d441bf83ad12ea288a01ec08d011600f412a87cb02360ff41b24305920a294c51b80ab14860234045808f194a1f2450585f5060a1eba482c069146602ac5218d610e1632441c08a37144e36247668a3b144607a4482893b1286241c455881d19d2295c6a88a4f061e3b645e58f7e99d302ac5218cdd8c0e32d67208cc8934b006c1158d8e920b02ac521808d0116023c48290cb0ce52416055863f148502be42a888d026626941374069920a294c03480ad015e1c143cd87470156290c046808b011e1f7c3f28f19145d32ce0668c9587020d325abcdef089524160558a4300d61ea403480af015a0234045808f0ff61e7466e87470ef633dc76d406b815632d2034c0ab148601a46598a5680d301ac5298069148e293c3a680ab14860234045808f0e66292c3e687cf141628bc04fc63d0fd501ae0558a43149e149c04f8c191d6901a6034806b088211f4055808d0116023c48286f30d5e2d5c3fe87c70f921de43318e0f0da611d410790cf00792d5e03586f316ae1ef2035ca4f00d211f4036844b0156290c046808b011e340452b8733149601ac3e6874719ee282a5fdc1e1192901ae212801f011a01ac6b64a2b9f16380a4f9c63d0bee19c24d4c33906820c8c0704969819e0cf2083c04506ea09ca034c6ad0db601a451d810714a61c1438686f3149e289c52384570156290c293863f0e9a3e4c4b441078156290c0348a3b08fa0234045808f0f5226a437b86f1149e28ac52581070b8a17346868fe7124e27cc69c4a2b8156290c6438a3a93531acc51587a908fa1c6411889a9011e0234045836d124d26a60348a3b0db626a45234a2b8e1201a451d8a470db626544d4c0ab148618fc3d9898913022d246a3499586ee289a034c9a9149e1c1438486f114a6289c034836706e20dec5158a23022a2e2c359820f218101a64d48a4f0e0a1bc43848a270db602340348a2b0d6608ac12a8995171704541bf8360932b288c0228a530156290c2bf899508fa07a43d5898b184204cc09a8101019a0d942bd83e90b9e2e2a034c9a9149e1c1437887090db60cac0348a530f62262c6108a2708fa01ac04786b3046a007c107847717f604541b28c9d8b362dc61f48b7097f728dc055847d1446173c06d80451a3901a62bf899500d601a435985730af608d42d189e5803600ba4d4c57f132a1b6c4d48a530e1a1bcc85a8a47146e2fec464896b193a15fc513808f011a022c4938deb0156290c2938eb313ca011442b8bf111da123c18787870d7a09c264ec57f132a42d4513808d193a0e046928cfb04560954860835d19d20fa41a683ad1c752fee4d48a530e1a2fec64eca270afe0dd47594bfb8db626a4529870d0de615fc4ca90b517f623ac44688550156290c51b8a47144e149c75983811a4a011474b8431085a33ec10b822b04e609bc860830b0476040464e813099f7363c65e801b21812fee42a8a370afe2796513808f011a022c49380ab14863acc06d8f7093531b6c5fd89a8813f02ac04f8a42935302ac5218527013f) (q (ReplayFast.packedGroup 6 0x16ec3dd83612383032408f51bf960e1d5c58047b5a37a1e743da87faa37b1284272853aa3770f8416a51ad818e46b28dccc3f161946de5018694a36b01c403983e4a32b46547b7801705ea01b435582149edf075c0e78f6ea3670a9410a51b18fd21f9c8ba874d22ed46be0eb81cf0be146b60cc8176a3571c14386800b154a2aac5548ed3155d46a60058ab2a34f002c5559063155941ce04d809900361f34128821520e60abc03781770be2142c2878cb892970c7c4a551a5952e2a4454c89951519371e5678dc715a1468e84387aaa34305340a7819f01f9467e34f86c0a33b2bc45558a971c8629a28cdcad10a862b7a8cccacf0d3e2b328cbc73315e546563e89193813602641fe51918e66150c56e518f9342002c8c6caa50a862a8a8c3c01f0896439c8c3518b803e006c2f8817700e2112c8c4c4a3092e164a8c3c21500e60aba8c2c4571445460e583906316013c6e78d8b04a30327ac3d9517f86321fec3ce517d86960d441bf80faa2e745cc585517b87160d2a8bccae30c7e2be28bbcaf10c7e2b6a8bacadf0c7e2bd28b9cae315f23b4c580517195be2bf4581916f1fc71d5c7f149bf937e29aa8b7cafd08ae2b0261fcc3f161126864d08b0b15c62c1c6438af8934343cc8b787e7189626828b7cad116122bd43038d5aa2db2b8431f8af6a2d72a7c6f7cdef153545a624f916789ca112a4b1c03f00820d941f48093012a02446368747011e04ec8318941008600fc3f486390b361f344b190230139135626a8f24a2cb3b6c34a5163960217f4573516182a237e4029515f86e630aa0efc1df0ce606fc099515d847a1d6e3ad86c0901b1394274869c89bf15ec066880c85931e743cb82eb05921c2418c4437886e12ac26f8428a2b704642cd51598dee30128abc42b1751455611886f70d5d454e2d190c8a05b03d481651518dee1b4a50fc15b143d453e1bb8e3aa29b04341c84e1ba086386a4dbca8914e22c2c4db8af8a29729fc3758af4a2932ab48a3c733155d45161ad86d89d43167c750402f8af2265c0175143848e0d8a8a0c6810cfe15ca5bbc24b16ed44fe2c88364a27b11c4021513b878a103289cc38300a6052289bc4731b320fe41fd808ea26b294c36a51338d3a196c07c4eb99d720d92898ce090d5632f282bc2bd20ad3b8e0f18ee2a25f046c2cd512d8ee61dc4692512b8a6e00c43f0512990f620a2893c7331505430e861899ea24b0df46d3512388e211cc00a8042a24306840fa511f8032005400b8962a23b094c760859aa23702cc08551198dd62a0218dc28d05160b3c18d511786fa329288ad115034e261407d5115a21e03ec889c075089215ca887c071033e443a888c3e500e206840d4910f81f21a52611c37b008a1ecc611813096cb0dec0228b64a21b1b4c12980aaa21743cc57151098b9a15da883c3191b3544162da89850aed440e115834ea1e743cc56e469184661aca2e2c053029a051c34885c4a2031dac18a879aa0271d7c8094d2fa00634ba806c543201a1eaa87fc0f10699346631f860721fe1f6488087af131624fc68c8c4aa2030ffc62550ff8c0e18fc4cc899d183224fc3d78c4b080a19ca87ec5fd0bbd43ee18e82d48f271e4c16a50f98a8a17d45da4e05878a23244cc9021081a31dc16090a9031a3812619c40b18660ce287bc7170b6e0e143e150f586f229aa7e5c69d1f961a4a879c73315bd43c6129835ca1df0c3c7bf50ed8da6385436a4f3b84561aca733c98317aa0eec18f8f3b1a7d338e4c18bd51f52338c73390eb8ea63aaa733c3f70e7e399c41883be99c73ea44c18bd50e7e1fa4609864d10622ca467183be854f0a9c00b50b38d3e42ca874c09b139e1b6436986f508e9439e12882450e3143961fc8016a1c721c40f543d98dea02aa1ebc3d907ae01d2870c4b31669437e0e68364a1bb1c7c2f050b786ee29ea4b2c7e718262592607c2c7181d0af616182bc807b00f485b50bb807a42ea018c03d00613ec601e8fb09f7300f47dc4bfd807a2ff2760c03d1d813b0e01e8ec2872b00f41ca4017807a005a00ac03d0029006601e80188c5700f43154d99807a3662314c03d0c5131ae01e8c6a809f00f40274051807a01425a9c03d16a501d601e8074a1b7150c80387aea1b31bec3b684690dad435e8118aee99db0e0c67650d58e622842867c03d0c42187403a50cb83423f6a85cc36d163d42ce8038b1ea0130dfc07a9008a1430e0c71c508d86d63bfa787c03d00323c3a839c5110a2a32e282fc80516660c8451350558d2e1a6c27380f8a0331fdc60f5017807a42e2804cfdb069e3f0e16981a907c93efe44188349f7b2104437491b807a006448d4bc1807a0d8436a8bc10da53e563998afa8a37115428d848e930b00f4311862700e9230e01e8017002a00644614157930a162a069c50b084e130a061cb33100a034c0ab80c296ef1c0c5bb4f7182360d9278cc225139d3c4600e811e9e071a5c34c85a501f134ae0e68d2a9db7067c0fa4ecf8de21b4a759c19f0d293a8623385929ca31d5c54c4e31876a40e2186c3c7061a102a6f7c733153137ae2ef85db037640426c5c3130f3935b608c80909ac7410c5f94d6180162a2a6a8c2c90631352e2d385929a8f094c3694d39917a1fa43f285db05d213ec4b24d2b819205da692c03d002a3ee268ecacd152e2bc40978a689a1b) (ReplayFast.packedGroup 6 0x23c127898e9df73bec3d65237818a00fa91ac60715e148ce0ba80909f733ee4123835d06ca0e0c8e05231845a0d2a917c50f1add48b61138215059a0d42915ccb9131d48a68da8350a42f196490b522787760e92912c597018a270a8a6c36506ba453401f5223a35a0d42910c63f1b71487e555917719e9487656e8af3241a312a90dc35f06ba00fc1268d24a433094c1b24fb9802a3ee40358364a42f128c2508692a42b17c434a81c52399484e1f78aaaa4230fbc559520f95662c048348b06a41b0fbc556520ba4161d343a58afaa4172bf43ab8b02a413195c28b520795062afc74b8a6aa3e72b7431f8af2a3cb418c39c875f1465472e00b91ca80d31f4403451db83a63492034c7cd00d1427e2b5909ea34f32bc5524be5956234fc54e409397ca1eaa034c0690bc6024a8d2cab51596341456851838c3601d28a3d1e52291363e56a854315c508e632a83550c6d024e35580690be60fa42158093003a007c2128423087611043e4914704721bcc3868d8f2306470c8f591951992240c4838b59133246948f291f11559460e8ed85929b1f17cc1f48355070245f41a783ad019a343668687d9230534364cc89070ad20e668d38ace84731f2435584e90be60fa421586db1b1e08e438c8d0d23a20e648c791f323cb34fc6f74d0d8eea1f242f983e90b26166c0e991e506ae0d6c08a868500a2343428b828705de3c3a11cc6db0dee08e284ac06d0db108e621585f3212a477c8c79195006608e4547509587d2166c1ad90950fcd47ee8f2859a9b1f17cc1aa863722fa47ec823859b06ae363a8fdd1f919be26644838c1923f5451e04980690f92110421186ab09d210ac36d87090de21c141f491470be648243428687240e35e42cd81d307f948262c9920787d24744901c399231e2fcc8f9cad504722b8a8d3d0631599451e31b91a706ab069c901409380d2024c30a856b0c3e481c1aa91fd1fef1c348ec45e7955a451c55943558c3e15c422386ab0be60fa436d83550e3240fc68691b886ab1bdc30a85710d560fa436d91f3219e0d3c2f3835106aa0d5c06582cd042a3fdc4a2520780d2024c35586db0e121bc438286150ae20fa48e891a71fef187c30a85f307d240241a883ad1fed48163998aaca34b469454d4995960e2b145718b01132a2c2a049c6ab00d213a436d8541213e3ddc24b84a10dea1c3c38387c9012546ee005918f954646346ad409389d2463c0d3863700ea1fe434d81c91db60ff417c82f505de0b541f080e7042a024a8c7c59309d20fa4215918f0c3646ec03a51eb954600cc5474d0da3d61eac4c187e717aa343469f91e6a3771fe434d81c903ea0ff490082f505de46ea8c7c637231e480e0d48350a4030dfc1a751ff83a6073c06580909af30bf46bc51fd8ffa30d27fbc7ab13062f543ec8af91fee29c28fdc7ab15a6332457051f995aa2b8c11c8b0c80d31f3403451f7a02e0d427c6c8311f1901a63e88068a3eb16cc8d551f380162ab47d18aae873b2c145618aff150e2b84537869f0eae115c1ce49a1957e2a0c57d8add134229aa8f8d06315560c7c1dd8e00a32346448cd51ef8ef2023a8f6c4e1084a112a8f5cb0123d32e8c585446d8b2a11b42c951e795561d3455751e5822a046c01f85cf0846164a8f1cd2b0be1478662a859aa3bf2ac40198a9ca3bb03bc07683e105aa01d28e1cab300662a7a8cacaa500662a42857cadf22de16327fac73315a101a65b88068976303ac06549a188ae3d020bbccbd06c101a60bb83fd013635bc8ca82ef05ea0be417e86ab07d210ac36d85d10be21f248d680690aee155c22084470892470c04980c902e20d8403a8367056a0b541d683e117620dfc4d091c70b9a1b6433491d1230631061d687b3130626244c5898d17aa23b4610881d19be3b1c26e89b71b7a3c924dbc0011359268621586db215e166c3da844d18821ecc4c488ed134226dc56249a193424522620cac315ee2a1c5848a6f008a43bc7fa848c93431ecc4c6881d0fce102c67a90ad0f062bd20bbc0991ade46ba034c6ab232a0fa41fe809b05fa0be46b785f102a646b40bb801d019205c41b08069238e1b644d08f7716de46ac3dd87b709ca1a4a4d0c3670d5610ac36d91cf06a20dfc1d691b503ea112c25184a10e0e1a548dc89a10f661e948c68c411305473e8e887ad1306306445b87e71ca23bd44dc89f5145a38145594ef5863e3bd2034c3670d561b6c2cd8595092e1eec2258477236a1bc437b83510722411c8b5800b15462acc5588aa9078a01a20bbc3fd013635bc2f891ad05de0bd417c82fd0d5610ac0498a0302ee108c21d843f03361b641a891dd239e1c148d580f91fdd473e1fe809b07d247448f08709239e27ac5598b0715aa2b8c5808a9f063e477a8f0c7f901f21a648d851cf87fa0bd417e83e90db61c248e751df8d3e436a8eec6d907d2164c2cd8357022a014414391d30e0a476e2d391d9a352475e6f780332291474e36d91d315662b545868a71153e0c7c8eac3af0eed474e8e791d1960a418c57f51cf8f5627ac4c18989183230b44768b491d8e1f9c72890d51c0a2e465c889b8a1ab00ec86a8a23141947262ce91c8a39b47342f84e519ca22a5a8e6d1ad0aed472e32f8019002a270a8e4c5950b263494236c11b08da010a8e3c49723893dbe04c8f6ea38b108c23a51c39aee))) (q (ReplayFast.packedGroup 6 0x427c2f986ab08561b6c24b84470e1e480c11c85930c7219540058aab19fe2aba897c9eb0f5a260c5ea89a1238508e624b909f09d208e42c94f3da31e3cf43d549a18fb20ed463b8a8a8f6b0ed41e28a8a8cd7044469243958fb236343998bf3155d02563e48094855f090407ec04503d5025604a86f10e121c1c07e87cd0d5601a421586db072a268425182af00162ac45568aa114ea2acc5548aab15161d5c6ff87e51306262431c8bd511da397c52e8e970cd631da157c7cd012a1bc462086db0f9a025438386f10e120e5403486ab01fa268425191530f561c243788989131a2d2440e8b39229a0abc5558b0115023e3c53442af8d561b6c3ab8a2313761f9422682370c72164c2cd912f0ade00fc9168215055e0bdc04d82eb0f694536578906915512ce65568b0715e62a0c7c78a6a9343112c4d086390caa197c23b8b3900162ab46dc8aaa967301c459c837f0b9e46d42cb811b22f92ce671c8cfa9343112c03891ed231617c4695859b06ca11dc04d8254872b025437880fd0f9a01a459c8395243a469c3ab921e872b1bc462086db08561c1c37887090ba2453433485570e121bc4383842b0db617441f089a10d5616d42bb80f301d20e544b18139049a084c03587930a62195c349413986ba04e41b2514d8cd2155c620910913431eac4c18989131a2f544768b49103a3b1c4d0914d144626ec3ab906300760b948c384550fca070441584571262194a8c3c3ef154145364e88aab1502484c534837716020ed45f9840d181e1ce40f18f24a21316d48645073831a104a59cc0950e0e112c8f686f10e1203f43e686ab00d210ac36d9073089601c48f686db188227ac3d6898916922ce431c90e98fca1fa47dfcfbf24192ce636d85f102a634ac8e7920d24261d5c34f8b38a0e748a48d685f10c7246d4620834b0f560dfc4c487e511da26843f48fbf8eae484a761c51108ed2f163d5880f1d2d128e32a859d239a35bc2858592826f0eb40668350812b03f43e68069012a04dc251871904ae10ac36d827d023600fc0fd920b23721eac3f2898911da2d2476387e7241a484c0e089bb144600e4172823f09fa3efa332cedb0d2d128e35580690946046c01f90731ade47bc4e7824f0b22163c8e6918a894748647618364826f1bd45e29188812b03f43e680690946025437b81370cc93ee655689bb155504de905842b0ff2310413e8c6f234e195c09b91cd0be216d48e04137a4161b6c28181370d3216d40fa87ab02fe26244768b491d8e26543f287e7241a484c4dd8a2305ca172439c87330e7627645994c6f9ade3ee48c34665a41647b4225807104fa34ac8c345ef955e00cc54d45ed955a00cc54c45178c7217c204ac0690d561f3407e84a318de112438c914d0a7e145c2f69073012a48dc08691088bdb35bc33291ef0be2094c87480c9819200fa28bcda524320c748f782b3012a0d948ee86cd0d96032c2f785ed0a2d453603486ab0f9a03f42518c6f08921c648a691b70cae41cc04a9237019217c4917850b0db20d641a791bda3ae470a8dbc7f918de1c646b791c723de03e412981370db216d43a391c1230f35c42f8514d80d21aac3e680fd094631bc224871908561b6c6d29219063a47bc1598657012a0d7c1b291dd06ce1b343658577019616d42f785170a3245343d991b8a2ff0e6c4b8514d931223b4903914d0e961f9c3999210a29b2b045428e9714d931be225842b0db61fe48da8c6f21ab46e43d58983249a2e945858adf15a2413c57a4c6f8896139403891ed0e3231bc69585f10cae471c8f782530db20bdc10a923706a24532637d21923de195c349869906be05142e544a38f9a128c25084470dea1fe49248693178b18e41ced20b0fc903f63e686ab0db602646b7922b230e1c1c378870908ee2f141ce80fc8f232ab45548aab24422a921cec0970de21c2404c8d6f245601a41b2825500360d7c1b38213046e1dec38381ad0d5610ac36d839d237a45fc15a879118832ac43cac3ef23a11e463d98989183223b45a48ec721aa48748d389bb202627445808abd15e245dc7c2439d8aae1bc438487070db61744334865918de280c1ca82b518821e543c882d5073a1a5a620c2b50cb219a42ab86db0ba2485c8db8793073b16d41ce87b3131223b45a489a113762c049098c4081fb02646b7922b08ee2f1422584e501f917165598aa90c0e2a8a07ec09700e60abc03880990ef648ac8da917f0cb2485c2f8815302ea0714048917d0d2a085407e85cb046e17141b391cf241a484c4dd8b4913121eac927c3ef1561461e3e680991ade48ac034827d230d48ae0ea924ea30f01a43e69187088e1c6404c8449012e1de4355831d013248ac23a86cd20cd48ae04b8cb924560acc0ba811723ba032a927c1cd0be1493690e874b234d485e32c924d0be1461e04c8d6f012e1aac90b9187012205d42f886390cb2198490e8cf519822aba90bc7f90946125c37a9217249219842c95249a49246e28d3c7df234e2aa2926c1c50d31439e1f78aa9028318fc55241378aee1a7476d814101d204dc1b190e70081492e1be834aa49346c41f78ab315522a8c68c8aa4a48f0e7c0dc8162a48b0b043c3524394c2384453c524199f22a0214dc3a507420b8414d523f94f633e456f523da0be2ca291dc4a309421a5291cca0f1481401e80387aa849f) (q (ReplayFast.packedGroup 6 0x34be5838d211615343600a8f0e9883185c8c14a1b8ae615ec07a85cc93671d8c4184637846647da2f2c75719dd12864f59181183212822e5c7e918261f9c8318763149228444ea8b07157e2b745418b2f08ae19441bb8d2f1062303c41244a18fce39441f39063148a28344e88e0516010f9e5248a1113aa38145834353a0964792158c2d307cd025603486f30f9201a425082b10f9a1f442f280950be610ac36d86f108820d4c78191b886a7108c2c9859b0de2110437b86ab09d246f41a983550b5218da1a9c6f1084617cc36d913106b21b643a391b90f56260c5ea839524221f9a11cd1d514c5084e1e28a9c80d31f2450d870d056213a44d987050fa2025421d8423003e007435584a100d210ac10987cd0472186c1aa8ff684731b6c2f980750c6e0d4c11c83ad1f920e0411b834f019a34349059211242648341ca8d35233d0d4e1f0835306ca0d743db87bb070e047c04c81c720a90d4e2e582548427352c2c986370f76069c0d483530425286e3e487cd13661f4404a86ab09420ac436d842b0be6310400e84230b263cf450d920e9fdf2c1c90890629e7b266460c91aa943717cc4d08cdf06aa0d4450d80fa9e073cf48fc4eaf8fbe2ac2620d1f91e7a310270dcacb0a4e2ad2501cc77153126ce2208e1a8bc7317c66441579a3e115c0ab45cb85e64622250c5e3056301a470d801d003e109421182b10f9a1f242e585f10fa21c142508425003a1aac7fb909924562fda250ca031fde352c25084e501f2026c379870d04aa0d941ae838708f1172e2e587cd056218e4379839c931f14543bc481793662bca2e5c7cd05621f4431c86f921d10ac670d8069131e0ac421d85cb0f92007c3e687d1084610ac22091fb0db643522e5c01d084a280c91d84250f921f343e885f1003a280c2158441087e172c40b809901f21fe434c48178dee1f2435590992379172e3e48a030ba219a436d85cb0afe1fe478184ed2372482c3d5898911da2d24763839d0fce483490981c11376194c01c82e5102d172e38c86db24161fe462086970b961eac3f3838313124834909835d16923aba158ce1b131e01a415887072081463e5838af314d62a646c6920d1bed410621287c9003e1f442f8801d0db61aac22086f10e12463c8209099a132488a8c7c423003e10ac0058ab10b8a47ec8dd42b19c3610944c787c9003e1f343e885f1003a108c034842b0db61aac21d84410de21c248c7859b0b2648ac69585a9213246b4037835105620e441ae823704aa0bec8e9920d242626ec5a489892302493a8c7c0691c36007400f8425131e1f343e886ab08761bc438487c90be241040a986db213246b41a88c41230227ac4c491cf1692461c9068fbf2426347c1f78aa4a083025c9159040931f1f243e88e1b00d246cc3e68639084610ac36d8441131e0e7486a865f0cc200641298c6f9a1e1b624c7c43b0f9a18e4212801d0cae195432c801918de1bdc8c7825306ca263c1ae4c6f8f9a1c649058c6ea3671f443e691b2a36f047c1b251b38c721bc487451ab8f5631028c7c5ef198217b28c5c883047d462617682d4a2cb150c63d50fb907643ea897ca810eae2a0a87dcc7b0f421b0a84fc2a104293dde3a58b0a977f2efc4e04e238d922b4267ccb0319f22a0a70dc7d10129286e1a88143069526ce3038ace931f0dfc23c4775a366005a366c017054a093410a4479a456047a0c0c09b136502ee91b90c0812b1f2404a87050d9a02ec84f818108f117a63a686c488f3185438282138f9a3fda0c0c61523f902ee0c086cd012a02ec37985a123e902ee04a87050de61c3436681810d561c2c22487cd07c201a42bb82131d1a11e405d85f10c72475c50d8b0a817702ec2f48fc688f31c1437987750e1646ac23c898e842703cc0748387027201d40208e91042643ea4c7c57708921c2c3828e8d131e128c2f892090cb23b6c34e87b706be031490d498f9ade17a4281c0990a0645920c0c6cd012a1c2c37987050d5601a40c044a381f2026428391cc83032fdc1c0834f0ade03d407787cd186a1ff40c0922b0946047a0c0c7cd0bd202ec6b7859303011b3604a870b0d5601a47bb854123da01c427287cd0d9a1c1438686f3131e1eec70d498f8e0a1c34711898f0caa4762711c7050de61c348d58be51c370d7c69585f10c721fa42f68db924252f963db83871f951b3635586cc931f478c2ca49458a8643ca366d1b519591b26585860715e90bfe91a8b0084730d441a5838d01f502563e48095213e1aac11c86f10dea1bdc2a08571219e185417f8b0915622a1c58685f307de1b243668be51c362a72366c351069e0b344a246c995ee312c57042ff8472025437a85410ae2427c35580690de21bdc2f986db225e185486786f10be61b6c711835105a20b342f185950b261b34364847305fe48b44c78119011d388e71187ab13062f54804c7cd072908e604a85f30d561b6c11c87070e1215042b886152012462455849458bc6165408d8359042a25128c4caf7150e2c345f98cf5133e20747c78554a01318542f9900900161eac559898317aa2682804c5f306a20d3c1d683670f5a260c4c68bd5103a1f645598af920123d145384e239c462aca11cc2391cc71f348dc4239812a17cc35586db0472150438c85711cc545f636d80929cc740fc3d5898317aa26847318ab28473) (ReplayFast.packedGroup 6 0x1efc1b387cd19de0f9c55589d1141a29145668a9723ae29a2677cac7154a271451c8a011522475c53143e787ce28b44fa918d15422ab452e8a750942115c37380450d3e3bc45118cef12a619443f3839b07e243521f3c3b524fa150c1da909720820c7c59b88a9115a21a434f920d07cd425e52d831f07de425a93ec9c1146a27f455a8a8f14c229e41f78e0508ae1b9c02288ad11d612346e28d12a4f70e3c3e251d787de475a84bca5b135a27a45108a6b212e381283ec7f720f949e6167879ea4ef1ff492c5275a4ca1f7a939c5f123da1ab2938c89312e545368a68af2a18b1ff4862521fa3e20ed44e68a091482487c54a526d93322682935c38f1d99499e4ca87dea4b30e043df51d7876a0c7c8eb521f87de475a517caab159a2bc454b8a2f14d14856754838f14e1475e1b580db1ddf3bbc70240fb81f6487a063c0c7069a0d3c8da925881f71f3493540c7818e066407d4d458b5e35128dcc7cd15592d1e3d28b47069928be18f8a2ea32326848bfc807025d3dce5558b0115e2484c5348f7323a5139e273879e81871f24061511582364302395c72b0ac1128e2519214a2231c3401940c3a4da030c5808afd0f9a3e52061c23d0e1a030c93691c3018608f4386926d0f9a475a69ad17f091d26563a68b0a92332be45388a9f08f3484475440c3818608f41c080690e1a34d434890cf00ea42d48dc85730b760f941a5822b218200fc260847888db09547e443538c2a16cc2b940c3818649b490440c3847a030c386870b24da0e0476589b3134a08cc860811b06a63b2c1c085a708da444488a834c86a71b6c936823d0f9a0e0490583530e661f7c556488f911e1afa1a9caaf1606276450a8a4d06a62bd2061c7cd047a1c2c93680c315aa2b8c5628b07132a150c22b895310ea1624080927081871f3411e870d0e1601a493686db24ce030c3998abe8187499c1c0920b0e7e1ccc39e86b3155a27545088a4915062b3c56e822b2322115c7fd90c10202162448a891916923df400187e70f461a8406182e6a4cf482c1c08adf1606466c8b7869f18da499a938cbf724df0fa483149b3870226ca933cbf70202499a64fc217193d2d862e08b60a4db1c1411e526ba43a1d5c8d349b39d9633ea1a9c3530e721cec4d98db8a4d318542d980950ae5499e8e68fd8a4cb1d5c56e52638eae2afa930c757159d497e57981e914d54976118903ea4b70de452d525985a6066c03a5257823a349292ac3af1535494e0e481d3029d0a861e882a0a4a32914927cf891461493640b8b06a4930c048fc523b9602459456a4d3580de34d291ac10f007d48c65f98aa8a4571e94751428785a60b44143522986da2a5a911c5ad243718e472e42a98552085290bc7ab17bf2f7c8155209961638bc5595207833e06841a6520594ba2fcc53847938a92037a2bacc770be615d2150c2a1044e1e4a901c31f10d1251e00c8946a3f70b7c25c51f9875e0db420551f5954a0c7c54851f195520c7c54a51ef814e028c33c51e599ea2a2a7c4c0a7014228e422b848e945718447c449b38c8619147c58a2b104a26cc3f351e387a248c28eeca9907762ab28ecd03d047d4756116924aa3a72fcc55551d1933238148e7c3f11b19473611b835c9a1b0fec1fc8d0ca38f028c05284109237005448d51c185a20c628ddc8fb0a55414e4c5893f03d2340a805c6430c8a2ca4599860d07921f627ffc81d181d36f64c6881d13062f541e48dbd0fb13ee601d80390d8534461848d1086630f341984f9fa09619da6c6cb2f20a5359e3088fff0fb11e561e1840c8b9707140cb81f48a2f1d5c1a9c999129e359c8cf423d8fa208f455887cd0f290a0e57e89bb160508f611e8282868f0ddc1bc8a5885071f243e887cd24160a0c7fb87df240a4842141c7df155d08f614180690db61c2438386b3046608ac3e887cd047a433c69a857b00ea0d1c8608d2b246e130428b90e8847b08f43e487d10f9a1eac2508fbf130626244c68ba517aa23b440e839921d2304c2e58b0115022bec1da8b2f06ee1cec1a9840c8b97304c3ab87630b96292450889d5160e36345418abf0afe2fcc5978377181e181c206904b1f3d12865558757155908f63ef87d10f9a2aac5568a7515420ddc66887e5131218e45f888ed16923ee45118d1f0fce08dc2268aa51716164c11e85ce85071f34250870f0e1201a4359828304f60d741f48ff689431f243e887cd0db646f42508707201648425a6cb4d191546e6077857aa3671f7c55151ab8fbe2a2a8c4c6110c1e2092086c10d007d460e35086bea2631cf45994b1b985a2c6a69ac0f71a69435640988ff21a92c6e58d8b5aa1cb06fc8724d9f87760c7c1cf423d838228b44fa857f0ba219a48238a5d008a08f47da84f508aa123a11ec23d1b3d43960da8132a1ab123424784d30a5942660f18b34a017402c54590419ca21f7a805c7ab0ba2260c60c8bd5185a22dc84c800b1a7e19a426e9041201641a4541500b87760c7c1f78e7f06e2418c3f387e918262e3c1dc8a491422402a84cc9891692260c60c89b9145a2a845558a75155a3ee43ab91f114461f9468f844d09fa114431c81c1154a290c191859b12ee040408a80b918462972820d04115f541561b78130a0830fbc8f84ff7a4161f9a79ecac508ae2b8a787c3fb21c93c0e3f4917720c647ca69ad0cf0af5)))) (q (q (ReplayFast.packedGroup 6 0x1ad2165c2cb055945461259150a6270444989504d807600dc8268a00a67f1ba43758a76a67b07a452f533b800a2a1299ccaf10dba2bd299bc6af045e01d299ac2311ac6492a999c3b116654cc637992cea65f00dc6a450b18e0242c2996c60713414cae57886e31575126e24d879a84931c0c1244e1b9c362b42994d1c50d594c469888abd0dd22bf27f6cac715a22ad47f68acca64f2bc45658abb22ca2b62992c2cf0f354c8e18b82d48513013414453218706013495f531f955e1e0c64bcaa9192e297226cc4d909a619c298ec46508514c6e175828ea63338fc3cd53178dc61b940028a76a62b0bac3cd531386fe0d7a988c6dd0dc62b02987d309153d4c3611486ae87cf143c1f3530b93d63bea984cef515654c1e18b879aa60b0f1477d530388ca129a124c2490dad3d6e125831a81233d6c048530186d2296297fc5bb258d4ab60fb819f034615da953d2ad14a64a9a97ec5b718292e263858b88a1631dcc85852fb88ea4b3a97cc6af0d5a08d4039844aa5ef092c1c292f59782369a979c7f30f794bc65508aaf0dda29d2977c50f084e4b3a976c7bf0d021f0a4bec38d12f912761c5849ca5d7481c0fb52e99596490c5684c7198e2005a973c5110a2a1b42972c2f105da1b4a971c2f305ee1b4a33dc67b0cfe1ef2969d2d315a14b862398d4aa5bf1a143de52dd95821d2c55f4df580e237d296dd2cf00da2d4c36952d985fa1de296bc76f0f31010602080430da94b566d48074a583006400b92c0a26b1b5436882fb0ef1093e89a824ea5a71d2c567449d8f86127414652d1870a369a967c6d514a61b42287c50f0a161b42966c6d30a261b52931d263157933be3fb871319dd32961c28ca4a5970bb43cc527b85a21e7a7f1c7f7218d246e93d8019002a005c88f89330276246c4a0854308ae1b9c7f152c9a0961032963c38f1bf14b169308acca58727545088a4916694b06021803f0b354a9608a8387254a38e295fc315048e0a3207dc7d101f54af63898d44a5771e7c3cb82f1063145fe303917f18ed4ae606d8134a56f12bc25684e50a794ad61c689a6a5672aa45658a67152a0ebc59b52b1954240d453a52af8b5636ba956c06b063536be1c28dae9233246457e8a810dda2af25ecc38517b14aae579925f1c5a19da8e5c65f0cc2472a652c3f919494aa621186aca54f0bc41464c01822a3002952c06d06c14a8e01f804106c14a864838c7ea2f708c48bd529f87f6045c5fb48478a86211a94ec2330d5d4a6e80b90bb069a08cc0788074a5331acc04a86aea0671b7c8194a0f8c7e181c2a18c771fd226644ce8907115624fc5a18fa51db219045078d48a52f0f147085295870a37e2949c527060e1e1a8c1c45923054a4641088250092086c139528f88561232941d28312753dd62e18f7492f316f44bc528d8e1a0012945c70524b103ee07d863925131f348744cdd974a3372943c1d717ed4a163e487fca50722ac76c4b47974a2f545a388d2a50308dc7e451438706450a93dc015003249ea499c0150032005c499527b802e25726f8c5bf0a7237c21f6c3ed1de9489e06e86090ac52f9606e8562904f1d7c41343bf8e7e0efa3ddc7bb17c9445600d911496cb1bbc5b2521f8cd2001a87ec54521f948563be921484cb14041324e45941e3912854c0a52151308e3778c22a21f069c88751619d9a458282cc6e720b1231619588c4a2bb1a7c8ae5139a272052a662c5f51989485635b920aa37b0c7c9134b8386e22e0a760c2531d8142fe30f8572a13715c485f4425884a426a8cbc0a3014a104a320c641208707843394f738ea20b64360474f8e9e2ca2765c3f10ec61fb26e4c0b5053503ee3e480fa9ac736ec01849b38f3e37cc29d4517a40622a459b40fb818603ec28b85a70f860e0407d80c30a2e169c3e187bd0fee0e143e691bc8a2f145c1c089b2945f2fcc8218f2c9367145c3e689b315662b5457c8a9f2352484490a49b38a2e03ec76583851ac2001c5178aa29233246437386df1509246656086e114ed145e3e6920f0f9a453406180fb0f8616bc6c489190f9a337c6b189b9145a2aac4fa8a5d155a2a840f48005136629d410b86e706ea011405785171276339483187390e76473a6b1c0c301f61f0c2d78d8900a224643e68cdf0c0e358c9098a691ee6474c1da81e906ea267c540881d1b91358e06180fb0f8616bc48c87cd19be181c00290691ac62ce266fcaa319be2b326e4c40f046237228c7d19715e9246607d80c30f8616bc93d87cd145e24645594a2f945e463c554921f14cd463e30389a11332267c483881d231e1d5c8d587df025e297293dcaa3159a1f3466fc3ef20c62b3a5a3ccdf168d49ce118924a9953153c654526789d21ab26c6c733102d0f9e6b786ac81f7030c07d83e715662c046c6926720fb1fdc92c4d8d87ce2c0490483e715662a7c1d7831f15aa2b8c2a18b0101f6030c3fb90c7212e2a245388f670f9a22a4583869f10d133be2e0927a87cf03ec06183e70702496484b87c3018e16f4343927287cf03ec06183e7212e33bc83e8a5d137228b45558aa313ea2a2c557836b078a49fc4cc8e0518ee1cfc77883f10c1e363293fc0db120e22b45fc8dc5068149f61e2833b115222b439e873f11c6474283ec3e70f9a41f284bc5c11e4d41f690587de87cf03ec33480c30efa1fdc83e89ff218e) (q (ReplayFast.packedGroup 6 0x164a234c469138d349e5758adf153629b457a8b0b0c7607a42fb8d269fa70dfc71c4e698b623c32087cbdd0b261654087811318e244f2722cb951c8900b62df804d005900be23b8c55003a00ba692ce691f9533b66c987e098db481c0fa4c578e0e4a7495d4c3d81ea16d47d34c1f809a397408a8ced0396315a5a9d1510082092c58e8b5303a60d825cac7e505d21fa25bcc70f162d179632485e492831bb45f888ed19b62de4246403d8e1625ec2238b89007a12c43448f508f130e1454144d98f06104a09dc5a725e502763f9878925bd023e0838e7d1d2d01ae05e8c22802b01ac69280150276246c3a3808e802b34940358b950029006626c8560802f011486a40158032005400b90631282307c88f90230f9a027260fc7e90c724622505cc5d0ec213f436249c38f460c841918809148620d43b186c092bb1b8c40d885e92931bdc36a494789a2177a492c92509ba209430982c51de516162a586490bc2161420f84ba92670db47024921a2be036c843402d8a721c542574021802e005400c802d004234940359093123731b41b2404392f21c2c89a87bc805b00b4021824f8fee16cc38287bc8087251c00a8017003200b4127911f1a4a01ac021424f8b42270a021cc5106c900b695189211a4a01ac5b789270032005c00a895d005a1fc43fb8c3d22fe251a016d257070a00b488f8c1f002e0064692806b16de1c1497c402d802e006400a9257070a4a8c4908d2500d62dbc4938043005a1be4127402d8afe005c00c801512ba04ec07d8a0b0c92246c2a180db002e006400a8043005a211c22b89331fa632c44a3491b81f6282c00b8019002a2574021802d0bfa17d44a489470f8e246c7e9c5bd1fa54a8e1c392578032005c9514fd38e223f4a89ac7b70d0612ba352c64919fd15362a686a511a543f63e087c30e261ff260ec5a518393fce3cc93830f2d3d86089810f18e200fa403c80718ed3d7697292d6935f16440ea92ce909f4b9c4d792ce83cb17d40aac63d196104b602285270bea151468285db1d3e24ec25984b510aa23ac23088df11ca213c39b8b3303ca056406c8155021604b20a8c5a1071a432c07a814d1fe6054278cc38d1a4638e40e492ea9ddf11ac6858f5d0a1244d246dc7a506e60cea020cb1d08e2092c37b92cd22a23dc40208da51e32495a0d1c6930d36068c0fa432f97aa2e942a290390ac20b1c0c784db104a2044033884511b6258487e938901be0cbc7778f6111a54e260078432a1fb2e942a2856109b6234421687411dde037c05b80b511a61c8c87e4eef974a158426d8b431dde20029c3c00f016a43f474f84f909751af618786df0a4e01140f48679127624f444688eb12da336c24786bd20654e162d98fb6a70714ec0398318a6670ecc99953818c7a2bba9bfc7cf15b9360638f85da9a933adc2bf8f5f209e41346c08d48a6fb4364692533184a24c665e0835ca53f1f3c5794c9f993e04d26ceca7f14ce0dd46ce52458df24bda891c8eb1d2d41f656c8543159536b637c907c9a8736b49ad8ac6823304645d8c22b1d29046637c811917624aa47074bb197621fdc6a181189b5b4d6c6d64bb18df249620baca6319ae2b6208cc6f924b21be402091230232045c5d84119a24602643f881190df2010494e80750d5a111427084751d124a7c0ba87d2a2471be4020915b22464912943c09b0631491636992cd0ede00528add3450eda4cc2891c11907021b3c94686f9253a448c05582f921e1448e23a809b220d046637c804117ba448c08c92cf002a294c23592e50f361e643fb8e3e82331be45ee928d253a025c08c831922b648bc3379318a2471be402086d30daa1dbc891811916dd2ec60b48bb0a45f19742d38594a35f02a409a515b82321b3c943915a9a871d9c37c86ad245e1dbc3b68005253a10ec21f801900a601d46298381240e46bc6a18c6b023a4a1a8d7c111235d07b608881ed235f03c40a34d439a8610ec2e34175822e05d45fb80cb235e03ac274807489ff235446d883100ce13fc92241c5834207140fb537b8b424a529bcc63d1a093db62d08f6d16a94dde62a8fc6818b15e401780c5003a2d547618596a6eb1fcc5b041f9838e07e29b9c5b325e54dc61198074a6df1fc49a789b30f7e0b3c13f8318a6db007c70b536b842e0d029b4cc670612035c599536788a2115459553659a022bbc57c85f515a9494e2fa8cb09ddf0c843a086a711a5295e1e28eee850b113452b427b870e03d42dd90d10f8609ec142835d24a605429b1c70125ed494e92992eaa6c3125422584750ade3f7a9afc4270a1f143c26250998816103418190989a93204c47285431d4e16146a4800f08bd4d76232843b09552f4e56a8ae315de17d45e95359a6b64d642b1535b8a8a150c56b53599a0217d4577535784460914145443788ca10da7bfcda704962f021f5c30307d63dfa4b4c373064625a29aac447132d4d4e07b838118a60d3c1a686ab035215f2865c0f7071a16ec8658150a69f4d44356809b05e24d3c3cb53518d5a37cc3cf934f893e38fa40ac3c5061e2054205534d86562682485c36b078a17f4485534b847a025485a80faa6931ce439d88289283006400a801712814d1e3808cbea68b1bc436852c1957a40d45405189802a4b021dfc73f23120efa5a6cb4d0f5d4d0e0b183a4a547005495153418462) (ReplayFast.packedGroup 6 0x4a126b9c5bb1ae51a2e37989fe82a30e342d790c902a21a2c69941b7836e0ce26f3ce05078a379a89ec3870b5e397459093f3132244f29f9c5af164211cc72e81d72549447696d92cd25ce0d6c88e513da27a16446d253f183ae4b6a9f6c6ff0a294fae2d792c69ef303ec3e187c90f8249a47bc53e98d22433a9f3c0f51fd54f662db93b0a78b3b24578501d9b72288c31c844d1f8d31162dd838f2039145628a8c44a7474d8c07d53758b7a2da29a7c5bd00a14c062118540a55f1bcc94e51699f464872899c38520393dc623886d09cf31ccc5744dcb8cd2002c2f78d5f154d346e04e937515e9341e6808d1a98c3241c81b4c5f918e39825a2cee30bfe2d144294baf975e4c0452d4baf86d60dd45394b3194b600cc52e474988ee141404c81a28c1344cc34b43078ac62ebc44841bfa55e1f1c9bd809d27ce03ec3868d4502764a3462f81bf15962b247258ace837f02749bd870d027635149f380fb1ee24a3462f841527d606fc3d2934f0a8a45a49e28aeb1392281451e8ae501b6149c36f81e906d60c1c30286090e92215c457893d1922341c33b8101042e18e473c86b08e931d2436f85450d3e2d244ac8dcb0e6e2cc422a882507c639c410284b8860f07a42938d5318c224ec49e88551b96120c09a41bf8e1a35149bd813b27ce03ec94681bf27464f6418393ed14c94f6654985f519354e8e0df870d027635149468a67152a0c1e06d8e410ac906fe386813b1a8a4a3448688b3037e299c54a836b1c3e2a5468387cb23e106fe5d28939121a216c484896d0e1a35149bd813b013a4f9c07d928d27d6317c9d18aeb1392281451e8a6515722a4c3a48c9103d2149c36f8d53206619dc39a8dcb0c1213f40df8306a7472e9449c870d1a8a02742fa93a314da4de452f53a3813a1c346a2928d174a24e409d85f527d24e8a62fca6915ce2bf45668af127b22af471385f518bd4fbe066925c9ee30e147b8824512c626441f487c7013a4f9c7fb4f718e1a351404e83851b620144146831b05de3a447b8896298bf317c6a953eda6f6027407d85451faa389c6af8a6ca7d72bcc5358ae915324fa62a281e49c4f29a45738af11c4e2a5a9f3cb1d04961c342398d651a8a11ac028809d070a4a9a9f2caa7154629747ea8a8aa7c71bb47208e96a1c312d487053e19b722a624d5c35f06ba26ac00d8254827f04fc1b153df8c921fba5a0c5c116814f7655188cf15954f6e8318ae8a7074e0c56453d995ce151456653c59572151455a536994fa151453c534f94c2151453251b7a6d22ca28b4ca930a8a2a3a6f9c099012e1dea3f8c3ef154d045e5418a77230a29ea065c0cb12c500fe08b803e893f0e2c1a6409d8e0a1fc43de849f013a1c1435787f10f7e09fe13f8e74893f027438286af059e1ab43f885b3278a1efc13f82352576007c8b4409d8e0a1fc43cf8799013a025c17e82fb0d5a1ef49a88bbb0b6617048b4801d236d02763f887051be61e643cf87c70d5a4f143de877b093e4d442d9868501394b2e17d92ca9ceb4d449a786ae8a2b16ac37f846b1cea14549c853d7945a27d404453d585fa0d929e9c7071b514f465ea88d10fb217741d6815307554f3e3e79126a79b00cc53a53cb955e2bac8428adea7932a1453a8b9715054dbe5608abf230e3e8a45dc3a71176177a95bc63f152132fe2268cbe9a7718ec69d4d0b8f861efc2d387fc8a1316ac3858d0b08d619bc28492b69b2710fc03a4cbf8e8e383a4a4c70d197d02763f887050f7e1ef435686af0f961f846c9936f08960274211827712914d3e9a793c7859e0c629e2c80b0fe21c143de929d22564d449a78318a78703c49e1512b8fea18a489592baa7870dfc1a653c192c21d12075c0eb12c531ce63992baa2cf124c8b3409d8df21abc35687f121122eec6d6876b04a24be411a842305a60b3c9a287e1013a1e7a81ac6ed20694efe1c693bd8b823d4a9ddc5a70d4a2b1a9b8d3710695302e3768375061e0ed41f78c0b024914f69ae84650a7a142470753b98e0235129dbc217015d4b5638592d4a247448c49d48bb914a22ea97ac24b0dfa4bd29dac37d1efd4ece2d98b66a7631f0c3e087110ff94ebe09981350166038a98dc7970f3214c4212931b0e611dae96693290da91da63b4876b00294eb60e481c706c944c62de87fc9de723244cc830d165e44c25c0c77117011b5e1e28ef2893b11cc9738fc6811f0c3c376808e87fb04644be871717ae44941258cbd03a608b41fe904905fa127436b53ab99fe4ea667a8aae980707a460148f787d2369a320c6410ce2058427788f6a74f151465853a581b607a46018568a7472a6c52d8a951aa62a329d0c5b3222615dc78380ed81da258a9cfc7f7273b1f3c1ce539b95962b2470d89f288db0e04860809703a611b281dc545206e158441e80d901a240ea9ccc76307ea1f9a9cbc7cd01a61cc272bc6a11cad4a9e18d8097254d4e5623893938b26196c9c8c597135e164a889c98522254e3e32e8595271b071c34a538b8d5e1ab4119844900e9263e07b86270aed1de64e7898f0ef2144c2c953898e9629aa9c1c63d15954bae31e8abaa5bf17f456b52d78da64b343bc45cf8b36165423585cea5471d2c58452078bfa32127c1c24b0dfa3e0a8c4c5c116d1457e56985fd15d944d63b7876d0029447e7d8859aa127192457750878b3a))) (q (q (ReplayFast.packedGroup 6 0x16eca1c497387022aac5578973243616847bc4973a85e2aa21dbc441287907eea1d8a7503f62abc1878a8b06d22aac7098aa10dce2aa43a6850725622acc3fe89730f6a318c40e8c9683f7384c5508aa9013a2acc0fd85bb0b4229749448aa483f7027455987b515161c14a1d8a7506d22aac7098aa10dce2aa44dc8a2d13ea1f0c1c38a5d008a07a41db81fb25122a940628f6d08560404099885310ae215461688ed1c0a423428d905907e60fc4595528983d22aaca1b863f25122a9a1dbcaa1287629d40228aab0dce26e451689f50d5a10ac220943d154a115c31f83b7091950f608d8f6ca8774a5487b92ff287329742d98aa90b422a9431f8aab154236e455687c715661f3455381e9286d2cd61b5913b1aba0fc459a54378bee207e31d881f20f526ae21580c4830306046c889aaa86b1f3455350fd870a43f2630c0db18c150ce0ed8d22a47b1f245534dcba47a3e9c5548dcb154e2acc2fb9435133250caa1acdcb154e3e9c5548aab11561c349358d45154241ec5525433a51a2682a18c70d0d5d48f67d38aa91b962a9c04e942a9f4f170494a4dcba5fe03ea332c0fb15562a9c04e8aaf0cca06fc433c6a515491996553809d0cca372c554466594ea2a2c551809d155e26e451689f50fe62d843e38a5d155a199455087bb8e1641fa332c69f06d21b84187874d0a8a01143f38b4507e20fcc3328431085a1eec45788671f2e0c8c91e47bb92da2d243c3847f1a41199606d85450aca240c4848b5910d223b47cb90591385141e3e4942f15521fcc3128b610b661f043de8b890ae63e9c22487e1034a1eec07cc0f90132141c332542f954e50ae31e91e68a031c1c3cb44ef8a020b7441843e397163e741238fb0865f155c08c80fb09de2a9a0d7c9b90a8a17d42b187d9031e158426d8a2d058e20941f1885d13ea17742ed80b508320584a1581af0e6619cc557893b12723064a168ab10f5e0de4197542d8a8a17d42b0858388563d52277c6690a8a0274559847d155217dc3be89b9145a50b44818ba5120e22f449c89991afe176c33887d909a213bc1638582a85b02743888ab30a8a2aa42fb8c9aa85715142ee85db270e058404284baa85318f455490190c922a92a13c611284b03645da54238c1e508626d8d58a83f2cbc39c8825239e404c3f34da187e63682a0ec75528370fc43f34c6f8c72164463750438c8a410a640c645190150665d2832f206d505e1c194158b5a307a867c32301aa0cf2317c6af271608cc07b85770c5e433c3e94bad975a367aa09c7470fbd50460ea912ca6b300fc985c16901954ace2da85771e0e03a27d7c0f90a0a3eba8f8c47f0ac146be8d78562a13334b46a98a7e9d4b0dd484c42659d4a099285fd13d217d2d1606c8b4487fb43dc1fe49638aae4d62092c91902492056195930a8daf0da440a417da3e24aca0bcc36b0dad03be077896282df05bc4b1416982d2258a0b9c17312c5046e08d896281cb03944b140e981d2258a073c0e712c502c60588962803b00740bc401b803605f208fc01b023d04965408a69157a049457e4ff194ee0dd47f846bd86ea1af2a07cb0b1512049456244cf899e40e2a06c1db0d29502e58f87ad0dca2a126adc5450bf610c46ad46098c4e3f7c0cf8608a81315142fd84d31ab52c8e0268b22a80f190469354058c76149c66386770bee4feaa01caeb15ce3b4c56b540196162c0457786a515c5479e3f28cf523cd4ffe3e78aa6a7fb19045364e6d94be299c9d58e6ca7f72be40f48a70a7f3189c9d053cb845608529d5ca670c7a29929cfcaeb14fa29945538c0b1571458e8b18acca607181c63e52a78ffa226a942d2cd254d26464c88fd712c5486e5548ed31549244e4e08913180d05c60b88962a34303ac1a651718b2a166c2d28476967b150c59e87aea22b150c47150af8c1e0f144c6881d130630b460c91d110623574436892503d535662a18d590f5d3f8621d930297df16945f74d1b8cd245d2320cfe115a202b45608d1b0b822bd42d78adf250a03ec57585f515fa115c83c8911174a3324218842d0c7622ac49d88d1108e18ec2fa85451d3e176c8518db919ea02d43204d1ba50a3f8407d8aeb15fa42bc68d863d0f964eaa85fc115070e014c88a8f19234142be9428fe101f62bac85f902315be42bc54d8c350ffa486c9428fe101f62bac8118adf1fa633d455783fb254a196c72e50bfa15e2a6c7f0928501f62bac1f483ef17ee2abc61a81150ffa2b7c324939ea15f4a147f080fb15d62b4458585fd0a8a02b463b899911560e1c85f83e906be38e40808adf0c9242ba85fcfe1250a03ec57590230fd2486c56f45e588ae152c34f85e49fc34fe42dd90bf15be265c63191411cba0e1c3e180ad1fc2348c3868052a17f02b4942857f27f216ec1c387c30db6318c85f835315d61924942939f279542fe2bf87fd22ea42fc575854b0f8e45c29fcc5bb070e1f0c355920115364a1405693f715be01a4575854b0e1a1b6c3248033155e1f3c8b8520181ea48029fbc1151ed945068a08e5ca7eb16ec3e153f387520d2a9d4c7cb0bdd4a169d493f3120e1a2c3f98b0b1ae64efc568899915360f1481c928515d54fce9f98a9b277e4ea6345913d22ea1ff43e593a8a7e70cac89e86f31ae64a1484b8adf15d62b443798af50bea32d2942c68b0fa217bc1c78df90b82) (ReplayFast.packedGroup 6 0xd745b781d3023d07e60a8832f154607e42d98b690be623042f38aa5216a1bcc7838d57089212749c98faf0d7a4e3c96d88c39d820d92460c151065e2a8c0fc85b30fe6226a2f3c32f154607e455981510b662da455789b9145a27d4a0e8da111822a9c3e685e6918317cc3018601213a1d1c3a98d651652094459982b5274117e64a08aa0866b1bcc9c541f995520cd4557809d156617dc553815102321be41978aa30be607e42d0913d1e9a19848e591351a8d07e61978aa3066a2abc0a886f915520274559860b0c1a046454585f3137228b44fa8aa525ee29d40fc857b0ae603342dd85b714ba2a840f48c6710aa232449d8da119ca2cd20fcc151066a2abc37c832f154617cc08c8aa9013a2acc2fb8aa707c23d443b582510bf211042dd856f118205c40d581f90195230622084491ea21be497b86af00ea39d416787b91b36456c7b780908bf305441978aa3066a2abc37c85f3155202745598f5102324bdc5508a8b14ea0da43da85770f8603341c38a5d03d2319c42986af185a4daa19acaa90bf2137419a45f98c1a17e446144ff954e1ccc8dc4335865e2a8c19a8aa11aae0542243c20f04690cd623e8aa90efa05441978aa3066a3114978848725621d2c6e18aac866b121c1978aa3155211f43be815114ba014419a870126f62a941c28f5b190e42c455643358a4e11f43be89b9145a27d453a92f1256201143aa8335128623c45b1848f09fe377a19ac375008a0c3c0f4885b1126207409a8d2d12ea357419a87d71181121e1978aa31552149c23e877d0be605444b5897111d624fc6e58a5d03d219dc31c863d0c7e2a9c55285a1216a3d347e3842b1742113497884869b970cbc5518d739ae60542197c557065e19a42fa923d0b892d8e3228f9e865f0544554832f16c61bfc2de8c5296c70544554832f16c6169c69dc6f318a52d9ea1a8aac96c7054419791551542155c8c6815115520cbc6d68aaf14ea4bc437993bf14ba25044848b630aca03345b38c279c3e34b25b3c1511b5a2abc53a86f3277e29744a0899b11960dd418789b9145a27d4448839b1d2e1474291838124b20d343f983ad156619942054b6382a2273e3798e4092830dd40228bf11282371469648c3a47a2aca054c565015204c2197c1510de62aa40a8832f154a169c09d9395156617f45538655184e4b8435ec151023604741288c710da644b42f3432f865e170435e88679566027455787c70f922ab48418aa68d7b2974545836b137228b44fa85fd0c22183c5538307133238146d086bd239e20b4412864f1ff6257c3f290130e811af639d91b8865f4bcc559860f212e4bcc5598a8b137228b44fa8a5d06d60cbc3de46658e7e473a197c7f7155e0c1c4cc8e050e7e3fec8e743079516241c4568bf9033f37140bc415182a22a8c07d8aa7033e1c2c18385fd0bea2acc83f8aa8860f0c1c3be815101f62a9c197942b15510cbe0cf870b0b7a314c0cf870b15560c1c3a6832f14ba054407d8aa7154626e45168a8b01b60dac3528aa51b1204ec55983850f6a31dc53a87e50fce40544cc899f0dc20c3c1f887a3129e20747e7873f0e7a3f1435f432f815a067a183c19f155e02b40a880fb154e2a8c04e8ab30bfa067ca14854514ba0c1c5548cb1065e2a2a183c19f03f71fdc845419f82a203ec5538aa3155607ec557819f0bfa17d45598aa90cca1fcc1c08866833f07ec5578aa102a203ec5538aa315560c1c554819f154a1af46e588078b5e42fa35ecaa3154e151452e8d530d7a24ec53a890727ca10969f78562860f07ec557815101f62a9c5518aab084a0e044038307075a40e455987f310cf1f0435285a715490c1e212838103f62abc5508151154603ec5538545155632b41a6917b042e08ac0668a7521820c1c52e811510cd0c1e1838d2c900f2664446838103f62abc550815101f62a9c555874d0d4a1f9c55283e90b4e2fdc7e99295197a297453a8507842e34b2212c1fb155e054455180fb154e15145558a8b0cca2acc3da8c771332267c483881d18fa29747d38a7500a60c3c1b484130d4a076c6918aa483f7054407d8aa7154602743828ab30bfa07ec55487f71776425c92c8aa514ba2a2c201c80718fd07ee0a880fb154e2a8c04e8ab30bfa18f4a168ba5120e24e44cc87e90ce6100c81c41af8bea341449d8939120e2f5446881ae833f17d469d41519c2607ec2d98973155e2aaca1d8a750dc22a840a88aa508ae10942839299033d141e21582170d56425c52e804516c634b2212c151154a07ec55585b312e62abc1a9819f8d4a2a9a0a8c50703f616cc0a893f722810546550943b14ea0544545836903f6141c3f98ab30f6a0f845b385b312e62abc52e80c5089211047b68faf287a04740cf86af261a085c4c28d2d1fbe222c0668d74833f1f342d989730f6e1aac18e898522263f7c0cf86950cb6495c21282a7139e1cc218ec2a305aa0854176831c82a307ec28385b312e62abca1d8aab070200f4629935300a649a455386a5154a0544889807304661a447d78cad069e11047b682cd0ae203bc08e821518da093434a865b11852d9e0fd85b312e6141c3f985e68a0f07ec2d987bd24d22a9c5c48c630f8230d45558973155e141c2f386a5154a031422484410d563db43048075287a0d64151821492e71c145b341fb9c2607ec4b9870518a6)) (q (ReplayFast.packedGroup 6 0x22f440e815113de3f3c12c826305061eb46a08b0893df43842ef85db02c2192c4f74997823e0e14019467b8b421f547ae85a10b2a165c288867b088e3db4379889b27e21ff49179219002919ee2d085950ae6265c062867b0c6601cc59f40c58b421bcc38580c49ebb3d742bc89971d3648da7aec44102352ff61a7823317fa0d326e4c0e1001a37226a8d2e31aa21e6a73cc62b07b618ac11983510c5608cc2b886b2976f2edc1a04d4b9eba3fca67ccaeb27fa3f5454d469b8e661df41e2832b159e2ba45418a49142239e481c83690dae0c3c37089991336267c5f3888d12da20745828cf903b606cc90a8787283a1f943248f97241a1cf428c86390c7a2b744188af30b4e23ec34d86950a5211f46a5507f98ee37b473cc5fd1cf22baa6a5c67f1a96409c83f898526021acc10b873314d634b4541507f8b4e19fc2ca8d4b204e2ebc3f9807300de41fc08d847108461f440628634863b0f8418e507f8b4e4a5411487cf213e08dc893830f04e21ccc0228a6aa0b31f3c583480d9d362794912469da04e169c85a8fdf1db61a744068fae863b0c743e9503b98020f8a813c5a7149e3e7432d92a48ea3180c414474f8ea21d3a7f6c2fd23b51ac68e286b09c770dd471d4feb959a2b3c55a86df1fd93f762fe903a9fb740e45744f9f94ca036c5644f8d8e0230325d6cbad1a7d3dbe3a390609bb30fcc6ec4f61809a4d5c29c85bf1be212c421180e7021a05327abc5f30d293d36190821c9d43196c7504a4f8cba293a793c3f325913ac60f1819118c9394e1bf8fda872f0e5c3ec4e418b420e1c1c080c49bb716843e18c53070e03126e5c00b0fa2047a13dc27b00a5370e39d8db920c63f145114d738c06376a6a4c5f317cd34f63eb840c9a771f5c2054d338cb6197400a4ccd808a0902234c76d08d1126e3a3909c849305cc1d541d38496436437d8da717c2074c00a913505de4afc24d8248992f19a40054c878a261e5a633c5fd2831318e07d81190fa24e8c613c00b023d2fee0b992330fa52cd61c18b3496c711c42398f60966b04545f04b158ca23332509c0f50b76318c86587f71fd525d64cc8c190f5e1fa4576863d15ed24f62ce84730b252306338867309ae2fea29ecc5d0ec2409a0fcc6f7047906be2d48b2082ab1d8444241518c9a0fcc3f44141878a40e2096c7f32111047e0968141023e2a8c0fc8151015a29740d788c10fe62aa429e8a8b127a2a9c2a28154927b1f240d748c1835e04b40568a5d02a21bfc7588aa50f922304553486781b6341a0d7cab3025a02b452e81510dfe050408f8aa303f206bc55486650b562a9466e863f1272335a332c7fd142506be559812d015a29740a886ff023e2a8c0fc85bd12f2314c1b38a8b0f6a268406d8999202a241c45687a50353067c2b3412d82822abc0fc8151154206a489e8a5d025a169c8998a750de604ec6298ab31282266c4d0412d82822abc5548aa1023e2a8c0a881a9227a29742bf81f90d6e26e451684ff14ea4bc40d78ab30f8e2ab43e48aa70c7a04b47ab8d04835f050455781af155113fe1c28b52835f06bc27f430787d201020d7c141155e2a8408f8aa30c7a06ba0d4caa102822abc08f8aa303f2054455281a9155218fc682893b11563d7c22689511c1d06a608f8aa315422a948c68141155e05444dc8a2d13ea0c1c3f98ffb15661bcc84b92f71b42297453a894106ea24244cd81a9107a1992183caa516c22974433811f15462a940fc81510de64964183926c9183047c55181f902a249648448a8b155218ec7f4453d815a1bcc9578381000a4b545e3804f00e20f7429e91a09167337449c45f98b824bca0a0c14114ba17e40a886f91e4d05062fc815116d205022fcc09d1566054408f8aa303f21adc51685f9024217042d78aa9154a463445989991326267448388ab127e312c471863f07e23522459c09d156607e40a88119134117e60a885f91b5a2a2c0fc8a5d023e2a8c2d38aa518fe2434459809d1566394c0bc45f994ba0506554809d1566047c55181f902a204648c88a8a823f050453a8d7314ba047c545836b02a217e435e8aa9013a2acc3da81f9269a267c40e8c97060637dc4ce893f133221540f489b9145a27d41f98d57154234f46728521236d1af62d98b688bf305446ab814114ea2abc0a886f30d7a2aa49b98d7314ba047c5458ab303f231dc2fc899a8d7b2abc6b9814114ea05443798a5d03f207dc55085e79aa60cd64a0893c828305443798d730282027487b824b22a20e140289284828305446b98a5d023e2a2c0fc8ab3066a2aa40f4934d133a24fc89985a1028219ca19ac151065f16cc89941f78de62c5a0d4c30f03522fc4465941d1826303c7e78f8c83531bcc613411f82a20e0408f81a90ade3d4a0d4c151070225fc0d4805114ba047c08c81f9069a0d3c1698d3b0b6607dc3809125209231d20fbcaa1155e2aa42938217085629d49788e9711e223b4449893d213106a61c0897f188a16ec63180f524023f74029814d05a6432c699811100ea07dc3f991b4823f047c2dd8b14823f05441c0897f1542046455781f914ba0cbc2d985a115522a940d4811f0af603340778335049629d46288bf70202011431f8d05127621541ba8130866b0e041ae8b6f03a63c4208fc38104a2047a0d4c151070215b41a681a906690cbe69d8150823f) (ReplayFast.packedGroup 6 0x36cc84e8aea9b6736cc1e28e2d133249fc84e8a649c5b0f143998fda833f350c5638ad714c60f1481c8999115a067c7164ee582763a9e3ef811e9c8b1f346c187cf023e46540199085152538b648380db24fe4b7c2b34d8387ba1c2c6634d6d8e163bba6a9c533088a12c24abc957158d331e92c913118a5010e2d580430b252f3e4b587871f2e507414184d71f650f763e583dc8f771c2c5e743dd87ba047c3dd800a87bb1c2c357870b1b6e1c2c94e822b25aa0f746634d279ada4c2a663c0eb192912b622684ac99471c149c54ba7845201d24cbc0f517f922266268d231cba072c28892a48f132e9c74b477f823e0eec80a4681a072422481b467b91e2216c2fcc1e906ea04ca219c5370865133e3e7811e8867188c7e54335871637e2081c10502062caa178cf8d18ea0bc47ad420b91ae10ca0fbc375008a1bb40f4852718420e6c49f81351d2e354c0668ca283cb0014541413b83ee032458587c91d0e386409d93731f0d04ee70c81f701922c2c3e48e8702761f2c92c8e45023d04ee77281f701922c2c3e48e8725a615149fe8e19041604ec0f28ec484173b940fb80c916161f2474392d30a8a4ff470c8adf0c92082c9298ec484171fcc3df83852751032610592d303ee4ff40648ee501b629344ec8a1523ae0f1455787d1099e3a1a064ce1924161d1c70792a903ee082c70c87d50702342c8cd8adf18a649643fe85bd0d0e1a0490587471c1e11345e383e725a611d419a8bf7246e3d74064433587d2464c3e890231d0d032608080c90b1217c44888e8717aa40e2105c20b1dca3864629820b1dca1f5470c85b324ed082e3ea81f70c823864195820b0b4216cc69387fd0fa2265c3df420b83ee386490587c3132e1f44743839327fa0dac1958b030eba1d7c3208a4d13b228543a38e0f1aca113412886ad0cf6108c56f80b10a9619246e989111156234486e8e0483ef38640fb820b066a4b4c2dd87bd0efe1ff219ac74b241617e456e83351ea60e1c105477f8416386484b45f9841644f490543358aae082c3a581f7160e38642e185c125ba3b1492685271166423a105c74b241617e410591551505082e70c920b0e960cd457985f904164b4c9c481f7160e29244ea8a110ea61d5435b830f06ea314c2de85a725ba2b7437680451b4202243bf888707d21f8c1208bf71112040441d8ea68eff0c3c0448b29110e3bcc44682408bf3082c969874b271207dc58387530eaa3b943bf85fd15d21f4408f91dd063e0dac59b8c2d118e17e23bfcee504164b4c9c4874b03ee360c583420b9c321d2c19a8af30b661f0c105938883bb0fcc0ee913a8bf31e0c39e873f09b23f3c0ee92c284171d2c9058e190e8e1e043bf8e0f1aae3a4c2268d650d5e4b742158277042e2a0c696804504150cd69c4866903ee38643fe833524b23b9219ac74b066a2a0c0fb86690ffa2c1c94b917f11924b4c5c4888d11d64b74716808e866b07dc33487fd0e96386412b87890f7d07de90587471f1a38643e485f924164dcc7628cc71d0e18f40fb874b15064e2490592dd066a4aaa663ce190bf2250e1c393f48bf31f24743874b241638643a392d3128617e476285f51f1e2b747ac92dd198e24ec4558e0f213311346e94f8fa41644f44a1c7c91d0e4b4c3a5920b27123e3c3f98ec524be18f42fa8673128620743e5920d26c643bc5414f8f8e9638643df8f8f04ae1e227c7c3811f1d1aa63549050a013233c08f4f8f8f9617b27c3cec50c7a1f2c78fccf5023d3a1e575874b15d139163f988cf1d893866379920a988f0e342dd90cb27cd291e2d992690f8526564ca8b008a0f36342d780fb27da1f4408f84ff148e141c4cc899f11d620746238a851f1e4ff2623c733150638b455f8a6b0de64f8a283c7d120111216242850712763a1a283c48515d616ac55c8a7d0dda291c29385af14ca011447584910856223428386b2890b291c6c685a10b4e16bc2d59099090a4eac5368a611a0a24ec49c8733120e2f5453590370fb203341d68c950f9e2cc2242c5a10b5616bc2d38d8d148e426478f8e19150a2b4431e80451c8a241c446903719f203341c08c95069e0eb410b9039133a24fc3f486730ce20fa40948485188e3f22722c93b1332391270cc5a10b5616bc2d38d8d148e426478f857f0a4e18f44f9893b1272241c4758bd511a21f6439982c70e7a3e1c2a893690a8a1f9437684350e9a1d4c46a88dd1c313e1e1d6802b0bba176c0c28419216228d47c350b18a4e3f5481b80cd192a28a45398067008a1bb447c848f09ee12ea84cd2eb156a297c66b893b1272241c5ea8fd5206e1f645469089819a3d7278fcf1f14c2386c5688a7927361bb48914f1f8a8a15845d28907127226647368e458fb20b1c640863d1a0a28544ec8e449d0f291c6c685af0b4e16ac7368aeb1aa62ae2523c5a715ea1ccc5798f1f0b4e2bd43998af314fe16bc53385a115963a1c54a8b4b0f9e0dbc523811e9d0f169c57a873315e61f543e7811f0fbe0e047438d0a9b1b1f542d085a72112388c6c685a70b421f3468050898b42169c8448d0101f604646e55089a74634027aec3ad19293aae1e582c51f9935063818c74967f0fc47454263843629344ec8a1504c6180430189ef904a0a0e0a8883120263aaa131ca4d13b2285410d821706d20e4c38d8c771332264c4cf894f1832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f543ec84dd032202e41de8811214a218c422808b06e6234c392839f074a06e405a83a102c5022e3f58a1903f203045ea83bb0fb21374616831f067e009c0c883bd214a20941828d1306ce22dc1f783691b3e252c8318a87052e02d457f808b0e1220040e98b53082a43b22bac8b7063e234c1f787251b3d0ef618f88b707de0ef205ccc2d063e0eec19f8bd50fb2064468987eb03f222dc2ad80b90aea1cec15d83bd074a06e42ea816310c2210c070837316be2c122bac0b90ab6064426e80271022211477543f58236032a1d0d03901c10c160608c2d0fd6322c58440c18fd607e445b8c2d17aa0eec18f87d90e661cfc26e80c10aae0c142e886030742344c19f8027019a2ccc408882d108a22746e483731432276c2ba8ae11ff60b9c81143a1860a22dc5ea83bb0efa1ccc39f87d909ba07e43018029105a22741d085d510fa0c7c46988c51da90c16060855717aa0eec3ec84dd0e7e07e4616832b060a0fd4014885d04ae0dc400583b90cd23c9242ec30507ea2f541dd87d90e7e1ccc45b8898860b1f543f5877d1cc62bb2060cbd503f21fac4d689dd0efa2b4c1df889510ba0cc464b83bb0fb222dc616831f118a0304182833e935b325c5ea877d0e7e0eec39987d9116e0fd446288998182061c8de83a103fe40a444c40c180522f541dd87d909ba1cfc39981f9116e0c7c408882d191a218c43e889d11a608741d080c103fe491a1facbd507761f6426e873f0e6607e445b8c2d063e344c19f8373004e0644408882d10c6211444e8dc9060b156c06a88d3135a0fd41fb8305268526b66cf894b135a0c1264bcbd507761fac3be87d909ba1cfc39981f9116e30b418f85d12072180c8af89c113fa20444168829108a22744628b8f1a260cfc1b98dc8971f2f541dd87d90c0613740fc88b7063e32a45c743a187760c7c1d091bd05c20ae25c7cc8d11a515d62f98fdf22bd137e5ea85570e760eec3ec85f309ba19a40fc8c2d063e2e3c5ad833b0772137c79280cd269210ac72c857710f616d464b8009006a27a42ba821c992f13740fc88b707760c7c64b8ca911a5325e353873b192d2cae50c89dd1655325e45b8e590e4a325a654c5d50aa607fc8de4c97943e0e92646c2c522523b5261bd2e727e126b604181628fd71fac3be8bd518ee22dc1f7894b030e137418f83bd03f230b43ea89ad171e2d6c416821712be1d0474a8c370aae03ec8319162986f2f543f5877d063e22dc1f783bd18ee13740fc894b030e30b44d68b8f105a257c3a08b5b1b3e1c9443e81ff043a095c033892d16bb2f5463b88b707de252c0c384dd063e001c46986690baa184a4d6c7eb17aa31dc195836706d22d744d68a79175e16ec61b49ad97aa31dc3f58b5d06d60d9c3be88b707de252c0c384dd1b3e0c7c1de81f907761f5438989ad19de269c93593f526ca323407d49ada14e27a453089ad252a257c4128f150e820a5c7008725195221aa5aec36b06ce2f543ea8557205e2d7464b8fe314cd325e677936501f602b45a98c8d963a454474984231c292d761b4832b175e29fc2e089728fd72f5463b88b707de252c0c384dd1b3e0c7c1de81f9185a0eec5ae8027016a20b4414882510fa2274421885d0fd6344c1b580e11c62156c0b18083060a234a3f5c1ff043a31dc0c3832b0726095c2f787330572020c3aa81630ba61faa5aec33b067e0da401481ff163720b46b641f9985a2f541dd831f03f228d458d8a5107de31dc2f98b5d019a0cec19f8369042e50c45124b5d9aee28e4625902314824e1451e480f901e494258dc36d03f228d46168b5b1636085c21584470d5e1b6c3d6898911da3b1a0fccbd51a7e30b430385fd148228f40fc8a5116ba036c51085c112e64b1c0194b5d8aae03ec1dd831f06760d9c5ae93bd14412d762ab80fb06de4d8c51241f98bfa28f43038a4107760c7c3bb8a2103f2150c8238a3883f32d74512831f077617f43d48a3d185a2e9464680d5067e085c0fc8e830d69323618f88d300f201dc02a88b7191a218444c8163060a46f2646c31f11a6015c616887b1daa322a5aec5fd00f201dc02a88b7185a0eec18f837107de0cec6cf894b01aa156c0b188d310c62d74182457586de0eec18f833b019a2d6c10b8f671dfe323412b832b1e1627f464b85750f62335436d8b9f13f115d6504803b131223b475f89f9088e16c42ba4ebf8dde123220dc41b1d7d39163018be69c5b2e2c8228e389b8708c41d6924a8ad715c42b58bfc9b6739e47f34b3b888e39e42bd8b3b0fc135b643e821c979f20444148863101210646f549ef822a0d94129869b002919ae878866b06bd1a6e2d48a4e8317062c0c7813487bb29f454988c5154d098e39c8dc2833f0b4c0d2807480870f7438580ad009e360c0cf85ab0f761ff46a982630d5e1f3c4b78043023e504c9cb426387ba067c3dd87fd0cd2360c05685ab009e1c2c23e813b1ada03ec8b5826313c2287452a8a8915de2c2c56a8a71160e2c042a280db0dc21cdc5e7894f0d3645742ff85fb13dd2f3e5858a890dc20c3c52a8a1d179d1a6e483894f0ace0a146974263975e1a6c5428a6d0bde2b445758b03167e036c2a285fd078a41fc80a8999064622b413181788d371ccc34d8afa833f02b46c18baf07ba1c2c722813b1dca1f446d9819f1bdd36ce5778b0b15c6420c583419f833e) (q (ReplayFast.packedGroup 6 0x2940508337111a0ef43a690270fce28841f48375250209c21dec337077a23ac0958a4d00ee01e402b807b00aa01640758a330dc202840538a410e9a3eac4b88d89127e28c43f289f3091e18e451e844d1f8e03ea1dec199070228a219bc12b149a01dc03c805700f6015402c80eb14661b8405280a7066d06660958a4d00ee01e402b807b00aa01640758a330dc202940538199066f25ac837419984ae0664518812b149a01dc03c805700f6015402c80eb14661b8447583bd066e3e248138806866f04ac526807700f2015c03d805500b203ac51986e1033223ac5188f8900ee01e402b807b00aa01640758a330256293437083bd03320cdc12b805311110ef603b807900ae01ec02a805901d628cc0958a4d0dc2066419b88eb10aa28c419580a314423eb451a8ec71356494219bc8eb10aa03ac05080a324a216bc2d08a21146a0dbc95c41998faa03ac0cc85ab0b6e170c2de83bd147228d407d8a2126ca4a8449d41998e16387c0cc4305878a465a0ccc12b149a1c2c03b807900ae01ec02a805901d628cc37080a5014e0664445888d060a25ac51687870f9e04ea0cccca106ce1f0a095c07700f2015c03d805500b203ac5198257014a028c19b8a2902560d9c1ba8a211eea28c402986e7142628d407d8a3d033240e44cc899f11d6207420783e91fa63e220ccc37514420d9c0758257075a0ffc6569023147238b41078b8a82570cdc51480eb04ae04ac8cb91c7075a0ed41f48a2d003b32b464a8fc917ee083c12a846d246e0bcc1d587d103320072095c337145201dc03c805700f6015402c80eb14662324466893f02561b6c3738a3103f60ef4629412b91d6223442a8a2900ee01e402b807b00aa01640758a33014a02840518ca104e2085c11b838116de0d3c08080cd025628847ba8b8b249d0cde1e28369232e231c5ea88c9111a1f5403b807900ae01ec02a805901d628cc706821719421b9c5188c770be607ec7a880fb26c909a621c857281d724ac10b8337014a028405380eb1462119452886f304d2293409d86ed0b1209b411b86d5089a34d47d5426988ca2944379809d02322954514885d04d2462435e8bbb144228d451c83c524fe23248cb426988ca294442e892b042e046451480eb0b9e09a242ec11906d228a2134c6f3146202940508269046e1b5422681191452027452a86f30142029c35683c50856465c46488eb0911173e520809d14aa222c5ea87eb145a1f4445a8a3c88cb03ac51886ef1256085c23240eb81d624ac42e88610dea1b544e38747226a1dbc10785cf14721f943248a3d0fa21f7c51645cf823a447c4798b731ae2173a430c6f526ea383c52089510a2a28e242ec21704ae21745288d570085217652686f50dd6029405086d50da208dc3a3826d0b1349c47d540eb9256085c12b80eb149a355c0218a510dd611963d5898917e20ddc65040eb88d628e423286f51256095c0758a5126ea04645208d5712a21b4c356820f22ce4c9411a40eb9aae28d42358a390a8624ac9e98465089a085c05280a110ba28a4119822b00ea03ac1bb87af131226045f8883b04d2162411b810108ca3b3c985913490bb11ac51c8543089a24ac10b80a501420dc46ff898913022fc441d82690b1208dc0808ecf0e8e246a284c55d1d8d138673c87e0877b290491c91ef0c7e363451c4337877a1f1c52a84e114a20ddc19b8a4d0d5a3a54215821711321bbc5188ff91aaa28e451a8d590bfa1d4219bce1f066d138643087c714aa13841de8119149a290412b85091462014c4598a35188e288442e85e69167095c1de87c714aa13844308509146204645268a410c0e179c8f78a2112724ad466e8a388a130464520897d009e142451c8d57146a181c45991ee90c313841de82571b5a29344a588610dda360c518494b86ce0dd43e185c1144121862708dad149a1f1c52a8861232e0ed446244e189c224ae1de86ae918b1f3c51640d381a61ab2270ca2904ae25bc27083bd0d5913861de80d304ae1f3c0198a2c81a71d9c3e6873109c2034c74443378dd60cdc4c348998f5a0cde19b8ca090c30ef405280a11192232c446896d1f562e6c138485d8bee1d463e68a3c8bab1f2c5164575823a44b226fc4710db2164ca088596877b1bcc37a8a310db60ef452880a1014e1ec44c48bf111da328473e8490877b1bcc1bb8a508773281484e8a00874b193c3258ad687430434065429b8dc61eaa0d8c131036204d20fcc075130a306a0e9c6ad0d5e1124112822f27f201d20c3c0511eb502e608c87fd268d022e045818717aa0eec3ec8c2d0656487c4f580070172074a045c18717aa0eec3ec8c2d04ae022c1b683b881170fbc04588b71b3e07fc14d418797aa1fac1dd87d909ba022c1628029018207e445b831f14320fbc6cf894b03fe061c4168811104a257c49583a111a639c414d825716b90e8616287250e810a6e0458bd5058a0eec3ec84dd03f200a458d41d387720c7c0fc808b00522f541dd87d909ba323446982c5105a227433488b7185a0cec2ad8f2503a6175400489fd09be0a6a05cc08b17aa0b141dd87d909ba00a406081f9116e30b418f83ef06e2252c19d83b9214a15d42ad80b883a7022c5ea82c507761f6426e802903f22e3c3a841b9828e052c2df805281731754792408b985a0c7c1dd833f004e344c06081f9116e) (ReplayFast.packedGroup 6 0x17dc053c7d11409025601c803500761d343708094814b2d3c36240a380f227c403b89ed007200d401d809d142a1d343708369012b1b1403dcb4f19b501e603b89ed00d2280401c8035007601e450487f7142a1d3437086c512aa224c66d87e706ea0fa47e989e880f301a450086b700f2281407d807b269602549f4407b80d228042d08c5280f318f46dc8a110f9e33d44fa40778e1a01dc00289f080ef01a4500937b13fa06fc50e870d1a8a27a48bf8a090b4e4a52034c06900f228142a58077007200dc01d86490b1a244448a8ba517aa2d243638a1100f6286436e86e30dca28544fc89ed000a35544f889fd01461f1c50e40a38a9600dc01d85fd201e40dc19987d880f701e4502854b006e00ec324858d122a2d2403d8a0919fe285404e8a1d00721b1c48888d117aa268c051407b80f215fc1dc803b007201e4502854b006e19242c6891516921b1c50880770e8e1d3450a87f71eaa38343e7931a80d301e4502854b00ee00e401a8037134600ec0348a1900f62874324858d122224545ea88d111da2d2436186c50d3e1d1c356842b0e9a28540518a090fee1e5c28c8539091627e2051c03d0bee1f642ed85dd058e13440c290a480f701e4502854b007200dc01d87c714221a7c7ec406980f228142a5806880f301e403d8a1900ee00dc01d80a313f23d2c4fe8543201a403c37289ed0143001405040a3807200dc01d86e30f5626244c08b4910761b0c3d0885e81430db44f8407b80ee1adc01c8035007603ec03c85b306a61854215807b142a1d3405086c512a60e6c7868ee881431b7c78689f880f74ecc07d4079807200ec03c891516921b1c3e68a1080f3282431f80370076162a03bc07714321b6c01c803b0e0a1c2c50a80791412285c4738b5910761b0c3d08fa480f301dc50c8705142a1b6c01c803700761d34362895310ea01e44fe9269140a152c324858c80f315fc82640778d6e1ea411e8a050a961b6c034c90f1f49016695b8a9480af424c571405591f212ea01ec0a514a2162401e8a3d01f60e3c02a8f4b1461015601e8a3d014a29442c480fb071e0d4c2159385019a16cc142849f147201dc03c805700f6015402c8a330142028c0538457091223c442d813506ce01a43e1438f8b12127c51c807700f2015c03d805500b228cc520863f1b72312c52483ef118900f614285cf14aa127c51c807700f2015c03d805500b2162451980a514a200f451280a3014e17441c78a410c7e17dc33a893b1272207c4838bd5146243dc51a87d91faa258c1d68cb314510e3e03b807900ae01ec02a80590b1228cc24f8a39014a294401e8a250d4a3f8c5264285814a294401e8a2514420e3c1428a410b8237e2142c49f14720294528858914420ef407d8a3d0c9228d42e78a550bfa01dc03c805700f6015402c8a33007a289405180a7198a207c49d8a31120e22ac38b85c3009a413c1428f5e877b029452885bb007a28941c783bd0e1a1f121dec589014a294401e8a250b76173c24f8a3921fa425c87b87f70db628c41de8a4c8b9f3e840528a51013a293424f8a3900ee01e402b807b00aa01642c486a51465127e0528a51007a28941c280a514a200f4512849f0e1a2f4224fc5cf148216240528a51007a289451a80fb147a17d48f7893b127206fc4838bd514aa40dc81c8c77019a0eb424f8a288b9f0294528803d144a169c6fc4589807a2894052936314a111962cf9354881f39e42bd844900620d42182c08b176502960528a2908ca1ebc4c6881d232e0c141d785d514a9029601e8a2506fa16242078a4108ca173c05280a3014e262c4c6893f103a19dc20883e91fa618fc51c45cf88ca1eba2c4ca21007a289423280a1014649740668c248a1330bc099446588ca290405180a70a1228e431f8677127630643d586db06da28a401e8005144914261b68a2906f228842328367007a289403d807900ee016402a80571716092c51985090dc65054518450980ee01e402b807b00aa016401e8a2506f228841b68a291716092c51982371fa60fa42328a4117ea2d244dd8a49179a1d42232c46506f22882232c367081e0db4514440f807a289481d840f000a00f451286db0dee203c3d5440f807a2894075840f019a40ec51c8a350a8611948d1842b007a2894387934088cb00f451286db1ec2293436e8f7f1489103e01e925d144903ae07a90d1045a441201ec03d14a20ddc207807700f2015c03d805500b203ac519803d14a21b9412b8a4d0e9a3eac4b58c192815103e03b807900ae01ec02a805901d628cc01e8a510dca103c4c48bf111da328410b807700f2015c03d805500b203ac519803d14a21b947808508881f00f4528807700f2015c03d805500b203ac7b58a32807b00f452a809d149a03ac03b807900ae01ec02a805914661d343ef85d487ff04747b643378f8e04ea0e5c5bb1cbe348c0e592ac8333384c021412b8c7a0e7201ec0eb04ae04ac0cc8a29066e28e41ff840f0b7a00f4021440f9482103c51e8e1301f5103e05180a70bee18ec33a89390e16384c66e8a3487ff0cdc51c812b149a01dc03c805700f6015402c80eb14661b8451883bd1da629021dec07700f2015c03d805500b228cc22b80a1014e1d347d5909d12d628f447580fb06a610ac2454337833228a40958a4d00ee01e402b807b00aa01640758a330dc2))) (q (ReplayFast.packedGroup 6 0x1de01d89f9001228344c9812d143a31dc2f98f50807701a4500807f00ee11f40048a0d006e00ec04089e9188a27b437680a7141218fc7b48a16814f0024506808113d2028e3799096810301dc0348a01006a00dc01d80810c9218fc5028a0906a64e1421580cd01461234478885b02620d9c52340a380ee01fc36d86ed03a627b2040c069140201fc23e80370076162c48a8bf111da02044f880a71412028c50b40a780fe01dc0048a0d007200d42d98ba113da0dd40534081807601a450080370b1624545f8807f00ee00245068039006a020450485b322660dac4f680a78dda336a040c03b00d2280401b858b122a23b403f8009141a00d4293826c80ff01a450080770012283450a86bd141200dc01d863f0b1624445ea809d143a00245068119014e27c203bc1bf13e201dc4f489fd00d228040048a0d010201fc345826b142a02743fb8a1d141e2822135c009141a01dc4f486f304d6425c504426b801228340348a0113fa00d401d852704d609b64e7848884d700dc473883b1db106fe0048a0d00ee27a49df8a0902322854379847d007200d409789ed061e1bb450b86af11e2085c449826c825f1bcc00240778012283403b837506d627b48aa89f080ef01a450089fd0a86002450686f300ee27c408c9155142a27b44a089151f4901de2a18035006e036c098885110763e92034c009141a1bcc034812f0f7206fc50487f70fe6293c9c98a15143a447476086d306ca44b403b41bf80d20e044f88009141a44f44f484ff13da1bcc28a89f9006a00dc2fc885310ae2f544a08a15013a2874053cc770fd617dc053811e825f01a41c089f10012283489e89e909fe27b4379851513f200dc44d8e550b4e27f45048c9110a6215c5d28941025e285404e8a1c80ef1ccc50840698012283403b89f102321bcc5e88069140a3d4c3e685071ce501de0048a0d0de62f440348a050fa227d47a985a71412269c4f489fd01b60c7c27f89ed0f920dbc50e86070efd01a60048a0d1ea6169c50486f3134e27a45e889fd1b1227e401a803700d201dc484890d11da216c05189f101b604c41b784ff13d9028e0048a0d006a00ec08c8a150dda149c4f69157091101de2fa8545001228347ea856113e210ac08c8ba9142a1bb44f64069801228346c489f9006a00ec03489cf091901a60048a0d09fe27b43798f530b4e28244d389e9006a00dc33d400980d2280403b800901461eec4fc86e717b227b2051c069140201dc00480390076028c36287470e9a28543828e0d17761e643df827f0f79028e4aa889300d2280403b80090d6e00e401a80a313e225244f681bf04de085c68a838117c633ea0dfc00900d2280403b8d1513d225241ba89ec814725544a98c21014627f403b800900d2280401a80371cca2f644f489ed01b64152051c89300ee00240348a01007200d472a8be30e0a1c341b38a1519b627b203cc035006e07a42844077943201dc0348a0101460a14504826b07d206fc1388e3913da0d9c03c41bf814601a45008077050a282413583e9013606fc85089ec850b196c7ce426ba0c628445e687cd140906fe03b806914021adc12b807904aa0dc45c589f08147028c0df89ec8147028c4fc86e3001200e401a803b04d628243d5898911da2d242478a170d8a146450a8747204909ae0348a0100ee04542d48f9d149e18e400a8bdb2285028e0348a0100ee09ac7ce8639014509c61c18c0084d701dc0348a010b5a06fc4f68383183d06fe1bb8078814700243f287470e9a285404ac5390a0101de4f4807713da0dec03cc6e5001200e401a803b0f6226245f888ed169209c40df86c5060228543a387990f3a1c1c4fc8519091d01de4f4807713e20dcc01a80370076200c4c4898b11da2d2461081bf0262285406d870913fa35544fc86ad0dc64a3a03bc079162601da03cc989169206fc03bc80b1429002603b8a1904d627b43728069140202544f88009143a028c01c803b00f21eb2135c09513e2002450e82310fba492a051ca1906ce0de41bb89e913da40ec40587fe80131f5404a89f100ee28640348a01077a00f404a89f1001227f403b8a190faa00e401a89a300761fe43fd828501461eb44c18989174a2f545f88b49165e3ee436387a114221f344058a0513da17f481c826f04d60eb4852821706a2136c67840a3812a27c40348a0100ee286436d86e30dca27e44f685a504620df481d8bc702ee32f41238fb10b29002603b87d5012a27c40348a010916002203ec59f16f5002603b8a190072028c4c58c2113122d245f8838f117202544f8808100fe00d4004807d093e27b4372827104de3ee418487a30d3e087c508887710fa1f3c44a93d705720fbc1da839e893f00d401b823124ba4344066813113d1122e50c83bd86ce0de41bb89e913da40ec3fd438f983202544f880771432028c1bc837713d227b4199c231240106fe01c803b0dba17a204ac077143200e401d836d012a28241428a150fea06fc50888650d8d0a1603b8a19007200ec36e874d18722c7a0dfc07714320db450e80a31306022c3e789f4814701dc797409580ee19a401d803914320db43fd87af00f326245a486c71cdd01de03c8077014627c44f68069140200e401d8369012a28543828bbb0016047c0df86c70f9e28420dfc06914021c145dd8a0913e228744a68bd518ee) (q (ReplayFast.packedGroup 6 0x279c62583e90fe21f3c5748da71b722b9a51eca3d152649ac5328a3115de0e1487b8979159245fc5724a3da4d629943868a3115de0e2c97e89791a122e74572936513ce0eb451cc1e91a5128d66258ad694631f2c08f87df066f027419b4a1fa0c627da1d2c3a515de02743e3813b1d4e0e941eec7cb15dd0e965ec83a515d6287c2428c3507b9287e5ec83a515d6287c5188381186a0594a01873315ca2ba45a085b319f6085c3e7939e94632f641d28aeb07bb0f74512c73314590e965ec8a7d13921c143df89ff24b20d9c5328a93078a289457281fb049e2eec55c8ac91a862b5c0228da10f8a047c1d28999120e21544568bf9107a3b8c77f8179085a20aa1d2cac913922cbc5168b3f119a28a41d283b8945b1f3c5744a29919a19dc3f24a258e0a1ef43348e7494430ee44664a1f9712010a50ed18b0779286670b86ae942f1bc40694a1583d20dd42fc911b0269284e7038796942329ac39993fc941b3b6c0e481c706bd282631c85f113cd230ea078a70854b00541fc8e8d101a03b40d282a5075520364068e99118611da502c381046642ea500c96b129e40724fec11b218127e6077846d1e2127d61fc8e90935b07fc10f44bb935a12ea4f8c2931dad27b6331937693d3088c81f49db81de15da4e7c09b012e4bea4e1c3490af526b647a83fc935711c4704453ba57626cc943853a93471d1c8a849718b2a443c74c496595761b9c578496394e62a343768a9a92bf08bc5cf495586b2032a4a9cf330f35254691a8148929703d41bf85a317f90a1e1228286929303dc34880749267233c53a492b97ba44d46a38014924b0ecc48dc0672781243e3e58aa68a072b8c2ce8af88947185425185030989128e30a84a291cf04ec473490d8e8e4544905490584620df46dd90ba91e327443ab89d491cf4a8c58248cd8e761ce413544f78cd2277c6604185a46a165202ac8d117aa4d9439987d90bba176c39f873d030a107c27b806700a9231624483bc91832b9c63d8ab8916b117c13548b3929a2f54597815111330ee4135489394f629f454086a5150900f601e8b2a911300f46464875807a4292004c009007a2f3a26ac03d09a92196004803d18cd040e004803d0205098e01e826290c3002401e901a90bf002401e88c08507002401e82828e9f002401e874e90bb00f400490ae89df00f400484ee90b700f40048de6906b002401e94189063002401e941e905b00f4999482b807a00247844829801200f49b34827801200f47ee4825807a00244e14813807a00244994585807a00242c24811801200f452b480f807a2492404c009007a3a9200bc009007a005a1dfc03d077d201601e932e9003002401e92928027002400947f3807a4a423eec009007a49f23e2c009007a475a3e1c009007a47423ddc03d00123ed23dcc009007a473a3bfc03d0012402a3a8c03d0012435238bc03d0012259237fc009007a287a33dc03d0012381233bc009007a404a31dc03d0012338a2f4c009007a34e22f0c03d0012417a2eac009007a17822a9c0090aa5173e01e80091fc9172600490a88b870024482458d807a17222c5c03d1f091626004803d1495116e01e845a8ad700f47e2451f801239c2284c03d1d01099601e800904c90b9e004803d05cd140601e80091c05138e01e8f24885f002401e842e893f002428f448b80122012244c0091011117e004880087fb002401e8b28877b002401e8834877300f40048830871f002401e881286e3002401e882a8113002401e8088857300f44084293807a20b2033c03d00cd09fe01e882884db00f4599426b807a20920e9c03d148506fe01e8009104d06ae004803d052505a622b8846825b1b9c00140b98e62138c9cb40a1930a3f7a040c6eb0dca2bf203fd0ff00e901e60eb8cd880ef239422f406995d617f4568403b94f61bac56f403994f21bac5684037846615ac359403581da05a40d5400980d227b40048a0d007628641bb8039006a00dc4fc86ef19a201e44c4821717e201da03cc03b143200e401a86ef189e334201bc0370012355c5064069801228348a8874700d227a459a807880d301a42bf8009141a45443a380798fbe0ee43e889f480d300ec50c83790012283412586f7259a00dc5008b5300820d5c9f885950b3a01e450440378076286401a803713fa01a44f6807f13d20de43d7898b184204c404080cd24ba27c203fc07f00d227b44fe8009141a260441d8b35209901fe03489ed0076286403f8a151d6a27e43d7803b14320db45ff89f080ff01a44f6803b1432002450686fd01421eba034c03b143201a45be80b90076286403f86ef13f227f40048a0d107623cc82640b98076286403f86db0dde27e43758a1500d2095c4fe8009141a27a4027807919d628244c085391076413423585a5095d029e89a910c80ff00ec50c83770076286403f87ac810300d401b8e3c80ff00d401c898917e209bc10b8009141a01de66d8e95142901a601d8377143100ee0048a0d007627e46ab806900ee20ec82689fc80ef0024506803b13f201dc03f85bd226607ec021407f90a20024506803b13f200d401b8a0900fe27c44be838113d217e44f680b90f960ff203fc07713fa214401d89f90012283401b8c911eb227a203bc8510012283401d89f90dfe00d401b90f70b6e250c4f68c5313d227c403b85f91411) (ReplayFast.packedGroup 6 0x293c0178583204e031422486ab1f5e01ec6bb8a0d0d2a18e432d8cf50d9a2aca03dc02f0b06409c06286ab0b420d643e08a710e1a2a241ba8ac5008a49a437986db0cfe26147e3844d063a2a245808b0b0f9e427c697823700f50d662d08a4f005e1c3437985830f6e0e04720869d0d563db44c291c306b2427a017c583204e16845e88e550bf2007c5278381005e18e433f865b1aee0a9478f402f97a20e042d08a4f204e2d547e383590dc2390401784490a0a4c344c280751d660282370c93d0da625c48968779045202822fcc583204e39542d085f90cfe196c32e8d771e0e03bc91280ed08ee30dc40645f996aa2f2408d45838e162c5c2c185f90e1634241c280428bf3160c3858d0917762be4056838114e22a7c7098ad51eaa10ac28a936527024e9228ac70b0a2a03ea2c1c70b162e160c1c08a9f070a02b45388ae315aa010c0fd8af922f23fa400593650fa22aca2c1c583015a29c4571870b12fe1efc4bc8ad50ffa2be48bc81190b6f2a7c7f4936508f31f4423c811e8b071c2c2c189790b7a0e140cc87bc8b0702b45388ae30e162be48bc93fb0dc216dc07d8ad51a862f4c2fc8cb112762a7c4838cc70b063322370d17915f202b45388ae30e16314c54f8b1701f62b547f485f98be63d449b24255841e09522bec0450bf114d639e826c8a3f0ee439f826a894b225c1fe4461894a15f214ec29d13cd107606a80dd11690a7614e87cd23e50a763e8811f07de118420e87d1023e0a743ea87fd0232001c02c441da7460a743ea87fd0fa2047c1f787cd0e26433487b805123e61074230d06322ed10761c2871318ea1e3c7c6429d883a0a7492c8dcb13cd1076863846115ea1ccc20e8af288c3346c399863f15ba10763e689e687d701141f5826714290a7614e87d113cd0a7631c89e70de6030a146c7150a6a12c2145c383021a0d82133c84b0779097614582cf0519083631e863913c61074564408588c2020e0518aed06ee1ebc4c6881d010a0fcc6d0904b1a7a028c57683770f5e263440e83f31a2227244c18bd5165e2b5c60c867b0fd2412c20683b5154e217413588950c7210443f38083131630844c482670f421e9428f8f9d14ca4394130825d041a1c8414e426793920ae4422806712c209b446f82930e8e1df40518aed0f5e262c61089891692260c5da82671f02234a133cad701462bb43d180b71072037c0088207040243945b28267157211743618edf15cd11860518aed06ee1ebc4c18bd5165e19a44c6881d131223b456b89c90dc2194c3dd8935125e0c0c6c283f110e623845738d110fce1044033874703d63b7c55c84d70dde1182370c0a315da0ddc67a87e9154e1b8442ec73914591b860518aed0f5e260c5ea89c90f721cec51643a58f5e260c5ea8b2f10ba32121cdc7af130236844c18bd5165e150c4718c19190a204c1f8885c827b04f429c85bf009a1c546f89321164607cc0f880150a264c1c6a98074827b07ec5768101022a2b5c6a1813d14fa0e0c38a8df107361134549836d201d04f60fd8aed15922b5c6a181010a7216fc1bb87af170e403c38389830c7211345d284a7095e10ac09e8f570ac10e6e38a8f6086371d4c1fe41cb890a47f2057c0ad0b5e4a5402981cb100d028e0518aeb0e0a02bc7b183a514622bbc05780a315d61c143fb8ae5146a0fa41c38943134e2b241af8ad702023b6466e891081470c6c1d28a310efa1ff4057874d01450c6e5188aef0e6604cc57440a381462b9a099c7df099d02be18d8a7d14622bbc1d289c914ca0dd405787f715d60c3c0998ae70dc21d34a0e87e70fca0e6c5f8888d119625ac7e787870e7e1cf413685c28737299418d8a7d074a02bc0998199157201143fb8aeb15ce1d343f383e906ea1b846968cdb042e08dc1ae87b70d5d06663fb819882670e9451880af0fee2bac0998ac915de1bcc18d8a7d14ca010c55c894113361cf437689c91d261abc21582171a5a22441cd8f411d2e113428e8e0f0e8e21463f3873f0f7104ce37983a5015e1fdc575831b14622bbc3578d57042e28949cf40af863628c41d287fd0e0a02bc09987a98d5a0ffe22082498e0a355c08c8e9512de285c3e982491432094424e892b1e1e419a124c1191d2a25bc11a82d3059e0ffc1fd824887ff1c148ad892b1b3504ce0578a6515ce0e945728a3115de04cc18d800b023e1f3c574906307e61d5c59f87fd0e0a27246aa86ad089211046578ad7287a0ffc98689ed00ea13b40bf8a2082670e9451887fd0e0a2b940f4831b14fa0dd45738a7d0f5227241c08c5317a22f1c8608ce715ae279c08080450dce115c09985cf10a102be1d28a310ffa1c145328ae5063629f41ba8aef15924d948bf8a2f1526047c08c8ae7015e0e0468489e70f9e36e457440af863629f4532837515ca0e9451887fd03d22b249b28aef22fe2a4c08c8ae71c1a085c517811f0e0a272455c8bc7008a1b9c1c090c1015e04044cc81330f9e2cbc42b8ae90fbb2d248ae826286370c6c9468a9286372904564870d14622bbc18d92c71a8a170456b8d4315ca4d944f38c771326238c5ca8a0e863729045648a3d15721c345188aef074a272453280511f3e0dac8bf8ae50fee0e145758d0b15ae350c3ee87c50f46047c6528f5b06362b9c11b874d08ae1b7c7ec8bcb0fcd29063868385252a2f442d98ad715ca)))) (q (q (ReplayFast.packedGroup 6 0x16dc3ec82c727d64d8c07d80a30c7a19947128abc8ccb00242ab80fb014618f42a286070cca276457e93fd19f22e9448389390b16434c5ca8c8107711996682893b120e179e67f8e268b6f4fac4ce893f1332241c2ab936301f616be0518cf91cda18f47ea8d051519145605a818302c1058e0b18bb907f9031606d886480130024062855700861f543fe8bd8835316ac33240c58012155c0628515001203143888d0907022a541c38b4b14ce155c0518d010a8a05044cc8907115a06a2062c0c515e216bc764829d19ea133a2d7c29d0fc9031606280a30aae41f414e8ad90efa046454a88670bcd031614e80c481833ea44304009939a002454a80c114ce2d2c2d787d10b6d16be2ab8d070145030609085570faa03042d790fd100d030600480c1152a155c56c829d20fa03142f3c9cd0aae028c683902310ca1f9406a83f307e224446f0880520a116de3e2811e82cb3a0c749400995761f54004811922aa1bcc57a8a7f0b6e028c3e887fd023e26f453386af042e302a004c55701f6028c2db8af50e0a15146808af1157627340b28a670702179c5d28bd511a22d1c41e90370ac22cbc3ec8bf30d46034416380088bcf0e042ab80fb0146179c5338af1178e2aec429888b1f2e05449468a7f218204046ce804501a20dd41c08af1139a095c4b286af13fa085c20a81d304dd17e641480168bcf171c62941658aae03ec68080a3139a048495a85e7106a2442060ca950efa1f542fc85b701461f443fe811f02ca03044638e61070a29fa2fcc55701f616dc05145e7853a4c9a2dbc5d10aae16dc54a85e710ce299a2f3c7d50efa1ff41c380af02ca17e22dbc7d50efa1ff42db8d150bce1a2c57845b78faa1df43fe866715e216dc2f345f995e2179e3528ad88b6f1f543be85b714fe1c341c28d0a8b6f2aec533877d04ae16dc379894113361f543fe87bd24b212146c687d1134116de2ab80fb15ca095c53387d50efa219c0e58a9480ab17f42db877d1232155c2a285d10faa18f46af8a69157a2a042938d05008a24ec49c88eb00aa123a2dbc9cd1abe27422c1ca31005d03e669284e501f115f609d87de8a0b1f2c01744ff82a22e541fe42a9848a0aa21acc35903d5109633b826a876f13d41dc91ba86b30dc4438432f8e024312124c52900ce23fa03dc51106c2015e0eb806c805f01ec12486f3212e092403d80570b66093c58586f3005e2b8c2c18ac514e20cbc54489411196314c54f8e6115661f443e780a302764272197c24900f60cbc02bc35900ae0edc3e6813b0fcd0ede0178ae321ae015e1ac8b0b0b062b140178ae315aa0924379807b07d2484496887d1212e2a24051805714e2250448a80a91ebd0d662c1802f15c60924379807b1b5a0edc1f4921125a21f443b580a304a21ab41ac92f8876f01ec1248dad0fee160c01786f317b21dac12886ad25f2108c6b48e0e849300bc03d83b70492093c3e6940084930924908802f15c60ffe07d902301450ede9078249805e1f4402b8b010f9e36e4583407b80f600bc8bc80c58fa23c7a03dc0a3076e09240178ae30b062b1457c807b084a031497b94050d5a0ffc585447982de032a212c0a3005e2b8c57c88cf15662c049109058876f00bc1248a7100f645e457c8ae30b062b542e38c530b6d09260178ae30b0601ec4ff89430ffa092408c92f70d5a002c3b58ab304a21f4497c80a306b3108c24d8e0e849300bc6c78ad515c6160c5628af922f22c0407d923b18963bc40519365122222ac1f783f307e205a4468893b07fa17745dc8f212021031649d88ab1ba602a665f909c814b02cc402407b805e1c143799172805f00bc0528119015229c454f870517762be403d80c50b4241dc49540c588f22b5203dc02f0e0a2eec0548a71014a046454f8af901464e0403d8ad526ca4e9a03dc02f014a1c145ee807b0b424e442388248815344f4052c02f0e0a3d8c5388b01005e1c145dd93fb014a1f343e88fee814b00bc3828bbb15f2160c562807b15122c0437380a3014a376c7b68101119e15f455988570f9e2d2480e8b06814b00bc3828bbb15f24e04051807b15120dd42c18ac5008a2b549b2854519ae32c449d8a9f0d5e0e049db407b805e1c145dd8af9257a29c427f838517a22b5407d80a326ca4e042a28cd7196224ec54f8907084900be585802f00f602a427f80a481532be458080fb270233fa052c07b014a16bc95340a5961600bc03d8a8914e21bcc2c18ac515f225042f388cb26ca43bc3e8921080f700bc5858583158a409c2d38a7100f61bcc94a8a891282215c6298a710b062b142d386f3272a1abc94a8a89008a3d4c1b38ad5153e4be406d8a4f041e447475c407b8b4e4a540178583158a2c2c58086df132a409c538807b0fce02a41c083e9089a33ec7e48217046e0294a0740a98b4e26546da87e480f700bc56a8583204e29c454f80db15120dbc5628045018a040409888570b4e03ec051854500f602a2062c5a7132a35c42ca40a98b062b145858b010dbe409c5f886b3042e230a03dc42b015204042ca8f910b2d00be2d08b0b0b062b140178af90ffa1ef444d86db0e1a2c044ca8a890fbe40d45598a0120b100be017870d0de6160c813807b063a0edc062431d8b42263c1c0911313fa1104348407b805e1bcc58085a100f6263c8898073140a482203dc3590b42) (q (ReplayFast.packedGroup 6 0x43f400541078fa2028a064c5b3252a06645c4406980d216cc94a8069049e0cac0838033023e1f4405187cf019204bc09887330e7e1cf40a88f97213a50743f292c315ba18e40bf8e36826301a4083824f0066047c19587d10f9e04bc05183c50b6619044ec8b03175e2cfc0a7826f129e04c2137c3f320c5053e4cc8c77018e180c4664131915a22ac0988f5115be41d456041318d3e2a144ec8d771e1a033456089190676288c0aa8451104904be12780c90066047c3e880a30b660cac2f98627130a31dc3f387e5056a26644cf83f10c721924446894f103a031c097864115be2c0c5aa901d1d322dec48c412fa24e0f141b48819061e1ccc2098add0e7a397c13581e314d5041e034824f15fa2a04054811f0f9e3e52054c7eb18bd01a600480fb159a02a408381310e0a04bc0344131801229e45648669212e29840978ad1177607ec5638957156a3684778907508ae1b9c022891511da3b2c3a8412f80120cac3be87331b5647aa083c00915923f8c03493bb2529031e0a88f97077102a600480a9025e2ad2054c00918ee26644558acd01f62b24054897315a21d3439987df099e2b3a054c5a720ea2b1a004c0a90aae053c00480c7277e03ec05181070c9233d49ce811e820f002405480c7277e053c320902715b61d343ef811f0e664dfa063c0a90702100c3ea8557029e4a340048669020e1bcc7a986af25da342c3438217018e028c236888b02622b7c6348a631a5a29ea063c6f307021f443e680c707ce17c2098c0a9070211b432489110fd22f2c828410781520e042ab89a5065e053c94680090cd203ec48c8cfb2182028c10b8101090a2a145368ac113b22bf41ba804508da214c44588e90262041c1378f9702a20344181823b0bf112162ab80fb014611b4054855707020cbc0a7928d19f6085c48c888b129a04943a687e70fbe0fa408f8fc9046e12144dd87cf14d512160548557070233ec10b832f029e24647f8855701520e0467d82171a5a4f3a236c0a9174a2f54340440381520cbc2ab814f251a00245a084030de603ec0518381186a33ec4d285a7042e11b486088931e22040491b8c95075a40e44cc888d1156414456f8a631a5a2ada201d2590151053e05480090fee4a2a099c1f10222053a094c65b25c102a620180a301521bcc382812902662a4454d86a5152d04ce00480a90de604a438687050806028c2fe911102664ff424285c1070e0f140a089991326267c483881d02a215142b18b43019a03748b0816903b629ec1b4923e890b298c3528a6882670484283412981521c3420180a30012409c5d781290e0a17f42a281411332241c0998c7d14d904ce0a0899f103a266c4b68999120e0f1438687050db617f419781330f9e386439f84850dae0c3c1f883f30e661e1c209873d157e29ac28e81e3258512166a68a58826717f42a2811f18fa398452c412981521c143798ee7026637ba054c403014617f400487d50152169c5dd8d0b252a0d9c0948a7315360c3c6f787cf023e26843da83ef218504a60048bbb0b4e4a5484b8033023e1f3c6a68a108153002484b840301460cbc05484850bfa00245ec87f702522a4435292f7152d02a620180a30bfa15141978baf0a0e2a345398a9114b601143248da1168a33d405480d102d2240c65a41698c9222f447184ff0bba2ee40b040a98c9205a442380a9152d141e051832f090b17f42a281411332241c455815118fa17f42a28a6314be408c80f905116860fc44024403865e155c07d87d10de6047c20184850ed6094435692f90846504c70744858012155c07d86f30fa2047c3e68bbb0af9100e2ab93a2865f155c004812f8b7a25cc6d7804282532b7c54d8641080629b2056c5bd182a406402140558056009c2b3401d803e11da004c055001204a405180ad02320cac303863d19ea047c3f48b9502a20fa400e83ad20722674097893f107e3a3c1dc401da2f60072097c5451332264c4ce8907117a24fc2b185dd19ae428c05a80de815b00243038129014618f467a85450aae04bc056863d19ea047c0e5c7e503531f3c728412f80aa1be40048129014618f497b8d0f00aa1be42ab93451d9e0944356842322ce254c11a8e94825301542ab8c62815b31dc4c987e5117a2e540a885db0bba13ec1fe8bb90a2a341a02ac00900aa0a74094812f0aae03ec6a18607073a1f9477381a90aae03ec4cc899d120e24fc67c8d050e9a2af40568e26835340bc267412f8de6155c02a812f0faa1ff43de89ff0086171a097c7d5065d04a6094812f00aa155c021812907020a740d487e90fca0fa43a38bf71f9219ac128810d08de383a0d4c3810b8e3d4a094c38100aa0a7400485570c0e03ec051928d008624648d881a907d22b044ec8afd0c824ff45428adf22de3f2440f816919f601142e782370252085c60441a9a3621f941f4874d17ee2af456d81012506341202ac55700aa06a494680fb0faa072a0d4c0550faa4d8c0e585570f9a141c33340558012181c3ea85b700aa26644ce8907127e121489e81a91b9616ba242c0551332241c004855701f6028c67c85450c7a179c3ea866480ab16dc3ea848500aa19963fe8e64890b16dc00486070cca1214333c7d5254d19963e887cd228d015600486070aae1f6416380430aae03ec051800900aa199456045b78012155c30383851b62) (ReplayFast.packedGroup 6 0x449453e86d714ca0dfc335851126891b5e0518aed0dde18e434581b105861a0456b87af0fca2e546d0898911da1df43338669008a3af46df87508d3b2ae40518aed1e62272457388c11b461b8c22b8c5d0f42153c08086c3046e074c1b1837d14f903ae0758a92836306c4577468b95d618e467a8cc10c111a0e3cc86830f351a066998b710c721f943f487f10f9e2ba43ab8ae704a631bc1b241b18c721f2c0d8467581462bb41b382c306ee0db45778a7d15260f545ce46678e8e35c2332c53d0f75194e0e0864185ca1eea304ca2d154d17e65128aa68b8f0b0c2e345e78e7a22622e0cfa313ed15663e78e8689e3028c57686ef0dca2ae46ab8ae6877f2e0465c9145223d0d3e88a8b15077d0b8e0c684e285870b0c171834f01d62b22236cbed13b503ae0518aed06ee0de453e80eb14c90efe7d483b9077d0d3e2ab82e305860d9c0518aed08da08c41a780cd06f2299481d8d43000a1b6c8d1842b1af511b6051846d15d90b8e0518aed05c611b61bb8a7c85c70b0c11880a315da0b8c3ea936508d90b8e0518aed05c60ccc16142e386f22992161c0a315da0db454942219a663e720ddc0a315da06ec7158a7c8377028c57681bb0f5e028c576836d0407001454941bb814632ac5764183875e0c7c1c980a315da0db43f887df19ea304c0b1840d0816412c27782dd107e0dc449882211306080c61688b70ca60cec1328ef503ce07a478b4163875e0c7c46488c7115a22dc19d839f1dea0b8c0dd80b50306058a110c0a318522bb2101c1b10403028c576836d154e0c7c1d78983185a0cec4c6881d116e1fc4328840b081a3bd40c485c9016a3cd20d8ccf5154d020e0518aed14ca33ac4c18ba50aae085c04181b1078a2ae460887071da1020e2e0857f01462bb45328ceb13062f545978989169223b441989c904020b0c1da826b05262a9c43e8221043e26b410187cf010a020c57486770fca13e4397420197aa19a43be821701462bb44e487d9058a3a54135826d052621d457388dd11fa21f434f8221043e1b94008820103fa3df436188d30eb21564278845c8b9f1a8c24445c781461ebc57645c181462bb42e08999183233ac3d787ab14ca0d9c1bb836d14fa2a4c59a903b15ce505c3718ab88b83183c5f9885d154d16de307836d284116be5968ab88a0f0ed40518aed13921bac187837717ce1eb4283898d0aae207439f873d0a3e138a2bec7af1302238ca11889884732b845638a9104722a922afcad5190a2b4a156c2ad0755156e89a8ece855b4b8c156435b86b62f02214c6f508d6047408d843b25de10a22a9c0710b3a18222a4c1d52719151e207856f0d6514a63718d1e879718041e544fb9282232a0cccc77164e0f140db8f2906821e9419085dd0bb61f940c184fb033112362248db289073a54378823322550f2e48f894686e70dcc30085fd138209b21b9c9c91592183c136404781462bb42838a7d1592184430789c90faa4d943eb873f0796011c136916311022c7c36e8983131226345d28b49103a0dcc2418a9304621acc215823106fa497406685650f42350c360903b046e05da241cb1f131a20744c48b49130630b436e83391f9a0c847b9823f0d81011e1e58ac90c222724307873f04da208c0518aed0a0e29f46e686f7000a2a4c29487ad1306262461688ed163a120c0bc8341089a2ae4023855f091914a637b80051526028c57686e91572120e0518aed13922ddc1cd8ad687972b2430889c90c1e1cfc13f887b01462bb428382170442222410e83211e724c142ad8b2486e71e0c3a7832d881606cc20941b19592036c0518aed174a06c42b18565085a0cb43d18a36865b2b243088ba5260630b40518aed06e627244698201065a0c8c22f880e836330b44e48ac901462bb406d83730f4a151c2a48dd7067a06c457583cb08623714415870914f90f2e5d28528836330b456480db01462bb41b987a5067a085c46d83cb1bae15242a387a1174a27243748eb50e7a26244c58529105609b413f8b49184210ac53e848903fa1ad437b8ae70d861b0424181b10e9d14a661680a315da2b2406d85650ad21f5c46d44858b4a1212069c0d30ece3542283c377130e0c3c4c6881d1a760ddc1878987131a207428f86eb131225b439e8bf1004a3734283873f1fa209b43eb886f082606cc0f5855311fa170c27982e5099e14a22a9c377061e261c4c6881d0a3e141c3f2451f879241ca283c6eb06ee261c4c4873d061e2fc4012898d103a141c0d987d708250096012802904e5141e17487530a3d133e1bd8e9c890b11ac37d939288db492c00283ad22f910760348582883716c44c28f0c880712cc2fd85da870f262c49f9042865f2e943d091990ac2158c20d8431083a1a9c3518afa820f1fa43f28fbf00d24f1419785f7020d0cbe3f28069278a33d41c3832f01450e1e034840301f616ec1c38f7888071f949e283c508061d5c51c8a6888071f949e283c524be34a2098c0690fca0cac098800b023e2ebc05187cf278a0cbe63b899f103a267449f87e50e8e0f14004839d11e20cbc00681e70cea104c28c83010e0a1e6a006c4ff108231dc4ce893f133222b41e28199001a0c8419d8cd701c10cbe869875d15f5066663b8993117a1fa41f98b95078a13fc1de8bb90aa6177428a901506460582098c0690faa43f2097c7d50656))) (q (q (ReplayFast.packedGroup 6 0x4f405985570362455409b823106fa49747ce924b197a06941ea835f217a464c8b84137846206ec0518aed010602cc57782c30f5a260c5d28557008e1acc2158569026e2f9a0ddc13d010606c40518aed0dba1ba42d78ae6827b04f4042caef010a1704041413d8106021416180a315da02cc56b87af131a2074186898317aa3684a0e86d681d726245a4874e810b021433a87f0810b021419e8aee810b02141da8aa7144a020a042c0a315da1ebc4c18bd50fb2020c0598557008d020e57582010586028c3348aed027a2ba40dd857f01d61eb44c48b4901062ae42428ae70d3e36148318db90a7a0fcc3dd4083810629f40518aed04020b0c07587ad13122d2447681bb0afe04f45748aeb016602142768c1309ea1d741f487e509fa288c2478ae7008a27bc532408381462bb410082c301d61eb44c18aeb016630b40dd81b10e123e74532808302f2080a075c1bb04020b0c57580a315da0bcc573848515721ebc377898314fa2f540208b1d226e03aa0ddc13d15d2080405989c915ae06ec4c1898117aa44546d083738e7620c2179c6db04020b0c05180b30cd22bb44e486e30dca2ae453e82f306e62b5c0dd839b01d6241454943738402028c57580b303622bb47ce8a6519d6260c0758083185a24140bc8a92827b04f4179c999183206ea09ecaeb051e2b9c38d82010586028c05985570cd22bb44e48b2f05e6202c54983c518ee183c43a82c506e61b8c55c813d1f3e2eda1b9c2c1078a1eb44c18989131a30b45a4881d1d563614196853d07490bce53e80a315da08041618aeb051e2b9c37287ad0f9e03ae4c6881d040202cc59782c30aae2a9c3f883b501d50a3e3b38ecf142e0bcc3e7828f1d290806577820101462bac576837706da29f44058a928403080419ec7cb0fe10abe29c85a50345080633487e70e8e080473b886120960abc50f8ae6855f2bac3fa80a315da1ebc4c6881d08220c04378879884b304742cd420195d61f9c3a382010f8e2ba43ab8ae72102120a100c0a315da1ebc3f48a930f960802075c40d08161f6460783730b9102ce56480eb016506d680b812d8892270c35940eb81462bb41b680ea8167106c12c812d13122fc405986b704b21824187841b1572028c57686e90efa19a44c6881d283a06d43f8855901462bb4334841b157209643748609061e02cc35b8bf1131a2074a0e81b50fe20fcc4b68ac91fa214741de88830482011453286c307ba2a4a0dad0050fd2304c20881b507720ef44368883055d02ce12c841b15ce1d3409689890fca2d2405987e6825b2ae40518d3115d902ce12c8ae70e9a18240518aed08362ae43748f7d07e60fc43be82570e322b2433489c912da23b47e8851d0a46170c3dd88d7025a115c8c187b30f421e8c245843513061abc4ae80b31e8230b410b8a65067a1b0c549460988362ae40518aed04b21ba45648a7d0c122a4c002925d06fa1bdc07b8ae70f662e8c4c483f107e61fc45a4874f23c62b5c3bcc59d222518260c18aa707bb18241ee474f8e9a3fec22b80030d8a1a8c50e460984b2060c2fc425995d62b240518aed04b229f44058a9303062a9c3e58aef08362ae40d88669139218245328e5f07062b5c0dd8da113123064476867b07d20fc46d38ae70dc63bc4389c4570d3b0ee482d87508c132bac12c8a7d10162a4c0518aed03062a9c3e58aef078a106c55c866913921ebc64289831312263430484dd185a23b440e83f107e61a7440784e30c260ee439d8d5d058a24a427a8ae9068223647c1812715ce1be63718dde8d3b0f1403081e320ca375c16d8321114221e410e425995d6028c576841b15722b2412b86ef04b22a4c3618a650f66260c4c58bd518421be4577869d07923ac43ec46f98f96120c3e387f127b62b9a361c5b506fe265a34ec0a315da106c55c86ef0f5a2624476898317aa2bac12c8a93159219a44e4869d0fb20eb41e38e5314ca0114361827f00ce236447f905d1bbd1b0e37784d709b62f1234ec0a315da106c55c866913921bbc3d6898d103a26245f884dd0c12138c30983f31aba0c24162869c84b3028c576841b15721bbc33489c903061eb455389831312263460c87cb17aa2fc440e8aef18ee19ec26e83f107e60964271861304363574184869d925a274c43981ea84b30f140518aed0dde1eb44c6881d13122d244c18c2d1392147c0c8930506822e0c3d18323042e096474a8ae710521b0a345c67713ed18264c68fff1b7a153e26e84e28837153c3048aeb1592106c2238ae701462bb43408a7d06ee1acc2d880a315da085c1198a931ef62dec85c8aef019a260c1e28d748d031c3c4af46099aaa2b222a7cd57159106c631c86670d021a2c0d8854f0c121a7457346e181d203bc1c846d78586028c5768ad713924d6c597857c8d3b0b0c0518aed15ae355c5648dbf1679182631c8cf51b721822134c26913b5153e0d882c301462bb43408ad70c72272455c87af130626244c08c2d169220ec6d08b951e621a7454983c50dae2b9c46086e308ae31743d0854f0d86074c36fd03d14391b5e55c86670dbe1b5c8a88a7c8dbf18e40518aed0d1606c4161868115ae1ebc4c08cf5154e1f945ca8da11076199c36f875d14591b7e1de884b1b7e02fa34ec63901462bb434581b105861a0456b8ab90f5e26046d0883b13122d245b886670d3a) (ReplayFast.packedGroup 6 0x160c3ea8063131e444c0398faf006e1f4a0acc38102b2291c023415980c6421408f4137849e169c8138137131e444c0398faf006f169c4c791130466293c1c08f5318da0c7401b82a3042a1a541268d32826f018c08f858300661ed45398a8d16622a6c4b18045061e0fbc20588c9111a336c3ef82370e8e3594773413184220b2a095c4a50531041e0768d26820719c43398527267901a6546903514e5018e3e885050f9e01a40818063020b011c095918e80c701a4081804700c61c144a18107020a4f145798af10262168414e8db882632bc434f8a67157627343ea8c5321fa2a5453f83c5167e2594137814f115a253c8468f7d026d041e3828b16820b011c31e85f70e0a01a40818063020a202c1c28bd103960f146948f03080a041a082c063020a16843828c53008e18f42fb80631286040c09881ca820b018c3828943020604141c08bc7218227e41a683d31945041608180470c7a018c3828943175e041c0e5410380d21f5403186f325ee1f3c3d487d5008e1ff409d92591caa0414a034069808e01a403186bd0f9e04ec0818105213a2b7a094c96f05620eaa082c733213a2b72081c0630b661bcc6298d571286293c0949395272644741528ec101420d94986811a80d3018c2d9806912e6040c3e78dee8207018c1c08103130a4e8411581b50695040e0398a0480c71f3c0c387cb005e1f4403181030b4e04140abc0090fee2da461a8069151d04160048dec820700bc004804726ca4e0c0048acf0e662b4408193ed258a1f92081c0091596201c53081e91a520f140ac406387261f440c387cb073600bc0048ac712ae2b3c0818a8f00c63fd2081c3930fa2011c0c387cb005e350c00489570736040c5638acf1fea1f4402387cb005e180c0c3800914f227043fb908b16c22ad4530804506de04143549023036628a2082c7d1008e00bc301800913820414514410380122b1c5678a79138237b43fb908b16c22ad4530837500c62a3c59f8c771332264c45588bd11c63cc42c381990432040a031c7f716c2422c55a8acf1b5a0e0492c8063159a4b1436d810102ad0e6e017800912ae350c5678a791382011c9b28acb1bda00340acca8f0232392c566400d98ee0da44c987e5117a1d7400685dd0bb6066427f8159096e0c3610c848a830f1f2c0c342f39f2e13fa0c3cca5005e00240c387d127060bca0c3c02f0012061c9468a8e85e700bc004870d0fca4bdc3e792c4830f1c3494a8bd9070a425c2de87f7030e01a2161c02700520d020c1c11f1561028e25b84b31169018e1b08f2b2181011e023818315d1011e0318a9305862bbc0518aed008e2b944e480b386da32143d7860d0c16306439d867b04da37641f880b28307060c9ff4203847e081400884b882e7095c3728391239a26ea085c3c3193242340854143822a39742cd8471226e38e41b28da5028625540b98ec080c7011c572820314ca07a40518aed06f227246ec806307e20b0c57787af1306262c4c68c1917aa24fc40e8c31057f35741dc81931afe3bf41354063808e2b946ec820314ca060c3f487e718260afc0318aee857f011c57281e901462bb41bc89c90f5e42b44ba898b131a0f1c49f881d08220b740c9cd030efd018e0238ae503d2028c576837906561f543d7898b131a308449f881d0822103416e84ef057e227c45f88fb079e018c0c781930cf21e1469b852a8407060c55380a315da0dfc1018a7d06ee4a6c1618aef05e6394c07a84f108920eb46a4857a85e7028c57682c315de0dfc0c18aa7253613341018a7d06ee011c57289c915924d9468c87af070e2b5c4c1898b131a3f4c5ea893f103a0fa45978e8f1a221fa4418877f283a21d2101c23104050b0e0c1890e84070dfc0c18aa70406266460c85c715de08361ea924a840743441a58183154e011c1d683d515de4d943ec418381462bb402381831526080c577820d06ee0de453e8a65058626245a48cf50c72279c08a8b8b0b362f5c11b87c7089a2b9c3638ae88587028c57687ab0db60012106c2c301462bb40238ae503062a4c1018aef07de27241068ac90f5e260c4c5898d070e2e9445b893f103a1f7c67a82f314ca0dfc18681e7067a133415b840b07621a2c13542b787de17242048bb904da0adc1d1433d86fe00c49e19370861b10342088679075a0ec41d984ef069a09ac06684d30ad10bce3a383ef008e2b944e481e91e8a104433c83b107660c0416e84ef0a32127c1358aeb0a42310c55c420d8586028c576804715ca155c3d7838719ea08340238ae519ea1f7c4c6881d07de27240f48f4508220ec41d984ef20a609aa161c3ef0fd2028c576804715ca082c1d983b107de2724322866d0f5e263440e87df082213bc26e826a84170fbc8558cf484070fbc0518aed008e2b941618201876a42b43f441bb84160ff20d8c2c5130630b475189f081830c8c24440b38166190c1fe40b393062f540df87e4810b1b0436286a108b9020e39a826a808f02140dd80a315da020c05980c115260db43d6898317aa155c0238c76827b0db43d6898d103a260c616806107863a8c06e8bb70f4a0c8419191a3176a10b40c6845f082621dc187821c826f20a435f40c1826e29f4041866901822bbc28385f8818304dc53e87cb154e028c57683770106261c4c6881d061e04f42bf86690fe203048258410826f)) (q (ReplayFast.packedGroup 6 0x1f646948999132607a40f089071156238c2b185871e3a2e5440240a999ea1f3c0c1409f8792079c694409d8e2a01342df847a811f002461f406380121eac586404381ca032a01bc38f12cd00ce1b6925a805f2a2c5598c850305008600487f901f10026004802100c6047c097802f0b5636bc005402f806600dc2ab809d01f6011c097808f0192357c0198557006e04bc047809d001202bc07d80470bea151401780630086047a047c12f013a030a021d3fd1536495406d831f1f8100ce097802f001200dc0108063023e00cc021809f151e2b341d7913d26c64fb4530924314f22ad470d88c9111a23ac047409f806604bc04f937b1c26032204fc021025e16840178a31254d010e019802f0012018c57e8ad1008617ba019c033025e1adc061409da6c600ca021d0f7188a01441c2802f0e020bc2017c063023e0024010800b248a02740548033004200bc87e85a102ad00ce0108033001300dc0108063023e0464021838d013e02747ba802f020a002407d9365159a2ad45f98047133222ac83d8ac7257a02b204fc043071a3b3401b817d020a046407d80470276027a082c043004209ec6234043a51a010a061d37b0151010e518802f0042046402180c3015a0a740be806321d1030e518802f001205f40108dc70ffa048c0108a310ffa0464031802f02fa0e0408292590302030a021c11903be0e044bd80fb0396027402141df8e1604641c592fd173a08c407d8d63039502a601b80fb0151072e0108063023e00bc9b28009076a2fcc4cf881d039636c4684871125d1072e010800900c6047c5f9899d127e00dc53081e9053a19ca0d9cb7f03331f34023417d80c6047c01b81598f9a05f2054c0a9008d046608c833702b1061e3e4817d919e011a0b2c5f526f1027e031809f023d0566031811f023200dc3e4809f008d048e2d08c3482331bcc08c802124ed00de0918381004200dc0194123824604be0108063023e0fbc3f4829d1e7e00ba091c063023e00841f7812f024600dc53f83750242362455d81591eca1bcc5658009005e027457a830f1282242445788cb02fa102c1d68c95019a05920acc021006e018c08f8e350042027405685ab276104be010812f00c6047c71a8021013a00bc0048acb025e2bc401b8063023e4f641f780ad15b2152c02390631dd904be01b802100c6047c0978119001504be379812f0276018c753412f8042361c3df4037804200dc9bd936315960024097802e82af0a740318f1e806f0084031811f006e00bc14e8cf4806f008456c8063023e0fbc01b41258f92011a091c021024a048c031811f07de02749fe87c722d104be031811f15e20fbc83189fa824b0494091809d0042299c031811f277238d2092c02100660084533812512fa014c78c812e826f23248028411182605441ac412f80c6047c01083ef02462b6401bc7c9006d04960108063023e048c04e8e3327f9048e091802114ce00bc00492ff1595048e0108a67005e002456585bb00c6047c091812f1529048e4a185bb0042018c62380f52402014c64a8fc308c102be01080af175d033e226888e819302b4029802100c6047c5788a8115fa03240678a971e3229a41f790ee819f00845408af100c6047c1d783691c224904a198a68819300840568afd15e22464031811f1192231c465896d258204ec0648a9701161f1c01740c9911a215455e8a8100422bc405680531e320e04534812506ea07a40228c9e815b018c04e802f0e0a02b49098009159a16840108063023e02bc6298a97233a022c46340ad813a00bc056870500c6047c5e880210702002a056c0090afe0084031811f159629e407d8ab51b9a1b9c5f98999133a267c42a88eb127e20744038a6106ea011428d81df07d502a603190088067018c61340218b060024031811f00420fbc01980a9151e45542c1800901f6011c19a85a720462b1a054c0330b060024010841d01523e9c53040a98b06018c08f87eb118e1c041da83ef02420dac205830122664d3c661403380c6047c2c18009004229e40198a8f083a1fac4638e6115a202a48c48a608153160c004802100c6047c53c8033151e1fac4638e6115a207ec55a83ef076a0da42058303081a244418f841d138207745b58ac71826216c40883bd0432033c091844f091100ce0108583001229e4031811f076a0fbc4e0832b006602b455a902714c20dd402280a915a20c3c39f86ed1816102c46488c7111a2f5466d8bf30e661cf40fe8acf043e1f3443e80470c060a4a054c0210b0600cc2d38156806700842c1800914f2018c08f803306ea29845b087f715a24efc7dd40338b0600240108a7900c6047c1da83ef00662984054811915a2010c1878ab508161bcc27d40a98042160c0048ac700c6047c1f783fe8067160c0048ac716c21fdc5688733159e4efc3e68acd0d4a011a010c24f004216cc94a40218b06018c08f8021006602a42f7873315321f34031811f07de00da054c159004100de8118046804316cc0108037008e49a462940218192018c2f780a90b66160c3ea806314f629cc0c3841d149e1bcc9c9849d1d82008436987730fa502a6031811f0b0603240548a91204e2ebc2c18733026e2a6201bc5d100c6047c06485b3006e314c56f86f31c5e2b6a0c3c5b306a6112430a8f071f6e018c81386550f9a128a01bd0270b66) (ReplayFast.packedGroup 6 0x1f2c5bc8b3b0545027e0b38119013e1f2c0c1831f020a0f0e246833c813f047c09081fb02ce046414e87a50302077c09d8157011e1cec39c809f04d60f0c4c9861b020a0c7c63b81830c3b17dc061461b8666394c900837f075a265c3ec8e750be61aac1584619846614ea30ac5f50249059e0b3842e8bd709ec3f4442f8bd604ea0f0c3ef0bf1059e0f087a503f606040ef87d5011e1cec39c86070c2a0e4c30c8321064631dc4cc899d120e24fc9138dd902ce3a3c1f8842e8c331f540ab8181020a1864064926f1fa518668aa86f1253a2f7495d88f31c7d18560ab82f10e8e39ac1b741e183c204ec3e5833519ea060a2f1c31f0bf1142626b84dd09b6178c84740838e6e020a1e1c8e3015d078619a811f03f606040ef809f119a0604657875d015d028e0c0813b0e7603ec3d281fb03be0c7c19083230306030c2fb863d03c2028c2ed88d1114a24e44ce87e5190206fa0f0c13b0f4a35cc4c987e5032b22f46c041678656077c83187e71bb2304c3f486090c3203243af81e10c7a09ac5dc85090c2a03741e18167032a231a30cc7e70ebe376460983fc884b10943f24617923a0fe4129826f06b9185608281df0fce304c30487470ebe078413585f10f2918266ec82978cee1f9a0a1c1430a161dbc6a34295852a0a5c01e450b8ab2142c00a43d58a8a04920f3c3d51ca507860f381e1113117e63e581828be304141b49081043117ae3e581250306154646781fa83570fbc0d589390fda1d743af885e83570c7c45b88d1073e3bd40d582970aa21bfa2eeca6d03d22bd22e8c59f0aed173699f8a850dde2b022e3cae302762cf456a450d8a1a130a16cc69f05b21d6a2e0c69f0eb22212159c709062e4c343cc82b3045e4c8a159c2f70565156e036855a80f70454590807b1cb916f637d93188b771eac4c18ba509e6400ca0487ba8b67135c3c342f997160be47e9435b83e6149c34a409f8c1a027a069c6f101a5016e374805a86af0d5c1ad41ed86fe07b22d8c5d10c6516be2e887d28b5b174433145ab8ba218d200dc5d1003513262e884c8898f174426344c38ba2130a265c5d1099505ee2e8817a808f48cc023417182e2011a2d3c61d008d168631080468b0717ac023416d82da011a2afc61f008d130626080468ab3198402345558cb2011a29fc657008d14ae32a80468a4f186c02345238c32011a290c617008d146e30a80468a17197c02344bf897e011a283c2c3101d009601287f281f3426c07c4505803e286227dc545168908e62fe9386827b47d411c405b80b604f2219c071086513de7f58ad083bb0dac0ee44f19f5e14fa087c5a3021d134e211936083f316c40fc44cf8e124cda201c545080512ce37784ce89630dec63244a38e0e241224ec6ef178900ae1bf8e2c802700ac00943e39a664722014c029111109c613883e2891f1bd47f044898dea4d7223dc7152641118636d9316889f18b4221403b8076047a21ac91303bd107699581fa88374ce40fd4409a45203221ffcbbf03bd0fae8a581fa87bb43d40c043cf96da077a1d2cb0f02310e8e5888104870b108c8b3426783924482099c04d0b7e04cc1334363a26a4202133c24b009a0f3a02cc36d00b10976026870304b9015e85080570709065e2f8804680b327ac1b3837914b60e9454880590746099c1b18a8d009a0f3c0cb9228879f1c0c5f0825d257e4df21b1c3a515220e8c1b143a5952a27ac1bc8a5b214227ac1b3837914b604545f0922907d2418c54c8bcd03310d8e54a83670afe01641b18a9713d60d9c47b87e886c7368c0808c5106c50e8e2bf805913d608dc125922907462a3437184570f5626244c08b4921f50e8e4f5824b24520de452d857f00b2065e0cb8cff1535099e1b6837914b604441b3836306da0fec8f240bf8dc60a6c22b898110763e4c05f87610ec6099a0cbc9eb0e2a4c84026922906ce065c1d183a5026614e46f887f5190e249a1d2c9eb032e1f2ca0b8a95256e47921d1c5ad0b7e01643e393e087370fec1af4197832e2a2c1cd91e507de011c31c9023119e2a447ce8a94832f1f3c0cb439b8f9a065a12ec24b1a8209748248da6847b1f7c84e80c31515065e1bc8a5b13d6065c11e83919f3a34cc1238384832f065c0238a951532392c914423d832e394411e4197871a065c6f7423d95224274023419795320de452d922913d639441c88a910736065c5468529171a0a6a0cbc23d009a37c429c85bf08f612c432b850b0a264c1c62085f10d2a065c222807487372a449108a94872304548239417151a1b8c3d589891692316c511438d953e0db409d438b8a26294c9ea877a870b04541c18360870305f40fd80c9206604ba177c6dd0d81010e91a804282e70bbc1b24009801205ca1b7c0091e350d4e00486e08473002411c43378012157a19ac00922d90c7600484f6807b002401e42f180123aba165c0091a1908f6004823c8427002410942b18012286a151c00923bd0a76004855484f700244ef426f80120e42127c0090ff108660048a8683f7002457b41df801227720e5c0090ffd06060048b0482fb0024584415780121fea09dc009161904be0048ac2824700242e6411f80122b8208cc00915a504160048a9c81f7002453740e580121c62064c00915fd02a60048af7015218f40cc40c38fa2011a057cdd9172a0ee2056c5430c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x146c31389851aaa0edc72f859d210e293c213842f8de224aa213c47718aa2c642bc82331d350ede6aa83b7084b427408f43c3820a08cc74a43b78e8e0dbc1aacd4f238a4d1218ec5210a4e01d2170c505238a0b4c58e823484f71b6c378870701921a7c68b812e84eb209c09740b5816a159a106c16d032d06de2138f488357151448d85ff02b606ac45c891f074e1c9c2ef41ab8a8a3ab443586a70e4a1c8c37f88ba828710cc01840bb86a602ea00ec01d0b35010e81684410b4640b486484e90b620d540ce822b008504ae6268ec31cbd01e65e3802a801b254c3cd8275090d001e0c0812b000e04140fd800d04663a5403c400d830207ec0068079811e05f418e813a801b00340c08079023204ac0a181ab0de21ab4215820d04f60cd40db427b8de22f743568157257639d41c29390841b1bc4356842b028609ec092854505c215820dbc11f0a8633242128902828707ec30385f5024a04ea003c0070306050c047820c828704ac0c0800d00f2001c0c18119036e07ec21783b703f6109448186f102321f9438e871f0f4e229422f8c7d0bb6050c07d43b78efa04640fd811f066a150c2848425120624dc22f8cc9078619c475b87e5172a0edc23f871d191d117e303820c884b21a438e87e485c31cac48187231925001e00381ab825601e408c81fb0302077c8aa810505c2023c0be813b0e6e1cd43e5827b024a060c2fa83af0355105612592d687870cd43f442e180f204ac8aa81050dee04640fd9081226a3014356824b163a108c01f828b06ca03ec1f48d991d52060a108c709180904ae0958183030203240b381fa836f15140614167885e36e2095c39306de0bc206bce950de24c341088c7100ea05ac1d5409f85c204aa03cc18103f6035c0db80d701f6027c09d81810f960f0c0828d5703f6077c0c183af00f217cc315862d0abe0ad431e81ab0e6a05f474a86f1059e1f6c4d9407983060fbc0928079025b408c08f40798b4638746268e5f022a3c1c07484731b4a01e42d640d7813e04ec0c08121025a04143e58e7901ae060c0e590690192355c74a86f104561ab49c5862f0882048c083892a825b04b40c1809f041904b60c0809f027607ec0068e4f07de0ebc46388b7073e1c8413d87ec81af1384051c12d0061027e2ab800d03f606040ef87d5011e1cec39c8157013e17cc3eb85f70c1a09ac05181e9084a041406b841502ce0322212c1fb03020dac21280cd0af6111c097845f0672085c74a80c920c60fbc19f445f83d222c4616893f118e33940ee8df707e20ee2212c36b03f60cec61688c71e5a0cfe0618182814706040fd80a3036f109406440a381f635543ea81571df21bc474a86ad13661104167853b00ea09d40798e1d21d9027e0c087390e76023c2ab800d03f6077c04f80fb014604141098c77133222b40db82190e1210940648ef91d2a133c3568217044a05fc220833f01623d0c13f4425853a36e20dbc369036e0a7410b8db91d2a0322051c7d502ae07ec06b836f195e252c08f409f8faa055c0c087390e761ccc0478557001a07ec0ef81e9013e0cac06b80c9082a028c1e4816788be10940b3445f9aaa04ba212c73b0e7209fc42180450dce4ebc3ee8856882b0dd40b3c80b0431028e3ea815701ae0324051906281af355c8aa845e814707ec0ef880b04320fcc1f887d9133a24fc246409f83d2077c082821306d634a41cb90150c8a190c1f880d7113100360c0800d01f6027c10c80a303f6077c0b383ef07e20fcc0c187cb082a04ec399873b091a24e45ea87d90efe0f24212448d83d219e43398e8f076e18fc3bf83bd008a266442588551429059e1ba81fb03d2077c0b381830f96105409d873b072e0f24304826a82cf0dd40fd8a2f0bd604ea051c0a30656059c2ab800d01f6027c10c837503f606040ef84dd091a060c1f785870aba0114831812f1aae03222c3c37503d235748778f47124a10322aec1e91192215409a8609032220fc9d7448d83f61f2c30e813a88bf3a5477c86f10c3110be31e80c28147041404f800b030600343e580a2882b1ce4106c7cb0275059e00680fb013e04640b38105001607ec8bf85f90275059e0b3808f085d059e0068119013e07ec07d81e90f4a083411981670de21ab421584150276055c30392bb0ac2146461d44158f4a07ec13d8615180615820b3c1810192059c83142938c0e1dfc66b41678192003408c809f043207ec07d87a50302077c1f781830f9604ec0b38293085601144e5812e85270fcc1f8837503d21e9430391af01b223341dc86431b71083608c81fb0f4a06040ef8e950192418c0f0813b0aba059e39d87390c0e083204fc00d01f61e940fd818103be027c047873b0e721c240b3811922fe181c08291550462032435a842b041b15845d2890712722664747816f8f72418a0b3c09f011e202c04f808f02ce1c2412b800d01f61e940c0810504260c84191836b177a0894117816f00ea1124356416f8e721cec39981fb01f607a40ef817f119a0a4c22f88a3082a0b6c076816f1192032c45581010236047c19a858682cf060c18f880b0209027e09d809f0bc6041204fc13b22aa08c41b7820d05e100360b3811902421e940fd818103be0a74246809f189a252c72f8511020a015c18f82190306030c3e5813b0bee0032246c1670232355404781cb0276) (q (ReplayFast.packedGroup 6 0x15540cb414585a6353c055809901361bc40a2853927a6067c03a81a126b208ac65b8c052662134c24c826f0a9205220a2c09926da112c01f813fa36a37d4165834306bd02ae378913521024d146a380ab238a11bc883409b8de2355477c8bc91d2a0b4c0cf807501424db487689cf26b2092c18c8015226a14c43cd408d807a001c3fa87e1011a046404d8ef90061026e003808d023200f43fa87e10136033c3788e951aaa0b846a740cf8b3a293c217408d87aa00f400387f50fc202341698e94811b155c01e80070fea1f8404d83ad0faa023429c853700ea0f5c018817f034206940c183ef019e04fc3788e951a9e121c5ab413f820a1df409f8da71fda420209fc31f03be0d9c0a240cf820a0c7c1f7853700ea05fc29c87d50efa077c067836106ce04fc0a2c38301f6036c59b8fc1115213745c2839f0576246a09fc05304de05242d486f10ed5033e12584871d29023601e80070fea033c3ce879f226a1b2c9d6869903ae0232067c0070fea00f43f0809b019e0c5400a813f03ae0754644413f8d32071c0e48c88819f001c3fa803d0fc2026c95d83190f16025c6bc8253019e329c89f8eba819f1a643499121028a04fa04dc09b0a621db43ce879705a21bf418c403d800e033c29881ab000e00f429186250232151431487f50302033c29884ed01920dbc34f8313033a1924326811f055e04bc3e5818307de0acc1d683db05a204143cf831f140e1b6c435894d11721afc77a839f08a2057c14a42b3800e033c01e80c90626148c2f986290c4a04641b7819d0c92047c3fa82af0f9604bc2a282b50faa1df40ef82b304320a1437380fb06ea011427d891b09ae136c665849086270dbc01e82a18c72067201ec007019e14c40d5836f007a14fc32d84248357026c3b686f122a21e6c4a98318807b04ec067809b0132001c0c081df01920dbc0d5803d0a362614212908707c6113498686db0b5e418c51182a107e2253c0a78104807b001c0c080cf01920dbc0d58687007a04bc34f813b0e721cec276809b03be04640b789071156253c219854510d6091c08f82f7104e088407d42f7840e333c36342478c92459201ec18101921a7c1b7813b0e721cec00380cf0a6213b40ef8d5502320bc40b780c30be60bc408c870709da026c123854510d600f425183190f36144c25784a7009e111404fc37f253500f609d87df020a31dc19183210fca1f9c4cd864d07e2256404f803d096e1cba0d5c2f103560bae08f82c9a13a030a0d5c0990a6206ac17882af025e0b2406142af81322fbc08a82ae859313b40ef813b0e761ce408c816f0be6054483183e907e20ee4466890703be0a5c81b80fb01ba3f4c082416f933205ba14bc5450d3e241c4a7886b104e158410389bb09021b1a0d5c51b084a397c2ce81a2819f001c067867f0cfa06ac4c2829703c318e40f042978de249e474a41e183c206020d5c007019e18e40d5865d030210bc0f0cdb9019106ae067863903c2047c2f981ab04f7060408c81950275091e039806f0b55033e1db80cf035604ec08f81190be6001c0c08195063a091c5f9833e848f060409d81950a86264c061818305e21c741b792030785078667a833e832b150c0ef8649032a0f240ecc8cd172a0a0a0cac649213a1f640ca89928357046408f85430be61df4003818103be1f5429186290f960ad40c1864907de078408283af063e06ac0ec84030e4a248c453839e83c3046408f85430302202c11984830d5e0dbc13d41d990d6247c2ed871f033b07843f740cf876e001c067819d03b21bc42428d4f18d615020ecc015023a18a43fa877b012a07643ce8685149d076616791e10d65067600387f50f96060c1f78629056a0464291854503021f542f9877d012e0b5c189842f01920dbc34f819d0d0a16942d4879f025e03ec3f786db0e12192c3268219071e25843a284d709b61e242b0419d812e10bc06482d70c52148c2f98f9d0fea1f2c0c183ef056a04642a287d50efa077c0d18539025e1fbc325864d071e25843a284d109b61cac2b08327064a242441484210079033e1db81190be6001c0c0813b0e761ce422f831d033a005421782d701921a7c1b782f10596076408a80fb019e0d7414b82f705d60b242c9844d048e11fc344879885931a1c34282c8852f0d9c39c873b03be0a5c238844d0b261694097848d020a0df410c86e7008a13ec131448d98c2053a23fc69f05ae1ce439d811903be091c23882f7262911c63ef869f0e721cec14b86c70fca1cec325864d01120ee444e88cd05be0f2459780d903c6266c4ce882f12b2176439742978a8a2534459864b27a1091e0ef86db0d7e3e5c45940cf8d3e0b5c08c81df048e0bec1768219019e1a1c34485930f36113436d86bf1b72192c45940cf85da0bec07d80950f3a4b2c09785190d0a1b6c02280cf0b2507661b282fb05da165434386850f39067600383b708be0c7409d85f30302025c08e81d9033a16ac27480c9027606041b782f105960d941af8237052e1f644cc894f18b21b1a14bc21306fa0954359419d835a077c0ce41d9823a06b41db8007027606040ef8471033b05fc0f7819d119a07641f4829688e31bc422f831d24ce16aa22fc07300de16ac22f811d149e166c34386850b4a10cc37884710f3e150416786b488bf10bc219c36f084f030c17843b7800e) (ReplayFast.packedGroup 6 0xe7412981af04de0d841ae859104f506561c1825c81471f2c09287c7045900c61f78aa88037006c018862d014505d61f78aae81c7114c3238dd080371f1c72980e300362f0c0ca855f0c5605d42cf857908720d44113811b16e61654065846703a216b20bac1950abe17cc071801b17860a540e287af1302262c41d893f039605d43a38dd30f96070c22689c70459065600d80e30ba2038c00d8195178604943e585770af612540e189c70e8e072e84e87e50c7a2b620cacbc30329006e071801b04cd070e0e1914c832b072c3f0401b81ee038c00d844f00ea167c3128269044e293c7508015049a0a7c10a401b81c60a540e28279003617cc2af862b0ae215b48ea804f05161f2c3d78981131620ec49f819502ea1bec2568dd282eb2b6431e817485171f2c116426789c235540e5401b84f21f2c0718123024a006c0cad0e921ce079a00dc0f70df611a49da804f032a099c077801b04a2282468786d2832b132c21b84c6824708b409240e39cf21f1c14a81c50f5e1f2c09281950542048c07186db0d5a18bc9c586af179215bc1158d27085e10740e1c63d21d1038e09282950f96048c0ca82a102a226245a492731ca60cac2ab828b019a103c0e1857b0d5611049c58d27016205fc21780e321d220fc31e864b07722bcc53f915d15e10a2e4c58c21054a43a43f483e9230e449414542a582a2262c610898911da1df431c863d25d6192c5798a6715521f7c3a393c50ebe420453f8d9d1afa005a150c1cb09c107d65548ec50fbd065609187cb1ca62e64254859d01ee293c2b981f5052e1a5469992731e0e18bc0ca80ef04a2039214bc4e509e1048e09287cb04f2394c11681230aee03dc1588f07089218bc07784c90de2006c50490e885170fbc5548a7514ba07a42584279824a1f2c5cc822d845a2b7456f8b97154908b6324902319ea48348418aae83cf2f348118ad8838b0a540e28347045a18b414b83670f96079c092827905420fa414542a186be445c08e80151fae11b4077856f0b1e12f2145c379179a299a13cc07113d215ec21e811b1322032c8ff817a83cf0a540e2812506f229748428a62838b08b4316829706ce480407a8e5303ce088c2bd843d021a032c0e2814704f20a2a0f3c22d0c5a0a5414b915303ce0ddc53f8a7b16a229d214bcc3d052e08b403880730a8e444a14bc29504620d1a116c29506ce00c4729834d069603dc03a822d068d0a563e3803484fb070465d427ba5b2425213acbcd0249099e21c931c84bf1f3c01a41f9909e164a0c2c5a91a6606120e7c6390c92047c2d48185839e06120f7c75506350786026870f0a5e16fc6f489d71b9d075e88980f30141073e2d49394839b146c73441c7a59a05da0d7d15125b201020cac0ef131e4f2c14f911282ef2c7437b93288287421408f408f947e414201ac035011e04ec47387df0bf1011e118837d02ed00f636c914519723aec88f4035800e00f401a814303c205bc023811882df3e746aa859d1fbe293c78385931db611dc2988694828b1ee43f34047830200f401a80c9000e011c0a181e106de05142134153810e1a7c27e84f914461b1c39782df040a0ed41f7823f06ea097c20541459f3a03ec09d87390e76077c0a281531f2e05ba0a9c5451f3a03ec34f81df120e253c4358153149e164c17b801508ce09d20a9c5fd03be169414b812e828b04ec39c873b03be0b5c6dc864d0c9605bc1dc8907119a036481b412b8a56196c699865d1aaa16747ef85731e0e31540959225049a16bc3ba822b0549050e01a836f027f1f7c17581828263202c29c8c56808f1f2c0c1836f024a0fbc09887f5024a0604064869f0fc21f2c1b782a1008e04642a28183075a3e7407d813f02861a6429b8031020a0c7c28b41438fea1a3c8908267012e37cc08e87970f3a09f48e0413f9f3a293c8908696808f1fd43e5818307de3554098859d008e3e74783874882634f7c08f41298cb602363fa87e10b3a12a42b981a5008e31540fc8539092e49ea023c4a9034a16743fa8597035e050c74c4035811a3a5401a86f1059e01cc003819b012e04c409f803d008e02643788d4f09a6108c52784750a72071c3cd4047811a3a5401a8229045e1bc494e806f000e066c04b8099027600f46a78d6f008e04640948d33028a1552094c007007a02343788e95033600d4037929d045e08a409d813f012e04c404c8d4f1ade011c10c810506d2085c0c08195030616bc1f78b5b032e22a40a98b851de9011e04c8bc9007e011c5fd80cb032e0d4c2d782cb06bd011e2aa81d1186e04a42d740359d2a001c04686f10336025c098813f007a06746a780471df201d40e381ef196e00d2023c007011a1bc474a819b013204ec09f8097026206746a78d6f007a06040e38cb7032a16bc2aa819702da364c02341958232030c1fd85fd075606540e881cd0b36047a0e3c0991ade1b3c0e383fb21be0eaa0e3c5af0aaa065c0b68d2b039e0d920d5c3851a9d00d65e48034833f026408e865d0b36134c34b419d8de2066c04b809921020c643cc879b0a721a345278354833744d48408d47002a14c49e3879a828b051408f413f9d2a023401e813f000d05162fe827a827f1bc46a7814517ba10bc08e865d149e166c09f84d2828b353c16986f1015602646b78145087e108c03a8b1d0daa066c24390170b5e))) (q (q (ReplayFast.packedGroup 6 0x9d449c89830ce610143d742758a8a2e9413a40cf820a07ec1f7800b1d52033a13cc5f50a8a1f943f4815119ea1d7420284ff0ce62ee449d8939120e09d646885630a2a3a7a0e8ce4d15e5042676c90db017a042203dc7c700f507169159226833f18142928ffc82631d4c0574095980e271203dc0950f9600440fa81d10f9601ea051d2d3236502563e5801115ea05d413a407ba41a09d2008c7c7006a1f1c008406b863e0ebc77b8c8a808f16a403d401180221fd409280470f9600340cf806b038a028c04a87af1c920db420482af0dc62a3204ac6db131a20748748639012a0fbc3ef87471ca249243cc409595561b8c5508539012a16947ce8df30345028e0e285450f56260c4c4898d174a30b445b8b49103a2dd487480a307de1f7c728827906da0c7c5038ef52062174c19740a3955a2aac54584a120c626ec1b683e9046e0a7c1b28115001101ae0cf8011008e1f2c3fa880b024a04c405186db0a8a1eac4c18989131a2e945f88b49103a2dd48748151038a18e43258f9d068e01ac1f787df04f244bc6ad82cb0eae361453583fd008a20b482b880885972bec534875f008a0ff427d80b7a0ae09b2035c151155a2aac2508a75154229744bb8a231b0a3df441480b700d5028e40580a2833f004402387cb001a337a0cec3771ed5011e37887f51a9e049400687cb008e3a5410b829705961514215819b0f5e260c5d285610be61f8467682d307be06740d087470fbe42740cf8aa485972a8c54783ef063e0ebc61983010f321d1c8d9422188f6088203dcfd306fe01ea15dc5450bfe2f9215ac74721010a865519085158d0a1614289ee852f0d9c01989eb17c204441b142958936420213cc747012a498a051d29d2255011e405848280230a543e380470146020c00887cb0b4a09e42f789eb241617b415086dd28161f9414b898884f3004405187cb008e1694041827905760d1c90582b505410aee19e802b088a3cea15ac6dd28162e8c3f28989241a0a5e31c8b49199e3482008c7cb0146011c00682970f8e055400842b38a563e72008c2af08fa004415042af806604547ce8bef00ad004613c86dd241615fc3348ba3163e1f9490681c1131218e434f8b491f3a0bbc29e80110c810a869098ff684f305d47fb4209959a2a5c3bb8a68810b01344a840838b4a1bd413c40118066095c2bf920b0542020c58f86dd1746262487583f307e22d241c788e5010a2874008820908ba1afa041cacd15f6274454b8a690a8a036c5da85ff283a0a0c04142a196062bf41508a9a854b42841fc822085432b442a282570afe36e46c2828302a23e5c31c837110423e74426804b14da1ebc06d8983131625dc61083231cf50a7e3d687e513062624325864d12ee2d2419089bb1b0a287214bc70f266906c636e81b084cb260c3f487df185a22dc13240778a8a1ebc3248cff1306260459e88d1222a36843f4941d00ed09261b5836904910a2e019839113d509ee2958592849b093413d87731a6509ee1268575183909362358ebb049909e6235939284d307ac6ae42679d462eac80041878b66061a12ec4db09ba33220d8c7af13122d248c189812122260c6168ba50a864454a0e83fd077a030480386a30916433c5a184dd036104a6103823e80ef0e3c0948076849b34cc596424984320e4407d422987f20b2c3b88473077d011e3e38046830f09243c341238bfe06245da4037806e1d92023c669001a1f2c0238181157e2c0c5568acf241a1ba475a87e9131a20743f3941d182624345418377061e453c20890050762412c9618371086216ec438849d03d5011e09187cb049a011c01a41558dee454402082fd0829011e12e936f001a011a06cc5ff2849011e2bf874b0cd246cc75a898912da1cdc39a8fa30fca1f7ca0e83e9038226e402393c906ee3f4428e85c30f76061c1368545151617fc7e98bb501b22972023c6391d6a3e8c0e083e913122d243a5857f0cd23e7402092130d3e05548cf87bb046e011c114425d8dd24dba091c7cb024509360ba87e7158205f43a3920b049a1b6c60685cc849b482c3af875d0e8e05f40068ad1155e27643ea87ab131a20748a893c906ee04940a882831ab60ff44ad882d08160c243a2422d885a0302114ceb513062e945ba8cc10c9615147d181c10e9626244b6873516921cdca0e818705062a5c135919f1a4225dc2ff8207143a47c47e8422781ca1ab20c3ccc11f4607040c342038b9a45549884187a83a016c39b8898801b1f1c00680348177279474d80ba811b080c4dd400d8f960034092808d0f8e070a060c3210181006e83a8ad8801b006c04680591aae089c77c8e95042e061c3e58125169a1bc4554863d0fca1d1c36986d11c0e00320c3c01b011a2a543e581871515089e04687c70f96089c1f7827503e9089e5548aad155e07463a58cf7024905760ae83ec827304841374129801e107c2ea40cf966a03ea04dc3831fad023631281390fea026c254859d149e02340678edb085e04a434b408d8c4a1214750808c819f1674312857316420a1421180cf08ed026e09c87cb0f8e2e6404d8125038b43a43248aa524ea2b6a0d7ca910c92479209cc625014612a42ce8a4f0ae606bc590828508460054074824d02720bd40eb8229042906be05184a90c4a16742b98a4f00363b6c7bd82970d2a1f1c31c8d330cb6) (ReplayFast.packedGroup 6 0x30c3d78983185a2f5416c808b06a905b677c84cf0b421bc45ee891d0a1600540b6819703324d7c58e41bf87ae2a543d789830116030c55441678016030c1d8408d942e25bc74a4011866a0044005808d0efa059c0df8af1152a0f5c5548a7f078a1b9417b8be6837f1df4046801102ce002c0df842103860f6a0b3c167159509d62fe854518f22192008c335011a1df4008827507ae2b2c54a82f7190909d63be808d0022059c0df83db0726070e13a80c2837f1ebc4c5893f13062f545d2877d0c0e23bc1c387d91d1e0b1c5ef8a97165e361441883b910ea20fc26d8d030ac215a40f4879282cf1ebc4c6881d130630b45ea8a8f07c2270456683371bba434c1e280b31b0a376430583b910ea20fc6ae82c503d226a2008c16704ae00443d7898317aa0b640e181bf0365004612b871b0f5e260c5ea82d9036600440dfd32d00c906ce1f0808b154506a65d285fd18fe21920b3ca9507ae0c14554408d811a03b608281fb02560b42046c08d001603b40b38af1152a0f5c4e68a7f033a30646c280c3029e4a7a0b3c08d001603b43d787cf03520f6c0b383ec8353030c4c18bd50c7a17dc3f28a031ca223c41c381be81db0ec43da89b915562aa453a86e5033a2f9c4c4860d0bee2d246c2826316cd023604687af13062f540768a9515220b640d48cae81db02343d789811076095c3be8d5503660f5c1ed8475079a03b483c87cf00c906ce6aa808d0f5e263440e89891692260c6168bd5011606cc12b87cf03a2187463b41b38f6a2aa40d9879081db0f6c2128db907d902360ab828101da2a3454a8a9705361b8c4c1898917aa20cc5a490d31b0a3764044838f110e23e416c8a9721a6095c3e78a991ca21a7c04642d9952a0f9454587b504162682076c157050203b41eb83db07aa1b8c14d8983131230b445b88331692434c6c28dd90112227403583db04ae1f3c1f6869f074d03b60ab8281060a0a3424a844908821c2460289b302360c5c03a80ed08f1074657893c503a210745798abb0fce467c0e085c1078a0b6436f428d93722aa40598c85065e2ab2140c709088e167c78984650d022e7c03a828d0502139a24ac7090d5912463c6869487570eac7468fde853b1f3c0c0412b8276022c1f78cf5118e390c14e4007800e04aa246c00717f5010e0038042890f001c2d74483800e16aa240c0070b8d11fe003910a88f7001c710402f800e00ba010c00700410cde003833688ef001c2814475800e3cf2239c0071f8511c60038f7688db001c4ca445f800e503a22dc00723d1114e00393fa889f001c6c7443d800e34ba21cc00722d510de00393088867001c9874431800e470a213c0072409109600391788847001c7114421800e46a220fc007237d018e00380628833001c2e24415800e1b2217fc00705fd10460038b38881f001c9084405800e46d2201c00713c1093e003824e87db001c5834157800e055a09dc00702750f960038a9e87c7001c53843e1800e2b521efc00716150f6e0038b0087af001c57c43d5800e2b121e6c00715c50f0e00383e0877f001c1f243b7800e2a221d8c007156501865ea8c7709ba022c4688c2d1302263460c883b103a204c7788da11b0a0ff41dc88f51202245c436874100c23574162861303d625a42c2406b800e4844831806a874f001c580853d077a220c1c788f9160e46fc046ce4b01190e7e3e78a8a8723031c135838d879239121b5c31f172501ae0038ab3242201aa1b1c64913062f546b9873f1ff614d427f435595522e440598f8324390c460618065800e27845599211063e0ebc3ef8cf51826058c8fc8f27081a0b74277889f0622018403290311e460ada1a1cadf006f20ec2a58649213a238c58a8b95006d0ad615a87e484fb26042a58649109217a2070c06104360c24513834108260c8c0f58fbd01c108fe41d854b047e09f481142e982a219dca0d8282847f08fc33b909c847f20ec2a59023213a2c5480f82e9006d061e3dc826d0a7a13d450588810d463f4411f4087810e3e640c34335815200d2056c00703f604ec19a80ad023d0cf60cc8034865f17dc0cc432786d603ea192c3cd0c22037480a431b879a184406e8fc0862b288c4dd906305ca116a0dec6510fd206f46d14313879a2f9c0c88efa85fb001c1c642f78bfa030a17ac21702f10bce88a87c285c30b843d542eb9bf61fa2173c7af130220ec58a857c85c321944c142df8a561652099c38302650b5e2958b2c85a3097c0c142cfa0460662165c6430eba1f92157c63f1c522cf214fc0110f55095617c8255171509e67cc82e50965079618f8649174a30b445b88d1140e153415d8e7f08061a9c2c4826d0dfe12d439682e7074d04965478543152101ee2a28de28033395c2e788d2802317d431e8545130626044c58387174a23442f4893f003215842ed8b951f2e106425d400d8ece3b3a003c7c70022003400340198c0a0062006c7cb024a01ec008800d27ba0a7c2fa82af0f561ebc02c86db06ee079431e8278855f15144c18ba50ac23c140e1429f80220a7c3d587af0db601641bb800514fd0a7e00887cb00622aa45798125001a4f742a2807b13062e9461681c30fbe05440f38e950de2353c3a38677042e10ac60686d30cde3dc441f8c8b0ac2159453f823704a22aec05885ff16ca037a13ac5f50c7a2f3417981511772)) (q (ReplayFast.packedGroup 6 0x2aac5528aa102df41d4669829a803303cc032877d003226d41f28a9715162a3437183ef02bb1eb4318898d1b7a1804140401981e601940b7840307b60ec420783d5063e1b8c3d68983116e10cc0ae8f97273233d42eb815f00320ef20b7c0f300ca1df415380650022001e2ce857308923c1c7ef816f0cb6001c62a84c3037d0a9e1828267955626e45518aa118561b8c13a8982837f1da439882a7244903ce07980111aaa019433481bf02c70f34207902281e700446aa853900ca169407983e515162a3c3da85fd07de33d40b1839681e700442d280651aaa00bc18280f2805f0ec455185fd005d03ce18f8d550e0e14e41ed840f07c20ebc2a280b323f2103418081db0d2a18e46dc83ed0ed21a0a059c8c9183221ac3d686b90fbd019606180b300ca04ec082818301e603ec008826705820b5c04c831f03be1bc41f787df10b61d1c10b86b10da10b0609d81050306077c527859d0f8a0462079c065002202cc0828267035a04ec0c1808b118e0c7c378866902420b7c079811f0232150c18d83ef204233d416087de85af04ec0c1808b118e1bc429c82f107de3dbc81042c1a27613bc6794267816644d437880111a8e005437885310da645441288953046a1aba0b1c6392819019606180b3002219a43be8065136a0f94545816307de099c2ab87af130626346de8bd5103a2684607854e84cf0fbc54883e5136a2a3ca1187af130626044c68dbd174a2f5440e8267181e21d2133c83b07ca1cec54889b5151e0494a1191151ace2c542be85011d15058e1f28a8b0cd215fc3d7898d103a10bc0d687b523560fbc20582dd10c1019605986b700221df416b82c108060f341d8840f00ca0ebc67a87df1b420c7c609816323f2103418184ef0b921c5c436826707c61ebc4c18c2d0a9a344c77f830c84cf0f34334812101e607ac13383e085830b5c00880b30cd21ed416082f50f5e260c4c08c1917aa30b4045883b13422e445528aa114ba204c74a8da107e2085c42c83390a0e1e9480f83b885830b04079cef90a3616d42bb8e95256603cc5d342f59aae0b060cc830513722a8c55282c115590b5e00880b30de21df416b82df05ea0f8c1d8806507aa0ebc18f82570dde1ddc40a83e1019a146c7ef42f5802202cc37882df085e293c2ce87af05ee260c616808b14ba0bd435742df8b524e4c5b182de85ef06cc5d942db8f9e2a62160d4230f5e260c4c08c190e762f5488a87b910250ad61e28983131226345ea8c2d1692207463b873b1de236146d084dd0112138c4518191031a0cec16d832106461b9418a409d8a7202720b3c0611305037606e81168167030c05980110cd2059c08280c90232060c132c13b0116231c1dd831f03be0c943e283ef0fbe3c9c2068c130ec60d620dfc7af131a20744c18bd5174a06fc4da8a8f152e2a2c54881251ace36141f782b4837f022c0df416782ce02cc008826107ca0f841d8840f0f5e0ebc132426184c226d45478a9715162a4409283ef0f5e36f44c6881d27320ad660782e684c319a418281bf8f6a2aac4dc8aa51546508c3d7802f1de2260c4c68c190c221f0c16282c1185a20746ae8179065a36141ac4167816600443be81bf02ce09844da8a8f152e2a2c54683ef0dc61ebc6de8631131a183c140c81d181e418c43a4261802202cc0df816703320c1455589b915422a8c2508aad005e1ebc371869f0c1e306439d872908aa1f0a0dfc52b07ca0f841d8831f075e1ddc7ce83e282cf059c54581992081059e3da80110a5615fc05986690332098414087ad02da022c0df88c715f6484c59f81668503260c4c48bd5185a06cc0458b4906622e445558a75155a3614372826284c3066400885a50a7214ac110827b08ce118c9e984cf098a149c0cb85cb0d2906fe3728f9d100629620b6caab033a29d20b3cf2710c102ce059825f03061f7c0cc836e8167030c059412b8dca03763718a76816700446aa85570cd21df406e87af130626345ea88b7103a02cc4da83e515162a443da89a11b420fbc60b84dd1b7a041e15b840a8167263440e898911da260c616812b01661c6c083412b87b60f541e683b1081e019423a93991b4247e43718ef1191609843a84107930630b45c8808b1556018455240dd8022146c295816e819f06641f640b3930626240458b4915562a8455284a10a522ab2008c0110de202cc09d81fb019e18f406e821302ae02b43f28bdd0e8e19bc15a8d4a81bb02cc0fd80cf0c7a00443788ef91aae055c0b340cf816604ec00880dd0232084c05680cf067d02b6056811881bb02cc0fd810502560cfa059c0b3152a0f5c06e8107240e2b2a083c0dd01660f5c54a83c5139a00446ab8abb020e29fc04686ef15e62f9c59f860305062332083c01101ba05b408389a3039505b606e80b307ae2a5455480311cce1eba06ec1bf01671df4059816d0c7a0a041f283e10f5e43e42fa898313160e1c06e80d511a224fc74f88cf1d1e05845dc84fe850318f42fb87af190a260c67081c3936a2194547416d8022355c77c80b302ae1bc431e81678fca1d1c5099344820f1bc477c84cf17ba1f3c48e84c7002a26ac6028106816705b40b3801102da0234061800b1ac226e40598aac82db05b40e183e50efa095c18841c38f5e260c0618bd513420b6430381b282db095c3be816d06220f920b6c01102da) (ReplayFast.packedGroup 6 0x2f7489a8015259e4b9437881ab0f35004e2ce8a4f0de22f7489a801525b631c448e808d090e004c37892e325ca247436992cb1d2a1e6c11a82d30d120eaa009c6f117ba005497291350d06043a004c3050f5e26e40098aa28003006412f8065002219a43be8009009a0b0404e806b0f5e32144c185fd000203ca04eca97151a0a9c548406b8efa01ac4e88adb157a02163d78c851302180c062803680d7155c334877d00030f143d78c85130626244c5898d183201ac3008603185a23b4610881d00023e5c6c280c7029e235447d826b02ce14b41628d5d156e0d0409386f880d70f144c1898d17aa30b440e8d7318ee0b0c0a88d85018e1804436826904d501360048065002211f46aa804d07ca2a5c5478a910bfa1924a1190231ab22cf41f883f301a901366aa804d08060f6c1e683e10c92408c77884810fca0fc41f984590d760ef406090da809b35540b792071aaa19a43be8ac713821ebc84e875702cd00b638385390b7e0274016804d0706144c6a9930700ea07cc0f0401380d6260a004c0650026028400489b507ca2a5c5468a8f0dc617f46ad8be7078e076a004c0a100ca06240508013001206b400c80650022038420183d507c21b8c2a28d5b0f5e260c5d28c2d05763e5c6c280c7077a09ac1e08085124208b459b40e18cd2077409587ad13062f540a080e10272042a0eec09701321c2408e83fb06be0d941228277223e315435a40a18012028400841bb89b60f1c43a40138022004c004410b823a0e6a009c5a5149d002600c8065002600244da83e5152e2a3437187ad13062f546c2810b151e40e46ad83c70721042e3d6898916922a5c00887cf1ca22a643f28a23005f18e4017400980260194008810b00120f6c55e8a81078a1bbc5f385f30bfa001c56640098216004c00c8065002219a409581dd2302100c1ea83b7130626244c68ba517e22d2440e8d8502a2031c436800907c2356c15d826b07820c2410d841313a607aa004c1bb0f9e107c1f687e707d200220eec12b0cd21df40ee87ad130626244c58bd5185a23b46108d731f2e07fc4db827514f2038455a8337078a36140a880170c0242341fe84510bc107fe09587ad13062f5463b85f3000d077633481210376481c07041db9b0a0e420ddc5a903ae313472f8115000e1f3c1c58d3302bf19f433f8d8a8217004c03280110216057c0c4410b802615fc00c8065002206ec20183d50dc61eb44c1898b185a30847cb8d8502a2031c1de884b054a0f8c0af810b07c215146ad892104d610b41e080c10eed06ee334877d054a057c3d789831312262c4c68c2d11da308440e8f97136e01ac5308ab5066e07741e28d850dc618041dc839111aa23ec6ae82c50a5a0d040938dde82bf001c3118627099d004e00c839300ca355400989b507ca2a5c54785fd0a8a057c53986e5033a2f9c4c183c707922e944688d851f2e05441c883fd09b613445dc8deb0acd057e0328d5500262a3c2a28a9707ca26d400c87cf1532057c52d94271b0a031c466415f84420042009c0110b4a35543838539003201940af8189002609bc02784af08ce118c00a89f513f906261ed816fa40e2b32009c7cf04ae355423e816f07c20f8c1f68ceb0a8a036c34f89831312260467e8869174a2d242fd8321064615946c28f9702a2004c50e84170d8d05be3e782570b4a05bc2fe854519fa29ac1e281410eae26643f388ad129e0fc41f9818882df14e43838d550b4a05bc3d741899f2e36e41de86391106164c22691d90d8d05be4e08983131a2f5440e8d7318ee361406385f30c0223341358acf1aba44040ed8d330d29057e00885a50e0e006408a8bef002a0fe41b28e5d05f60bb434140e1938229e41e286e5033a2f9c4c1898d0c0230b440e8d8502a203841c8415d938a01ac56340f393a22b340d48ada818b08fc466406b974a031481b402f889a421a00cc065002219a400c802f020a03240c1826507de046481180a1023d00be00c81ad00ca00bc079840307ca0f6c207831f00d60f5437187ad130630b445b8e5719160dac21b93991f2e07fc0af88c480d703cc1f2802f075e0c7c00c8065002235541f08777010a01aa079c02f00ca00443be87b501e626d454b83ef02de2a34371815c82df0fbc29c87071aaa2a3c81c87df133e1d1c40e9061081503ce182802f80320194008877d07622a2c0178267037e02862ce8a4e810b1a6c1f1406ba10a0f3200cc065002219a400c813b03be04140648183063e022c1dd88c7078609941f78cf502a21f7c08c90231022216c89d840b057a047c066821703120c04277826b01420b54300829117590066032808500320f941ed83d50dc60ec43d68983185a22dc9cc8f9700d605442524019803217cc64189a081672aac3718aa0810b019404280b302c503567788459037502ce04280111aaa0982042c0110b4a3554383801900ca03cc20183e507b60ec41f0831f0a8a103c1d780b3081a102c3bb81db06020f8c06a86e5076e00b4026846708c6354c00a8483034e02141218225051103562a2831f0f5a3bec4c180d5140e395c351848b0b9103ce00880190be601940798a970f6a26845f389990dca30645398ceb0442296a079c305005f3554017401980ca03cc00c8281152e2a340b78a9085030a04160c3db079a0f54153c6e3103641d2140c305037f)))) (q (q (ReplayFast.packedGroup 6 0x2f5460c80d50e7e1b7439e801b1596299c51b87c30f4614f200dcba319fe07043d7898317aa0192005c00100160f5c1ed83df08da2e8c67b80c3081d002e02c80150002009400580690f5e262c00d8a8d152a2a6c53981f714b5006e00080590f5e006c14687e501861f3c31e918e80d33c4c03e81a70175009602c80010f5e260c5ea8025153602fc16c402580b200545bc87af131a20744c48b49130630b412b830500361f9c3f2802500621f3c0e84025838201643d7898b184226dc4c18bd5004a0196a0e80d6804b016400087af131630844db898d103a24fc4c18bd515fa17746c28d5d0325006e4c6881d00b2000490587cf078a4c7a00ac00102420094016801b002a11f403280eb0002005423e931100b21ebc60c80af0e7e05dc7fd83ff0e7a1f0c565402d800200b200dc00101d6155c02c80010f5e263440e898110762624476896d18320484057806900ca01c40b7873f010227345788e8500360c3c7e88c850a3e1352040ccaf0c7e0f3c098858a80d301643d7898317aa04e463b402582d6048402c8001029e01a420183e507ae0f6c1ef846d07c20edc3d786dd17461f944c18989033e0fc41f98643174a30b44b68bf107fa0ee40e29035004901a608a80590002020498887ad131225b40b48a9515363b9c034416980b2000498887ad130626244b68bd51832060406a873d0e7e05a44e68e8515762b2c7e8851d0f8505a600093110f5a26245a4896d13062f540b492c10fce1f941f4863906ca008c2cd4081800202047738184810300040c0808100b200043d68983131230645ea896d01aa1cfc39e8189139a3a145658fd10fca13cc3e141898f5a260c5ea8169030b488c3f24169800205a20c0c00115022a1453f8a790dba485a0a7c0011cbe18e40a7818108f5053e72f8c4d0a2231540a7418180023c4c2f98b170db61f945f383c51dcd05ae090800104ae05ac038847d16f200b400ac00101d600040578015190a32bc3038f36802b016400a8aca82ef32bc68c8f3681ab000457a902b15a102be00080d515bd01c60008071015e03ae54a8ee7195e2a42057c06500024c4402c87af18321cfc06a8ffb02de03ac4e88af122ee02bc2c540eb80b21ebc0de941d01d505be55d8ed31579035602c87af13062f5439f8ad9138a3774a0e8dd901a901960008afd22ea2b040328ade82d70164000941726221eb44c18bd500ae42841f487e708da3a147738169a0563cda02bce5f189a144402b415d88de04320a7c001044d052609d800102fa1ccc0c087cf054504e62f985b88267097c151412782fa1ccc14e41138002043e1828aae804b0094185826c81ff0fdc83540f38f5e262c610898317aa1cfc02280f303161f640c68191096103ce7fd80450e7a03cc136898917e207bc1fe82790fcd03ce3d7898b1842194417540e98dee092c0e340e18cde199c23586f5196e10a42cd40d78e7e377406ac5810bcd031e87585e6818b1f3c1f640bf8e660b6a04cc5450131024639f873d066209b2046c987163e2a02043c6511cb500fe3e7920a805b109423d401580021ebc4c18ba5012a2f54198898912da3a1456c8af5083641f439f808705cd00060008015005a000414b8014805b17c43b38034802b00040468105064e00fc046811f0192041400a800106d2086401680bf006a0464048812e817f1c245e482110d5e03a41179104812302444888247033102460ef813b0efa022c0d4833e811b0004019808d007e2a4454b80150cd200043be812113d60ddc0168a8d08ae1b8c14d81bd00ca262432788ed1b0a1a72046c36d000101c621283cd07b60f54032c1bd017d00fe0008015007e0924082403f802a0a2c0004015866a0164000401397662f5481c8070802317dc565400988c63792000c01500260004032801100120e4c04680a1052a09bc027809100f600fc062813b020a04bc10c81191b4201140a085fd121613ec4c9832302d10316724808fa04626041f4883b011d024637893310a72029c24483fb0121028603d811f079a2a445318ac7013317f467e408d8012000400a80130de201940908019007f00fc09d81050232047c0a0909d13321d1c4559099268900fe35b877d1c92260c4c0883b007e01be1e6909d1b82374a01fc1c3185a2f541e2815d1ae60b0c32481d9006d00666068b1d070636646d34009802a004c032877d007e06bc0b18009003100fe009801500020194008809900de06bc378877d011a1dac12886ad085600fc0c181cf19e900fe03d803f0f5e100c1d883cd07c20fb41db81e5130501be378806e813301940088001026614e4069848680e306cc547404d82d6035c15640198032060a01fc009151e2a442fe8d588033041407d8a3b0231005600980010de2004400c804d002a0fec038826f26620d7c3568441007d01c604c8d5702ed005600080110026006402686170de244d400a853112a602ac356404d8002355c00986f100ca0134037cc0d0eda05da026c08d090d00663788d570b6a2f2474a8505021a066c07481f12271004e008800100ca004c00c804d0de21974596809d18d609bc037811d06c101be04e826f023a09441af91ff01fe01c4037844b046a1ad204ecc0d00d71d1c18387e6809b197404b86f111e616a40f88113030a45643578053041e05247678f9b034e124434b40198de2) (q (ReplayFast.packedGroup 6 0xf5c23b85191cbe293c0d14019801600041d8843113461f7a009c00100460094014801b06da00fc36d86eb002600643d7803b13620d8a00cc00b22a200643a3909d0141004e0118029078a0db400940298016355c01280230002012c014803e80970094011836d00161adc00089d915be0214560402580b20094011836d0016000401f86db0dd6012c02085cd14f223cc04c8a588083454458e8d990081016601280230002006a012c00b1aae008c0008025007e173402bc06b22a100fe1e2836d0f5a2f9c4c1898d0c0630b440e873f05863c9c016d41d018d00961b6800b1aae000401285cd22a22c740208d99021d009600089d9049e0db40058d5700460f143d68be7183217cc2fb867b15ea0fa42ce8fdf050a03e42b94023818600b402b802306da002c00080250dd61ba401f91510e8e01640ca8305154101668d9802506da04f43d7873f060a16dc3f28c191372193c3e140578046002c0008d57005a00a607485cc8047008c36d80290dd6030c025c03f013a002a01fc001279900a6061802586da044a011c36d0f5a260c04580230e66030c5b3402386da0f1400087ad130630b41618c1917ce009456884230cf600a401182b307d22a14560826f14da0d7c06d81011845009600580011aae00b401285cc805b0db406183c500021eb44c18c19185a022c1618aaf0e6619ec0cc920c8053002c000802583320552011c0e10015006e9038ad08017002c000817d01921d343ef82d0802b049c0c1400b8016000400a801b08060bf41f283db07be11b41f086dd21722e8c3f2898903820fc45a48023089e0f3477881b123060ef406090b2804700041ef8ba307ca42e44c48b490c720fa436e86690afe00941f181150b520d940118598804b0f9400083df217226245a4896d130630b45d282fd17460fc40e086dd01b600a4016802507820b141a0402d8b66100426d8c1080533a8c15d87a30cc9009620180670ad62584690874280370054005800100360a2c204836d152226d41d18a9b1dce2a3c3d5873f1de2260c5ea873d0289006e00a802900361ebc014803f001619a44c08c190e7e00944e88acd15b61cf4179402593062f5439f898d103a26245a4896d185a30643a686dd17461f941e28c771b0a0b0c26e802d165e02443e185c3004900fe005866900022bf44ec8ad115be3bc43d79423190a260c4c68c190c2230b440e87c31b4236146ae82c5077205e46794029800226d41d18a9715363b9c54787ad0e7e2e8c1f8898313122f544b68b490e7a2cbc0c3401b802a002c00d8029011a260c4c4898d18322f544b6881d0e7e00fc4e88acd150219ec1e28f270e7a024418786eb0f7207bc27a8786807f260c5ea873f131a20744c48b4912da30b4334874d0dba2e8c1e28c770586137401687b9165e13d4012c53d1fa20092014c7af04ae006c00a800b13062f54616808b0e7e00a44e88acd15560f1439e8b2f054a082413f8a69064221ec10e81788053260c5ea873f131a20744c48b49185a095c33486dd17460f1463b82c309ba00b43dc8b2f0a7a00960148fcc80371ebc00083c5002a2b444ec8afd001619a44c18989131a2f54616883301162d2440e8b2f028231dc5578d851e4e0acc3078a6d007e05e428387e5058a21fc44a83b902a621d200ac00b0002005417e83db07be11b458f8ba30dba1f944c4840f0c722d2400d83cd0c92030a00dc59d0f9e164c226843c802b000400a8a9b152e1ccc54c8ba307de0e7a00ac557001619a41b6801500360f14012808d130626244c68bd5185a2d2440e873f18ee0b0c26e802d15b649041b182e2805b0f14793941d0e9a1b741c8804b09c60c3c28f402586da000457e89d915be502c0b387570fca192415a401b802a0db42ab800b0cd2000412b8b7926221eb44c18989131a30645ea8c2d169220741e28c771e4e0b0c2f984dd0cf60fa41f8801b004a1cfc016804b15b63fec1fe8a3310f20c4c7a6885880970e4427183130f460c84177853d143900b63a681ef09b229a40f1826c804b260c61683c5058626245a48afd15be018456087570a51006e04d92b2802b0db40058001049e167400d814f00d24c442a987ad2226260c0398bd509e2005200dc00b0b3a0db4000824f16f24c442a987ad2226260c0398bd509e2015c00ad0711f95002e000800b02fa03243a681fb0276084c08280ed023202b48bf860701f631dc3f387e513360fa431c896d21423b741c0830f0431002e0058015000203aa00ac001001646c401680af002a2bc40188af50d4a030a00ac0af000232bc31f920b0f9e479a005c01500b2000400587af130626244c5898d174a30b44b68c21103a26dc00d802507ca0f5c22983df08da0f846ec941d1fa207146ae849e804b095c02c80010f5e260c4c58c21136e24fc5ea8ba51a3a1b940128a9515362a3c7708d0321a61cfc3dc8ba2804b09bc02c87af131630844db89891692260c5ea80d50e7e1d345d18cff0e7a0fa41ae823705de1b143d18313283a15aa00dc05900021ebc4c58c21136e26244b68983185a2e9400d83e507ae0f6c22983df08da0f841f18dd9283a434c22d92b90dba07141dc819f10422004025401b80b200043d78983131630844db893f17aa2e9468e801b152a2a6c5478a5b0e7e1cf4a0e8292803701643d7898b184226dc4c48b491306) (ReplayFast.packedGroup 6 0x17f41638545165e2ed415c8067108a23e411c80de80d318c455740619892000202fc5fd0a8a326a02ec9d905c22b4202dc00106fe480472980f5045611cc860801b8af6110408640178d860002009c01307b6103c22d801b0026103c1d8801707c2408c1e685450efa0f6c201801d076e1b940ce8057131a20747cb80ff27321f7c1dc83fd0e8e008c1ea8d5b105a10342058309024609aa011c0010e0e14e4356929d0d5e1e6c21d822b06320bb408d8172802f006c00983b107b600043be880b076e1b94842819d079a26244a588ed07c63e5c07f939919ea233c31c84771aaa164c1ea844d002d007640580008037004c20783db20c6033a009c01b002600744e88aab15fa18ec3d7401d8002006c009801d076a0fbc5d189d900d637f401183a4803b26e455786dd17461cf439f83f10721006e009801b1556016c1da801d159a008e2fe8bea803b00044058d55006642143188adb0be6167452780068037004c011801d00361eba00ec00100260174551805f0bfa007202ec0010046004c405805d00361eb46aa812a80370fbc4c1898d00362f5440e8bf31f2e418c07f9399181e1374961405d802626e4556816d14ea26243728b490e761ce48ae8390804700043be80130e36202c02e805f0f5e0fbc1da8983131a006c5ea881d20722fcc4e0802280bf004c4dc8aa302da29d42fe8545130630643728be7174a0f1c1e48f9702a236141c883710796136c43180b502c10176000871b0efa004c6aa84610f5a26244c588ed18423e5c0a88d85071e2584030806b00ba017c3a0406180020dc44268d5510161df40df8a75154215fc4a58a5d008a28543a88aa9089a16745278593131e001c3b48d3302be444a009c01303323fdc906873302e900a600086db0dca1b7499d40199e6e46ca009c019002600a44e88aab24262b341da806115b61ebca118c171306263400d88b7103a021c0834061876a2744159819914d22bec675898d0036207446687e71e4e19da014c0290dca1b6c0cc8061000b0014000402980d2004c3d68983174a012c0cc802880b30dc48718d5c80531eb44c48b4913062f545d280190cd2004c02c80290eae26ec83191b305ca359c1314069803219a42bf819900b21b8c37280690166498c3ef4069800206645ff806194ea44bc3ef40598f5a26245a490e900521a7c4dd90630a7a194a014d20d155a2754014401980b6016402d801300321b6c372806900ee01c40304077800201e452c8a7914fe181c517407197fe0002034c001083229d400ecdc317d50066000819900b6004c874863900323f4c5c58edd022a202c8c9801d208900663d6898317aa262c6108989169226dc0358aad15463614597826280270004009851b2212073400c85570efa202c3d7898b184226dc4c6881d13062f54334803300d22aac9098a8123a6006c688854e80d31ebc4c58c21136e2624476806900d70fbc01440698cd229d452e8aa1154a36846c2804508ae019677887508027004c02d40618002118402dcaab2426080457840138002202c0098059a34e1d5c0cc921c802700044a5819900261b6c72340138f5a004c4c18989131626345ea88331692308440e90e9136e10443ab869f144626ec831853d0062461c0e082e508a20e3c04483b911f2227425c82050e7623347c5829880af0f841eb8e4b053d012e04a89c0809335540194041a716000201fcac715964b14657403382562af43778a8080270004223807d00262522014cba30f5a18c44c6801b103a418c011cc0f09ba21d200dc3ef1b7900662ce851b0aee15cc2958a4f04f646b40cb81991ade12fc0db40138b4e110a005c32b0003004c00081490026002c37b8c0d0e8e04fa000c001002604cc02b800a8027002c009801913d600cc59a801a8033004c0008a9b07ca26d400580190dd22a346ab8a8f00462a4409287af13061cfc5ea8b2f004b507417340238026002c0008a9b00321ba454686eb16ee29ca00cc7ad131a2074009801914e600943e78022804b004c0008a9b07ca47948d587b50fc6453a011c001002610e200cc0130032006e5488013001645443a3823c8033004c005915100821d1c8d54013802600041ef80290dd60edc00d836d00460f343d789811076113c0058025003100a6009801b07c20db40008023079a1ebc4c0883b13122fc44c18ba5089e0f7c201800b0d6e36847fd941d00320ef41b883fd1096220c4388025076e0c3c120802900b6011401f825d04d900fe3d789811b42263440e883b130630b41e0821b08263f3408481ea80530db4009801b00460f341f0800100320f7c1c98077018500968a8824b163a36642268ce88047004c00083df0016008c37586e9076e2ddc1ea40238026006c1f0800107be100c1b6800b0d6e1eb44c18989174a2fc4a0e801900820edc187802321d605442a283b907fa0ef4410888304820aec01283c104da356c2fd8c79009100961b680010f5a260c5d280230026006c1f0815107be507487583b90016006402083b7061e26245f886b7077a220c12082bb10da263440e898b127e104c07083d502ca03f2011c0130186006200dc36d0002004c1ef800b1aae0f5437487ad131225b400d83cd00020f7c00c80c32106031200dc57f0016355c1ea800107be093c00c87cf00820fb41db847119820c3c81a87870c72))) (q (q (ReplayFast.packedGroup 6 0x14602d8a7a8053000411182a8803f030c006401b800249cc8aa83ad2622024a00cc02900da2bf2009cd6b069500360068367002600641a380690036014403e801f010a02342e6806b010e42da035c06b00010236042801f001a00641a3801b00fa004c028806911e642dc04386eb07de0b3c9e440878a861eac21a898313022f5441d834e810b0064006837714e9007e0068019003601f4009805100d20204036874d003e42dc3d58cff086a260c3278bd50e7a214200fc019003d01461bb8a84803700040068019068e0d9c07a92011ca60b4c23983bf03420184881805300350066000801900a249749398405034a42f4038844b1af50146000800d00320d9c118925d17fe49cc58c80f700a203bc14383be803300048aa80010026020c118925d17fe033498886b3085602141388019234615148cd8543089e1ccc6ea408580261eac4c18ba5003215a420c84151c5e0bfa041c333000101fe6d485cc80db00a488c40138002004c006836725ea0d1c03686f101162f1c03f8053010619ac2ad835703e207b40dc807501ce10fc6a7408380021bc45e3876d23264d140ae835e80ff00043788bc70a7216fc04280a680db004c006836725ea055c378808b00f200041b386f10d5e022c1a393d30b7a11a4053807f04a619ac08881c906920c649a8814a80d738e417c91931b2204545f4806c80630edc1bd83e280270034018801d068e011c85b801700d20004006834706ce01ac36d8033178e4a749e9807501e207cc0dc8013021901ae0068347010204843be84350f5626244768ef106ee361453c806b05c229dc00087070a7216fc9e98199253a43a403a863906b502061bb8a8080fb0ddc53c4047808e0002035c6691b421c4a018c00d003a00c4034c377076d00c6006801d003e42dc018837700b729fc68c8a788063003402d83468037006c0a3401f800200341a3802b05f23f4c00f91931b2241b2012c7ab130626045d2883b00960b845668ac720ea2ad2009c7071b6d00360008025001a0f7c03483d50762004c35b9155076e00c42078d31061e1ba47d48c1301fe2f340448887131230645f88ccd026d00f61f487e7179a1d1c01e83d680d300c400980250762058c467808307ad00c6012800d07be06641f6840f1f450036009800d090e00040098031001a009437883b122aa103c03487e90fbe1d1c6a380870de2055c2128bdd1fe501a605080008063004c012840f0062408c1e68ff9090d00c601280130762355c1f086f101164f4c03a8199014e00c41e682af07ae02343ef81b700f900c6235855904b100960008013004a00c4056809d13062f5404a80810bfa45542e680690e7a0e5438d9039058e2e942a2805511a2025c03540958002004c0128031015a02744c6881d130622dc5ea915503320e5404a91490fae028c51583ef2792102c793840d229e276415b40af9ace026a056c013001a121c056408780021bc45e38d4f23da021a056c001004a00c400986f1178e003404591551a9e47b403c80878de2022c18e8e951a9e066c2aa808d032e01d421f848c80f3055c639853a8063000403c80ad010e009400991490062455439985cd00d217cc2fb81f5210a008423f40798e3600c60008025015a004c8aa85cd0f5a262c610898317aa021c01886c3136e01e43eb82c700d2109c04bc7ad131a207431d8a75283a0c3c7e78151018d01e60008025015a004c8aa85cd0f5a262c61080310d8626dc4c0898317aa021c35b87d90be600841a1863b012d00c60008025015a004c8aa85cd0f5a262c49f898317aa021c03c8031075a1f5c7298069246218f40814031931a20744c18bd516fe2bd4018914e815b004c043800d090d021e0008199015a009400991550b9a1eb44c18bd5072a02bc0008013015a066401291550b9a1eb44c18bd5072a17cc3eb914919ea4dbc4c6881d131630848848021137e26dc23f80870c9e02cc39980f3150502ce04a8b03150a1cec0ba8808815f1f5c8a4820b231d02b60008013004a0286378808b001a3be403a80f70b4215ec2208bb102e2032c287819725ce26bc0ea92fa813b000410187ac8137150c1734097804a17343d6898b184226dc5578aa114ea29740798aa4812b1cf439c8b02812309f4563400d8de2022c50b82ab001902064e08094804300042ce91531fbe00842b94079926629fa008c5fd002101b60008fd31716094403680e723fd00960098d5700f2020404b87af13062f541ca80910026355c03c80970f5e02044c18bd5174a012c1ca80a30c22009467a86390be61bd404d83e7032d026e00086ad0d5e111421d8233045605c403a40818026355c0cc809700f60244705842b010102668aa8000812f038400940258026355c03c8aaf15462a948c6873f00490256551863b15a1022e94e800081031ebc4c18ba517aa15843ec83b5154501e600080790a72004c37d84850102355c045804f0f5e260c5d280d3253a4f4c24480a708d201d426280970632023403d80911a9e1e6c21587470ac246ca048c5fd0541023618e85550419022e000801300f214e437d85bf06fe029c998808583e204440a5848f01cd0206000824b06fa16f203cc00102ae004c37d807922aa353c94e92bb0926469c03ec747268901e60ab80130df611ac58e8e7503f101de0ad85ff076620da035c00b2072) (ReplayFast.packedGroup 6 0x1cfc01640138f5a2cfc4c18bd5165e26245a482628007000c3be800d01861eb44c18bd5174a17f42a2903900aa0b1c5978f4f09b6004c43a40038f5a26245a48983106600040068011005200cc56689c1158e4b148cc8acf000636144dd8a231de200fc6d0909d23061c1c0708237089a14e41c7804f14f212ac47c81d3087612e4058829100860852019c01d005200443be87ad131630844c0883b13122d240008057006619a46aa8061136e0e340a8804b15022bec56d8abd167e038c0228066809726245a48d85022e012c03140338002072c019803d2789015e00e802900221df43d689891692000402b86691aaa01840328a8115f62b6c55e8b3f1b420114033875d0c9e1f92033c0010f5a262c61089b713122fc44c18bd501120dc41dc8887108a09040338dbd1199019e20084070fb204d40c8800a80cb00343d689891692260c41983931b0a045c0318db90d3e26ec51190630eae14f411d83f30b1a023444b88f50e76116414c84b880c726244768abf15ba011422b81bd00c901865348a6b14c6461452f40578f5a263440e8c1900c2015c57d8af122ee0b2c59f87391bb207a46bf8d5d1465015e3d680610002262c61089b7001a263440e893f13122d244c1883317aa30641c98d8500ae2b6457993c51b423bc434f89bb230602241c7873b113a23e48fd4061800229a45358a632442299a02ec59d01aa1de202cc07300a6028a02bcd8521a607a46ec82be805300443d6800d00522b344e08acf01860e3402540298002003406180571aaa1674014405780021eb44c58c21136e01463d68001071a00cc01e8af315e2012e4c48b491b0a098a01ec5f71b2900ce5348a6b1c96299a014ca4f01aa001c3bc862300a602fc84d80e88037151406c401385d209aa000c01300020f7c00d80290dd602641db401b804a000400f801b079a023c031401b80020034009801f004a0f7c0598e3902160fa45d183db1d8200f2008c7cf0019000600886db0002004c006809900fe027a008c01f0036014403d800d000200443998013024202643e7847f159e2a0c32485fd06ee2ed43f48b8721d60fcc1f880a48023007c028801080030004014c013007500060288033001a027c266800100221ccc39f8011003600a485b86a5010100a602b85fd003601ec3d78be713062e94468804b0051015e008801b158e1a9456640118026048402e4001801a027c019801b0022004c290824f00b216fc2228533000213ac34984c10b06036c1d040338036004c0068083006601c406086b3019a10ac3d5898313121f3c5d28b4909ee25142b24051802e004201dd31100e20062016c1510059006e02380118036004c02b806100ce014400883eb0dd600ec68c8ad08023015c00f8011001a006c034801300ce00943d580931306262c1d68ba5127e01e40f381cb019a0fa43a387e3206e43c41ec91a480d30fec0654067804a00340598e39022a042c7608c9c80c3026400d40578036004c00680dd075a02b406f805700c211242e6806d0189015e06e83a9016900a60908bb5031e019c13f88f9108608e4034401b80ae03ac0098121003600643d5898b127e00a400f805d03961e044f9402981d6004c02b801b00321eac8d88983174a012c5ea805115ea2b2c56c837707e21cfc057401b80ae004c00680cf013e00cc038801b08461ccc3598817087e00a406d40578106003406e805700260184072804081d7004c00680251c720fa43e78ff680033cec00040e99292000204fc09f0001039e348800081c3128c00040df9296000206ece530001036e073800081af3f4c00040d5931e0002005c00b275d033e92e800081974c4c00040c7a3c60002062c2b1000103061c48000817f47dc00040bba45a000205ad125000102ce5c58000815b405c00040a3a1760002050cbc7000102760058328813703dc0004097868a0002042c00b043d01f61a8800080f30d3400040698016037a02dc3d10001015e1e9800080a708cc000404384560002019c231000100ae1be8000804b0dfc0004013801a00cc02d801f0026007403480850582000400983db001a00741db8033004a06744c0883b13062e9404283e1003e15142d4805300fa00ac0668e831e7500ce009801d00d20edc3be801f00660f6c378808b010a01e2019c00107ae1b9402b806100860f541e687b319a641ea009c085001a0074009803300b600740428013012b1b6c045807880270034009809500b7000437886af00b6066a04ac00100261bc494e8085003a01e2012c0010b5203d481681d7089218da009c0010026007c042800d003a1df4090837f0d86009412a93f31c71004e00f80850002003400e877d0242004c0128e53075a06d4036c5f30125004e000837f00860954008801280b301b43d58983174a012c4c6881d130220ec5ea8669024200343e780590fce0e648978b2f06ee344404b8adb012a150c58a40978ec6026c93240598f56260c5d2804b13122d245ea898107e6025406e837700b1025656d8acd15f6150c471837280b30fcc1f887ab13062e94025898d103a26245a48bd51302000c5978059011b2adc9328add0fca17043dd4003956a2b1c93091990005021e53c86e51599016688a805901350216006800127a6027a03ec00106fe0534080811520a20f32036c0010a36442202dc3fb2625)) (q (ReplayFast.packedGroup 5 0x260c5d28011001e004c6a780ab085606b47a780908027000400c83470f5e262c61089b713062f545d2800b0c06004a008c0110032025400140118012002c006802d00061b6c04593d3014e11a4056807507f60132005c001001a002400180191aae173477c80ad0db6002c03c83670f5e262c61089b71302030c00880328013000c006800907b61b7437286e307be0edc07083d48013002401d80028013002400180010efa00641a38087003e15142fe80110f5e2ed45f58983004e0f245d28bd50025006600186db0009002e04d80408013000c36d800500920062001c00b0002000c1f1800907c2100c0068099076e00c43d88989130225b441d802907be5074187801107da11c47d18cc11fa21cdc2d985c304da006c061402980020f8c1f0800d005a030c6cb83d700de003e378808b085e0fec08e810b0cba02841b28c6b091a255404b82ac8017000c1ed800907c200041f18ceb1b0a26245a48983001a0e4c00883ed083e1a7c4dd8a2320c614f41f98089071e0ef444388e5003e151484e8977040e0274094800f01a202f4611845c8013000c0048d5707aa00041f1800d0132030c00883b700620fb402287b313122fc459f828310ee002c1ef845f0e6e336c0fe80848017000c004801107da000404c80310f6600340618b3f050620fc4c58c2113122fc46ab83d507c60edc02285570de23be404580ad00ea05fc04d800b00fa114c10b805d04e60f342039022801300bc127800307be0f6c006801107da007c014802b006e0004006805d0b3a016c029807d0012039407c86ac8013017402d805300fa1674527805900e63a8426386cd00120d4a015c02b018e017401bc6a5079900be00f800100060f8c1bc83db00220fb420f869f005235541ea87b30bca26241e68b490d7e00bc3f240298006392c1eb400380060004014801107ba1ccc1bc8a6c8053000400e83468007004400f80290006007c00880010f5a262c61089b713062f545d2877d071a004e01b8013159d000e00f801100021eb44c58c21000626dc4c0803300530e3400087ad131630844db8029006e2c0a019c6f101163be403a817f0efa1adc019803785d22332019c00114d600dc01e8add00ba2bca014c0010f5a262c61089b7005100b604c86f10ece034c35683850da1004e2fe903903763d3a001c00300260044879800d24160b22009c0030066004412d802d0e662764009402d8f5a260c5ea8b2f0022003458189d50e7e00b40614033800600446f680030022096c1ce8639006600443d6898b18420004006859d136e0144061403380221eb44c48b49001a164c2268a2301862c0c4ea8029871a) (ReplayFast.packedGroup 4 0x121f3c0018001001e060c008821900260fbc1da8199000a0464718899f103a408c006811f000e03ea002c00300160004002800f0026060c00a824f07de0ed40cc8011043204bc376801701f601141ba800d1192223466d9023046e047c02e80210b3a154c073857109be293c0bd80bb07e90056000800f033209340a140138002060c000815903f5004604c800f800a000c00080150016000471780c8801b38ec005c005000205f2002c001006a0a3c00240078002009406b822900d5001600080350f9e00040018005001603240c18007023215142fe82f107de00245f98cf50e8e1d843b1801d015226644cf864d0c920ff410c8907111a207408f8047004603ec0978375008a01dc41e86e7016d001e00081830fbe00040c1800b07de04b4000836f0e8e060c005800d00ba014c58c86b300e616746aa800b149e001c2b8807d059a02e4398850d0b25003600085508017000419e4009800200d2002c00103bd000e09d800180061b6c005800107be1bac00283b68003000400583e306f2002400687af130220ec014400d801600240018d57003a0f5437783b68017000c36d80010032002c1a387af13062e9402f801e8017003400580190072000a006c0030db60024045877d0016000400c86b7001a00b406183470f5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h63 h64 h91 h114 h122 h123 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3959,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1589 32),Z2337⟩,⟨⟨(R u7 Z294 7),Z3500,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,Z4042,Z989,Z989⟩,Z1802,Z2467⟩,⟨⟨Z474,Z3701,Z474,Z474⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),Z2183,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z871 u50 50),Z3979,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1661,Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3739,Z527,Z527⟩,(R u57 Z1225 57),Z2022,(R u54 Z2704 54)⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),Z2252,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u27 27),Z3999,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u114 Z1727 114),Z2389⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4109,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,(R Z1295 u58 58),Z2063,(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),Z2268,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z4021,Z963,Z963⟩,Z1772,Z2421⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u32 Z749 32),Z3935,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1529 u96 96),(R Z2302 u61 61),(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3963,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1601 32),Z2342⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3508,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,(R Z1821 u44 44),Z2475⟩,⟨⟨(R Z495 u27 27),Z3712,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u32 Z1174 32),Z4162,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1994 71),(R u114 Z2686 114)⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2194 u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z878 114),Z3983,(R u114 Z878 114),(R u114 Z878 114)⟩,(R (R Z1687 u105 105) u113 113),Z2369⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,Z1847,(R Z2511 u50 50)⟩,⟨⟨Z539,Z3745,Z539,Z539⟩,(R Z1237 u27 27),Z2033,Z2712⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u125 Z1458 125),Z2256,Z3052⟩⟩,⟨⟨⟨Z163,Z3424,Z163,Z163⟩,⟨Z931,Z4005,Z931,Z931⟩,(R u114 Z1736 114),(R u63 Z2394 63)⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1903 u69 69),Z2626⟩,⟨⟨Z575,Z3773,Z575,Z575⟩,Z1312,(R u57 Z2074 57),Z2807⟩,⟨⟨(R u71 Z720 71),Z3921,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2272,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3458,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z4026,Z972,Z972⟩,Z1778,Z2435⟩,⟨⟨Z451,Z3653,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1949 70),Z2664⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,(R u32 Z1386 32),(R (R Z2143 u44 44) u58 58),Z2835⟩,⟨⟨(R u32 Z758 32),Z3943,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1534,(R u125 Z2316 125),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1612 32) u64 64),Z2348⟩,⟨⟨(R u71 Z308 71),Z3514,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4053,Z1004,Z1004⟩,(R Z1825 u44 44),Z2480⟩,⟨⟨(R u91 Z506 91),Z3718,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1186,(R u71 Z2002 71),Z2690⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1427 u96 96),Z2214,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u114 Z886 114),Z3991,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1704,Z2377⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨(R Z1055 u69 69),Z4087,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1851,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3754,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1277,Z2045,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),Z2260,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z189,Z3432,Z189,Z189⟩,⟨(R u91 Z939 91),Z4009,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1749,(R u63 Z2401 63)⟩,⟨⟨Z425,Z3620,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),Z2813⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2276,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z4030,Z976,Z976⟩,Z1786,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z459,Z3660,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4141,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1965 7),(R u114 Z2674 114)⟩,⟨⟨Z613,Z3831,Z613,Z613⟩,Z1390,Z2161,Z2844⟩,⟨⟨Z772,Z3947,Z772,Z772⟩,(R u63 (R u32 Z1543 32) 63),(R Z2324 u105 105),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3973,Z847,Z847⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4058,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1829,Z2485⟩,⟨⟨Z513,Z3724,Z513,Z513⟩,(R Z1210 u96 96),Z2011,Z2698⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R Z2221 u123 123),(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z3995,Z899,Z899⟩,Z1721,Z2382⟩,⟨⟨(R u1 Z377 1),Z3593,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),Z2595⟩,⟨⟨Z556,Z3759,Z556,Z556⟩,(R Z1291 u58 58),Z2054,(R u54 Z2761 54)⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2264,Z3097⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3437,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4015,Z952,Z952⟩,Z1760,Z2412⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4124,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z587,Z3806,Z587,Z587⟩,(R u91 Z1356 91),Z2122,Z2818⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1517,Z2291,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3489,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4037,Z980,Z980⟩,Z1796,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),(R (R Z2167 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨⟨(R Z790 u96 96),Z3955,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u91 Z1571 91),Z2333,(R (R Z3312 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3960,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1590 32),Z2339⟩,⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4043,Z992,Z992⟩,Z1803,Z2469⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨(R u32 Z1168 32),Z4158,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),Z2188,(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z873,Z3980,Z873,Z873⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z4079,Z1037,Z1037⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3741,Z528,Z528⟩,(R u57 Z1226 57),Z2023,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1452 u61 61),Z2253,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4000,Z925,Z925⟩,Z1730,(R u63 Z2390 63)⟩,⟨⟨Z391,Z3613,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4110,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z569,Z3764,Z569,Z569⟩,Z1306,(R u57 Z2067 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z709,Z3918,Z709,Z709⟩,(R u32 Z1493 32),Z2269,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z4022,Z964,Z964⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨Z446,Z3647,Z446,Z446⟩,⟨(R u7 Z1126 7),Z4130,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2140 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u32 Z751 32),Z3936,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1530 u96 96),(R u125 Z2305 125),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3964,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1609 32) u64 64),Z2343⟩,⟨⟨(R u71 Z301 71),Z3509,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1822,Z2477⟩,⟨⟨(R Z500 u27 27),Z3713,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1176,Z4163,Z1176,Z1176⟩,(R u71 Z1997 71),(R u114 Z2687 114)⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R Z2195 u44 44) u59 59),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u114 Z880 114),Z3984,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1693,Z2371⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,(R u114 Z2583 114)⟩,⟨⟨Z548,Z3746,Z548,Z548⟩,Z1269,Z2034,Z2713⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,(R Z1475 u89 89),Z2257,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3425,Z164,Z164⟩,⟨(R u91 Z933 91),Z4006,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1741,(R u63 Z2396 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3617,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4115,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1904 u69 69),Z2627⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z721 71),Z3922,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2273,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3467,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z4027,Z973,Z973⟩,Z1780,Z2437⟩,⟨⟨Z453,Z3654,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4136,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1952 u118 118),Z2665⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,(R u32 Z1387 32),Z2154,Z2836⟩,⟨⟨Z761,Z3944,Z761,Z761⟩,(R u32 Z1536 32),Z2317,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1613 32) u64 64),Z2351⟩,⟨⟨(R u71 Z309 71),Z3515,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4054,Z1013,Z1013⟩,Z1826,Z2482⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,Z1193,(R u71 Z2003 71),Z2691⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R (R Z2217 u105 105) u123 123),Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u114 Z889 114),Z3992,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1716 u50 50),Z2379⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1860,(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3756,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1281,Z2048,(R u54 Z2755 54)⟩,⟨⟨(R u7 Z694 7),Z3906,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1484 32),Z2261,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3433,Z190,Z190⟩,⟨(R u91 Z942 91),Z4010,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1751,Z2404⟩,⟨⟨Z428,Z3627,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2280,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3475,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z4032,Z977,Z977⟩,Z1789,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4142,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1967 7),(R u114 Z2675 114)⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,Z1391,(R (R Z2164 u105 105) u122 122),Z2845⟩,⟨⟨Z778,Z3948,Z778,Z778⟩,(R u63 (R u32 Z1544 32) 63),Z2329,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3974,Z856,Z856⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4059,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1832,Z2486⟩,⟨⟨(R u91 Z516 91),Z3733,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1213 u96 96),Z2016,Z2700⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1442,(R (R Z2222 u105 105) u123 123),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3996,Z902,Z902⟩,(R u114 Z1722 114),Z2383⟩,⟨⟨(R u1 Z379 1),Z3595,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4105,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1875 u5 5),Z2606⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,(R Z1292 u58 58),Z2059,(R u54 Z2762 54)⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2265,Z3098⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3439,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z4016,Z954,Z954⟩,Z1763,Z2413⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u54 (R u6 Z1924 6) 54),Z2647⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,(R u91 Z1365 91),Z2124,Z2819⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1525,(R Z2297 u61 61),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3491,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4038,Z981,Z981⟩,Z1798,Z2462⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R Z2858 u127 127)⟩,⟨⟨Z792,Z3956,Z792,Z792⟩,(R u91 Z1572 91),Z2334,(R (R Z3313 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1593 32),Z2340⟩,⟨⟨(R u7 Z296 7),Z3503,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z4044,Z993,Z993⟩,Z1811,Z2472⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,(R u71 Z1991 71),(R u114 Z2684 114)⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1410 91),(R (R Z2191 u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z875 114),Z3981,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3557,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1841,(R u57 Z2505 57)⟩,⟨⟨Z533,Z3742,Z533,Z533⟩,(R u57 Z1234 57),Z2025,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2254,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨(R u91 Z926 91),Z4003,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u114 Z1731 114),(R u63 Z2392 63)⟩,⟨⟨(R u65 Z396 65),Z3614,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4111,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z572,Z3769,Z572,Z572⟩,Z1307,(R u57 Z2070 57),(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),Z2270,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3452,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z967,Z4023,Z967,Z967⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4132,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨(R Z605 u5 5),Z3824,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2829⟩,⟨⟨Z752,Z3940,Z752,Z752⟩,(R Z1531 u96 96),(R u125 Z2310 125),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3967,Z814,Z814⟩,(R (R u32 Z1610 32) u64 64),Z2345⟩,⟨⟨(R u71 Z302 71),Z3510,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4051,Z1002,Z1002⟩,(R Z1823 u44 44),Z2478⟩,⟨⟨(R u91 Z503 91),Z3715,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1178 32),Z4165,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1999 71),(R u114 Z2688 114)⟩,⟨⟨(R u6 Z648 6),Z3864,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,(R Z2196 u59 59),Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3987,Z882,Z882⟩,Z1695,Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z549 u44 44),Z3749,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1274,Z2035,Z2719⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1481,Z2258,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3427,Z187,Z187⟩,⟨(R u91 Z935 91),Z4007,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,(R u63 Z2398 63)⟩,⟨⟨Z421,Z3618,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1905,Z2630⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2078 57),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2274,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z974,Z4028,Z974,Z974⟩,Z1783,Z2439⟩,⟨⟨Z454,Z3656,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2666⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,(R u32 Z1388 32),Z2156,Z2838⟩,⟨⟨Z766,Z3945,Z766,Z766⟩,(R u32 Z1537 32),(R u125 Z2318 125),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3971,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1640,Z2356⟩,⟨⟨(R u71 Z310 71),Z3517,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4055,Z1019,Z1019⟩,Z1827,Z2483⟩,⟨⟨(R u91 Z510 91),Z3721,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1196,(R u71 Z2004 71),Z2692⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,Z1431,(R (R Z2219 u105 105) u123 123),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3993,Z892,Z892⟩,(R Z1718 u50 50),Z2380⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4102,Z1057,Z1057⟩,Z1866,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3757,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1286,Z2049,(R u54 Z2756 54)⟩,⟨⟨(R u7 Z695 7),Z3907,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),Z2262,Z3095⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z4011,Z947,Z947⟩,Z1752,Z2409⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R Z1105 u118 118),Z4121,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z584,Z3792,Z584,Z584⟩,(R u91 Z1353 91),Z2086,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2283,Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3483,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4034,Z978,Z978⟩,Z1794,(R Z2459 u64 64)⟩,⟨⟨Z463,Z3663,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1968 7),(R u114 Z2676 114)⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,(R u32 Z1392 32),(R Z2165 u105 105),(R Z2853 u127 127)⟩,⟨⟨(R Z786 u96 96),Z3951,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u63 Z1549 63),Z2330,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u50 50),Z3975,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4060,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1834,Z2487⟩,⟨⟨(R u91 Z519 91),Z3735,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1214 u96 96),Z2017,(R u54 Z2701 54)⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1445,Z2250,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3410,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3997,Z905,Z905⟩,Z1724,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,Z2613⟩,⟨⟨Z558,Z3761,Z558,Z558⟩,(R Z1293 u58 58),Z2060,(R u54 Z2767 54)⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2266,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3441,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z4018,Z957,Z957⟩,Z1768,Z2415⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u54 (R u6 Z1925 6) 54),Z2652⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2126,(R u63 Z2820 63)⟩,⟨⟨(R u32 Z745 32),Z3933,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1526,(R Z2299 u61 61),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3495,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z4039,Z986,Z986⟩,Z1799,Z2463⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1403 91),(R Z2169 u122 122),Z2859⟩,⟨⟨(R u1 Z795 1),Z3957,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1584 u96 96) u127 127),Z2335,(R (R Z3314 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1595 32),Z2341⟩,⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4045,Z998,Z998⟩,(R Z1820 u44 44),Z2473⟩,⟨⟨Z487,Z3710,Z487,Z487⟩,⟨(R u32 Z1172 32),Z4160,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1993 71),(R u114 Z2685 114)⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),(R (R Z2193 u44 44) u59 59),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3982,Z876,Z876⟩,(R u65 Z1679 65),Z2368⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3560,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1846,(R u57 Z2506 57)⟩,⟨⟨Z538,Z3743,Z538,Z538⟩,(R u57 Z1235 57),Z2028,(R u54 Z2710 54)⟩,⟨⟨(R u70 Z677 70),Z3899,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u61 61),Z2255,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z162,Z3422,Z162,Z162⟩,⟨(R u91 Z929 91),Z4004,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u114 Z1733 114),Z2393⟩,⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4113,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z574,Z3771,Z574,Z574⟩,Z1309,(R u57 Z2072 57),Z2806⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),Z2271,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3456,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z970,Z4024,Z970,Z970⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨Z450,Z3652,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2657⟩,⟨⟨(R Z606 u5 5),Z3825,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1375,(R Z2142 u58 58),Z2833⟩,⟨⟨(R u32 Z755 32),Z3942,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1533 u96 96),(R u125 Z2312 125),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),Z2346⟩,⟨⟨(R u71 Z303 71),Z3512,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4052,Z1003,Z1003⟩,(R Z1824 u44 44),Z2479⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,(R u32 Z1181 32),(R u71 Z2000 71),(R u114 Z2689 114)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2205,Z2894⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u114 Z884 114),Z3988,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1698,Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1850,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3753,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1275,Z2042,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3430,Z188,Z188⟩,⟨Z937,Z4008,Z937,Z937⟩,Z1748,(R u63 Z2399 63)⟩,⟨⟨Z424,Z3619,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2080 57),Z2812⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2275,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z4029,Z975,Z975⟩,Z1784,Z2444⟩,⟨⟨Z457,Z3658,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4138,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1962 7),Z2667⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,Z1389,Z2158,Z2839⟩,⟨⟨Z769,Z3946,Z769,Z769⟩,(R u63 (R u32 Z1538 32) 63),(R u125 Z2322 125),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3972,Z845,Z845⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4057,Z1022,Z1022⟩,Z1828,Z2484⟩,⟨⟨(R u91 Z512 91),Z3722,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1202,Z2005,Z2693⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1436,(R (R Z2220 u105 105) u123 123),(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3994,Z898,Z898⟩,Z1720,Z2381⟩,⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1869,Z2594⟩,⟨⟨Z554,Z3758,Z554,Z554⟩,Z1290,Z2051,(R u54 Z2757 54)⟩,⟨⟨(R u7 Z697 7),Z3908,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2263,Z3096⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3436,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4012,Z951,Z951⟩,Z1754,Z2410⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,(R u54 (R u6 Z1921 6) 54),(R Z2645 u123 123)⟩,⟨⟨Z586,Z3803,Z586,Z586⟩,(R u91 Z1354 91),Z2117,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2289,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4036,Z979,Z979⟩,Z1795,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1971 7),(R u114 Z2677 114)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1393 32),(R (R Z2166 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R Z789 u96 96),Z3952,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u63 Z1550 63),Z2332,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z870 u50 50),Z3976,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨Z1031,Z4061,Z1031,Z1031⟩,Z1836,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3737,Z522,Z522⟩,(R u57 Z1223 57),Z2019,(R u54 Z2703 54)⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),Z2251,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z3998,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u114 Z1725 114),(R u63 Z2388 63)⟩,⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,(R Z2615 u59 59)⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,(R Z1294 u58 58),Z2061,(R u54 Z2768 54)⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2267,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3443,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z4020,Z958,Z958⟩,Z1769,Z2419⟩,⟨⟨Z442,Z3644,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),Z2653⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2135,(R u63 Z2821 63)⟩,⟨⟨Z746,Z3934,Z746,Z746⟩,(R Z1528 u96 96),(R Z2301 u61 61),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3498,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z988,Z4040,Z988,Z988⟩,Z1800,Z2464⟩,⟨⟨Z473,Z3696,Z473,Z473⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R u91 Z1404 91),Z2170,(R u54 Z2860 54)⟩,⟨⟨(R u1 Z798 1),Z3958,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1588 32),Z2336,(R (R Z3315 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
