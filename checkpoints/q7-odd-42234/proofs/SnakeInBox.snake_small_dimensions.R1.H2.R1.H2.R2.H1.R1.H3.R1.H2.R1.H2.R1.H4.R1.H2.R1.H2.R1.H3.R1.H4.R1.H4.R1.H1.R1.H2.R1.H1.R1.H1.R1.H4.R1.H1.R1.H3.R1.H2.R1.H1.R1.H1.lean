import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2455912 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8121032761) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 139103053717661)) (node (node (lf 1695889) (lf 3293443) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151012419) (lf 15369789603)) (node (node (lf 10671546515) (lf 3522861) (lf 10671546515) (lf 10671546515)) (node (lf 11215841098488869093392) (lf 15033172022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 14832345237) (lf 3211615) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 8120967253) (lf 9298226494919463764140))) (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 15101321435)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 15638077637) (lf 13134568226422340206628)) (node (node (lf 101715094446217) (lf 3424567) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 59930565173323)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 12765570287955625001034) (lf 16040911055))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 1187975) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 9371954918371161129118)) (node (node (lf 12013756563) (lf 3162395) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 125354526933016) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 61029942616163)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 126458870415456) (lf 103916265447589) (lf 103916265447589)) (lf 1843409) (lf 1071986469458690250)) (node (node (lf 87046200935750735069642768) (lf 3359091) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221098) (lf 53332555817037) (lf 16040927441))) (node (node (node (lf 1286277) (lf 17249067261) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 15033491552) (lf 92919941079177) (lf 92919941079177)) (lf 55530505150531) (lf 9445746397716005126304)) (node (node (lf 117110136283283) (lf 3195173) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 9076870068535266164902)) (node (node (lf 6241361947) (lf 3162451) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 139653681234026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 51132995510293) (lf 15906726117)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 8389107765) (lf 105181121531399715324264476) (lf 1153051262549885104)))) (node (node (node (node (lf 548883) (lf 141303956185273) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 10201636888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 9298167940976811278492)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1187894) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 15772442819)) (node (node (lf 1677910037) (lf 3260721) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 16643981366) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465227) (lf 15638241449)) (node (node (lf 2214846491) (lf 3408225) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 189122443116568) (lf 61030076833839))) (node (node (node (lf 303109) (lf 141304224522429) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 139650796044462) (lf 15101321423)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 114362498449544) (lf 128108474425541)) (node (node (lf 828746454143238280) (lf 3391803) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824083) (lf 128657088397396) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 140203773485287))) (node (node (node (lf 11342651529) (lf 141304358887647) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 6510338081)) (node (node (lf 46732801122323) (lf 3522845) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 138548666662936) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 139653010145376) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 1008894837821505680) (lf 3539315) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 855786745484361882) (lf 68725718605909) (lf 17248919785))) (node (node (node (lf 1679517) (lf 17249067233) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 15436144742) (lf 101716168319113) (lf 101716168319113)) (lf 13758931139) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3227943) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 120960574849172) (lf 139104127639781)) (node (node (lf 12013838499) (lf 3506557) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 123709890977949) (lf 203416228479026)))) (node (node (node (node (lf 1335429) (lf 136905708339384) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 12080685108) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 53332690034767)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 59930430972003)) (node (node (lf 3825410069) (lf 3227955) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 2040041)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 52233044189259) (lf 69826438291503))) (node (node (node (lf 1351813) (lf 140754468700348) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196232862) (lf 140202833862815)) (node (node (lf 3422773267) (lf 3195157) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 127557309071496) (lf 128108474179749)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 53331750412365) (lf 131407546245323)) (node (node (lf 14966841503) (lf 3195245) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 122610245001371) (lf 140203773485231))) (node (node (node (lf 630801) (lf 140204310388927) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 1105974) (lf 31339370061861) (lf 31339370061861)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241820755) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 53332555767885) (lf 17248886993))) (node (node (node (lf 385041) (lf 17249018081) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 16644104312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 15638257893)) (node (node (lf 10805813403) (lf 3277145) (lf 10805813403) (lf 10805813403)) (lf 8120639543) (lf 14966907031) (lf 139104127639725)) (node (node (lf 12013887651) (lf 3408255) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 139103053766861) (lf 16510632114)))) (node (node (node (node (lf 1597575) (lf 208915598770268) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 12483338298) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 69825498701855)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15637995717) (lf 59930430971973)) (node (node (lf 101715631349911) (lf 3473717) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405331) (lf 128655343566906) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 1925227)) (node (node (lf 6375596055) (lf 3359079) (lf 6375596055) (lf 6375596055)) (lf 136351858458776) (lf 51133398212635) (lf 17114718443))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 16912523388) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 1044961022799544484)) (node (node (lf 50031738707987) (lf 3522881) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15101206735) (lf 131407411962059)) (node (node (lf 6509830175) (lf 3285391) (lf 6509830175) (lf 6509830175)) (lf 105015911276699) (lf 120960977551514) (lf 16040960233))) (node (node (node (lf 9887797121271134814212) (lf 1153061708850118846) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 14228185172) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235342531) (lf 141302345474209)) (node (node (lf 99516071190675) (lf 3359011) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 125355600674856) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 9076870068535266394310)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 138553901154406) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 46734814781461) (lf 68726792429613)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 68725987057693) (lf 1153052362330144944))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 17046757502) (lf 58827831877675) (lf 58827831877675)) (lf 15369674949) (lf 7181459491)) (node (node (lf 10256632915856673923078) (lf 3244331) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 16712016103)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (lf 3825639465) (lf 16510599318) (lf 16980484301)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 123709890928797) (lf 17114783975))))) (node (node (node (node (node (lf 286727) (lf 206716307046456) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 9298167940976811344076)) (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1468216364241534982) (lf 15772475619)) (node (node (lf 711652314142883974) (lf 3178801) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 15301640246) (lf 11879702701) (lf 11879702701)) (lf 15906611405) (lf 15638257833)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 6510256153) (lf 1957999))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866543) (lf 123710025195727)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 14027366537) (lf 13134550210374361710628)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 59930565173291)) (node (node (lf 12819112095) (lf 3178857) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 16040911023))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 10200743943) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 1843297)) (node (node (lf 801725406134829203) (lf 3195163) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 126454038577176) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 57731273482279)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 6107603027) (lf 1071986469458690218)) (node (node (lf 123705863954585) (lf 3391859) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221082) (lf 68725987057755) (lf 16040927409))) (node (node (node (lf 1417349) (lf 141304359002337) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 15301640199) (lf 101716705222823) (lf 101716705222823)) (lf 55531042021443) (lf 1153045214564843680)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 9076870067985174806694)) (node (node (lf 2214830101) (lf 3227987) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 12544200348022960848916) (lf 16980484331)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107757) (lf 123709890978005) (lf 811091)))) (node (node (node (node (lf 548899) (lf 140754200477928) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 11274616837) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 9298154428528259072156)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 1695943) (lf 15772442787)) (node (node (lf 2214797335) (lf 3309873) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 16912449590) (lf 1466419) (lf 1466419)) (lf 6376005711) (lf 16712016101)) (node (node (lf 2214846487) (lf 3490145) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 189124053729304) (lf 69826438324303))) (node (node (node (lf 565253) (lf 139104127525053) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 139650796044446) (lf 17114603743)) (node (node (lf 5570207763) (lf 3490067) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 1044949476048404616) (lf 130307497681093)) (node (node (lf 828750302635278472) (lf 3440955) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 837768498751226002) (lf 136353669906516) (lf 837768498751226002) (lf 837768498751226002)) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 122610379350219) (lf 131407411994831))) (node (node (node (lf 6198790635083801870468) (lf 141304358887615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 6510321697)) (node (node (lf 29139004497941) (lf 3359007) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 120407194820755) (lf 3342663) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 126459138850916) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107586579) (lf 1941613)) (node (node (lf 1008894837821472912) (lf 3252619) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1548349) (lf 51133398294557) (lf 15906709713))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 15704342535) (lf 128105521160357) (lf 128105521160357)) (lf 14295802051) (lf 7181475939)) (node (node (lf 6641530511650192507012) (lf 3309863) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 14765695124) (lf 130307900350669)) (node (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 121510733455565) (lf 2023651)))) (node (node (node (node (lf 1597573) (lf 140754200363192) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 442373) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 69825498701915)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 14630469649) (lf 129205167055019) (lf 129205167055019)) (lf 15503777987) (lf 57731139264549)) (node (node (lf 84626873552489231146975240) (lf 3375413) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 16712016041)) (node (node (lf 4228112411) (lf 3424613) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 52233044189211) (lf 13503516619794991923246))) (node (node (node (lf 1613957) (lf 139104060407996) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 16643981317) (lf 56628540203047) (lf 56628540203047)) (lf 4228358193) (lf 14967070927)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 3375425) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 125358956118106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1513254010252525584) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 122060556427466) (lf 140203773452495))) (node (node (node (lf 368669) (lf 140204310257855) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 12482723847) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 123710025212065)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 981871590655615122) (lf 3293515) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 139653278580836) (lf 34638307680295) (lf 34638307680295)) (lf 5704933445) (lf 68726792478797)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 68725987057749) (lf 17248886961))) (node (node (node (lf 647185) (lf 1157564759124410592) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 16912449543) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 30238247673875) (lf 3522857) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3342681) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 16577519767) (lf 16980484325)) (node (node (lf 15235113123) (lf 3441023) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 139103053766813) (lf 17114800375)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 14227767301) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 69825364451407)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 15301640209) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277897) (lf 59930430971941)) (node (node (lf 101715094462601) (lf 3522869) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 136351925076026) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 61030211084387)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (lf 136351858360472) (lf 52232909905995) (lf 16040943823))) (node (node (node (lf 581639) (lf 210015244632158) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 58829174300739) (lf 1062975421309026468)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15101206733) (lf 131407411962027)) (node (node (lf 2214830105) (lf 3309935) (lf 2214830105) (lf 2214830105)) (lf 105015911211163) (lf 122060489179290) (lf 17248936173))) (node (node (node (lf 1286289) (lf 1153061708849987774) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 14630469639) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235375299) (lf 1153045214564942032)) (node (node (lf 117108257235091) (lf 3457315) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 126455112319016) (lf 7449468971) (lf 7449468971)) (lf 1053962173398212802) (lf 9076870068535266394278)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 139653412798566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241820741) (lf 13429720636300764741676)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 68725718556749) (lf 1071986469257216176))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 10200743953) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 15504023779)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 12482723894) (lf 26941189365801) (lf 26941189365801)) (lf 14832771277) (lf 1908967)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (lf 3825639449) (lf 16510402710) (lf 16980484269)) (node (node (lf 55528088969251) (lf 57349) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 139103322218701) (lf 2089207))))) (node (node (node (node (node (lf 548871) (lf 141303956300009) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 8265136760400524181660)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 1468229558850871302) (lf 15504007363)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 15435874358) (lf 11879702697) (lf 11879702697)) (lf 8707854109071898132676) (lf 16712016101)) (node (node (lf 8117414157133615939732) (lf 3342687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825541145) (lf 8120868889) (lf 69826438324327))) (node (node (node (lf 73733) (lf 141304224653533) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 140202833862875)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 15704662122) (lf 4094009387) (lf 4094009387)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 720660063086346376) (lf 3522871) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 59930564976683)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 17114718415))) (node (node (node (lf 1122313) (lf 141304358953183) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 10201653272) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 6510338141)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 61029942616103)) (node (node (lf 120407060603027) (lf 3227973) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 123705863938201) (lf 3424627) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 53332555816989) (lf 17248936145))) (node (node (node (lf 1679493) (lf 17249067257) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 15301927012) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 1153045214430625952)) (node (node (lf 117108525703317) (lf 3309861) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 12080037940) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 1908841)) (node (node (lf 4093911069) (lf 3277139) (lf 4093911069) (lf 4093911069)) (node (lf 3825655861) (lf 139654620758136) (lf 3825655861) (lf 3825655861)) (lf 121510330671253) (lf 15906726093)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 123709890977997) (lf 811059)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153058410315186360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 11275378728) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 9298167940976408625308)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 15503843527) (lf 8634112179769926238370)) (node (node (lf 18143619751945) (lf 3162419) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 17046683702) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 136904835899561)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 189124053827608) (lf 69826438324271))) (node (node (node (lf 1122437) (lf 140754468831452) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 15101321375)) (node (node (lf 1812127763) (lf 3522835) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 127556637982856) (lf 125909316706469)) (node (node (lf 828750302635262088) (lf 3473723) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 13355929156955920744490)) (node (node (lf 12819095703) (lf 3539307) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 122610379350171) (lf 131407411994799))) (node (node (node (lf 237585) (lf 141304358756543) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 12080701492) (lf 31338833174565) (lf 31338833174565)) (lf 6644392003) (lf 12986944728738600452128)) (node (node (lf 46731190542357) (lf 3490079) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 12470404363979179180050) (lf 68726792478821)) (node (node (lf 1008894837687255184) (lf 3375481) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124085) (lf 68725718605901) (lf 17248919761))) (node (node (node (lf 918828892453732484) (lf 141304224751841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 15704580202) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369543875) (lf 6778806339)) (node (node (lf 7822122132367603810436) (lf 3408169) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 66527500738601)) (node (node (lf 6241624093) (lf 3178841) (lf 6241624093) (lf 6241624093)) (lf 3825655849) (lf 14295793812) (lf 130307900350637)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 139103053766869) (lf 2023603)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1089590) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 53332690034719)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 59930162520101)) (node (node (lf 88520954929301) (lf 3391797) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 1908905)) (node (node (lf 6375596059) (lf 3457381) (lf 6375596059) (lf 6375596059)) (lf 101716906541208) (lf 51133398278219) (lf 13503584176538449985582))) (node (node (node (lf 73735) (lf 1153060608667254972) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 16644087928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4094042145) (lf 17114587355)) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 98966247473176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50033081294923) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 3408193) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 126458467762266) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448525) (lf 130307900334283)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 122060556427418) (lf 140203773452463))) (node (node (node (lf 630813) (lf 140203773386943) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235326147) (lf 141302345490641)) (node (node (lf 83418980732527781374738436) (lf 3244321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 30239992635415) (lf 128658296356966) (lf 30239992635415) (lf 30239992635415)) (lf 5704933397) (lf 68726792478765)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 53332555767837) (lf 15638077617))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 16912539772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14295867589) (lf 6913024035)) (node (node (lf 30238650343447) (lf 3162411) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 15638257893)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 16510599366) (lf 15906676941)) (node (node (lf 8338730055520019054755) (lf 3473791) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 123709890928845) (lf 16712130791)))) (node (node (node (node (lf 1597587) (lf 208915598639164) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 69825364451359)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 15302008932) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027382921) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 61030211084363)) (node (node (lf 86441664369572614550798358) (lf 3424615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 52232909905947) (lf 16040943791))) (node (node (node (lf 1122439) (lf 210015244632126) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 17114587343)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 119856968712216) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3424579) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 139652607492186) (lf 103916265447603) (lf 103916265447603)) (lf 1712333) (lf 131407411765419)) (node (node (lf 6509830173) (lf 3342703) (lf 6509830173) (lf 6509830173)) (lf 102816351084699) (lf 1810525) (lf 16040960209))) (node (node (node (lf 1417361) (lf 1153061708313116862) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 14630838362) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1017924579749298371) (lf 1013431976714698912)) (node (node (lf 99516339626131) (lf 3522851) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 128654135607336) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 136355146301546) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241820693) (lf 13429788191944845393964)) (node (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (lf 4094074925) (lf 68725718556701) (lf 1153052362329948336))) (node (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 15772459235)) (node (node (lf 10268893331) (lf 3309867) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 14227767350) (lf 3288719401) (lf 3288719401)) (lf 15906513101) (lf 15638257833)) (node (node (lf 14832378013) (lf 3277149) (lf 14832378013) (lf 14832378013)) (lf 8120639541) (lf 135254830006422) (lf 139104127590605)) (node (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 139103322218653) (lf 2023655))))) (node (node (node (node (node (lf 286739) (lf 141303956299961) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 10200743941) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 9298167940976811344028)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 442385) (lf 129204361732267) (lf 129204361732267)) (lf 1630403) (lf 15504007331)) (node (node (lf 18143619768341) (lf 3244337) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 15704342582) (lf 11879686313) (lf 11879686313)) (lf 1695823) (lf 1908965)) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 8120967193) (lf 61030076833871))) (node (node (node (lf 172037) (lf 141304224653501) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 105015844126878) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 16643981329) (lf 7315234859) (lf 7315234859)) (lf 127557309087940) (lf 13134568226422339960868)) (node (node (lf 828750302635278484) (lf 3359035) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 61030076801067)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 12765561280206010400794) (lf 17114718383))) (node (node (node (lf 9739988966106397196292) (lf 141304358953151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 11274616839) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5570601027) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 136349643374616) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 725166411895472272) (lf 3506547) (lf 725166411895472272) (lf 725166411895472272)) (lf 846779546229620890) (lf 51133398294605) (lf 17248936113))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 15435874311) (lf 97318121808009) (lf 97318121808009)) (lf 11953868503918561476612) (lf 1859683)) (node (node (lf 117110136316053) (lf 3162407) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 139654889193596) (lf 31339772813353) (lf 31339772813353)) (lf 14765695172) (lf 15906726061)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 139103322218715) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 140754200477880) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 12080021509) (lf 125905424130211) (lf 125905424130211)) (lf 8523341879) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 14227767313) (lf 102816082649251) (lf 102816082649251)) (lf 1892551) (lf 1876069)) (node (node (lf 2214797333) (lf 3195187) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 15638241449)) (node (node (lf 6375612447) (lf 3375461) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 1794139) (lf 69826438291535))) (node (node (node (lf 1220741) (lf 140754468831420) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 15704342533) (lf 56628540153895) (lf 56628540153895)) (lf 139650795946142) (lf 140202833862863)) (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 127557309087880) (lf 130307766132933)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 139652204838996) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 13355938164155175485482)) (node (node (lf 14966579351) (lf 3178861) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 121510733373595) (lf 140203773485263))) (node (node (node (lf 368657) (lf 140204310388959) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 442375) (lf 57727649128487) (lf 57727649128487)) (lf 97322144410151951708749891) (lf 123710025212113)) (node (node (lf 46732801155093) (lf 3522847) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 11274731560) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 1744981) (lf 59930565189709)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 68725718605853) (lf 17248919729))) (node (node (node (lf 253969) (lf 17249050849) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 16643981319) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 7822230220957683957892) (lf 3424553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114947140) (lf 1621361843598311464)) (node (node (lf 85837127663781805736280084) (lf 3227993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825655833) (lf 120960574849172) (lf 139104127639757)) (node (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 121510733455517) (lf 1859763)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 69825498701903)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027382981) (lf 55531981545509)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 16712016041)) (node (node (lf 4228112407) (lf 3539301) (lf 4228112407) (lf 4228112407)) (lf 136351858458792) (lf 51133398278171) (lf 16040943847))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969646010416) (lf 14967070879)) (node (node (lf 10134659219) (lf 3293461) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 10200989720) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 3440961) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 128657491050586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712335) (lf 130307900334251)) (node (node (lf 2214846489) (lf 3211631) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 999920078253801626) (lf 9372022478413690945710))) (node (node (node (lf 630829) (lf 1153061708850118878) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 3277089) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 135805726941351)) (node (node (lf 981886983818403986) (lf 3490125) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93694038668630720082395158) (lf 136354877866086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 51132995624981) (lf 68726792429645)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 68725987057741) (lf 1153052362330144976))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 15369609413) (lf 7181459523)) (node (node (lf 10256524826167014998022) (lf 3195179) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 14899789974) (lf 15906676909)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 139103322218709) (lf 2040055)))) (node (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 12913153249393756454942)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 15637995657) (lf 13134568226422340206660)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 92484965266054652776169490) (lf 139650460008506) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040730831) (lf 61030211084331)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 50033349713947) (lf 17114718439))) (node (node (node (lf 1237127) (lf 210015244501054) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 17114587295)) (node (node (lf 12013723795) (lf 3490073) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 1892455)) (node (node (lf 102815008792731) (lf 3490115) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 125359358771296) (lf 101716973740197) (lf 101716973740197)) (lf 15101206733) (lf 129207851638955)) (node (node (lf 6509830169) (lf 3482023) (lf 6509830169) (lf 6509830169)) (lf 7010609527555859234970) (lf 53332555817045) (lf 17248936169))) (node (node (node (lf 1679505) (lf 1148553160883421374) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 15033171975) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 1153045214564941984)) (node (node (lf 117108525670547) (lf 3178789) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 9076843046387410583718)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 138554169589866) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704818709) (lf 13429788191944442740780)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (lf 4094074909) (lf 105180088500219139439820828) (lf 1153052362061512880))) (node (node (node (lf 1433745) (lf 3260675) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 15369789635)) (node (node (lf 10671562903) (lf 3326251) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 14630469686) (lf 3288703017) (lf 3288703017)) (lf 14832738501) (lf 16712016103)) (node (node (lf 12684861589) (lf 3342685) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 135254830006422) (lf 139104127590573)) (node (node (lf 29140078370853) (lf 1106053) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 139103053717709) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2455912 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3ed4d5d8f061b2a6adc5ed0b6535664f789129aaf0f2c4194d55871e20326a9cbcb0d4135462f388309a9f135c2d94d4d89ae16ea612c7fb1849352e4fc89398872223644689389a931e143654d47862a0d6a5bbcb77132535163c286cc9a871e0c3664d4186b234fe12584369a7b10141ad4d3b8b7a34e622f856e9a6f1d3440d4d35845e1b3a699c323064a0082698c66b0e9e119434f4d2f86c634b6207835e90f3277443c48ff837e10fa44ac89500f5221647f84c1110a2552695c2af055210fa694c30d06b5349e397872b09ca1302692c78519c5348e0dc840d087934861c782749a3f032c19a4d1d879a10e268dc37d1a330c3c1e683329a2f0c3c5464c098142027c4308c089a2b224c02c48778f6e1f6a43ac87710e933de04f8cf69a270f8440e4d11819e0cd2687c07b0f26229c4c189ba9a1b09e413f85a30b4204d409c84bf096e2e3a4a6c9db12990ff622984f308f90fee1fe806707f5342e418882f0c02327a684c6690cd62d5c3cb8b5c9a0f20744ef888f13da2e02682c0bf020513f627e84f90d69340e3d1823f0db534065ec84d499d712546754cff8a0601b42fe878099fb007c24986d90dbe1e8c1204cfb89fe11f267cc7a30fbd33de02e805f01421e043f04cf58cf61ae25d1c5f31745269641089df111e26944e087290b361fa2679c48d0db132fe37d86da9237246c65f8802970f05f42818b8699e315042574cef8a82196a676c23904e133ae3d086d899d31bf436d4ce7945e1d345134ce5858a01b2671c40f1079338633382270db5337e1c8880e99bb0e444064cdb9032336661489de99af1e645f04cd58d6a20942b34cd38e222042668c3e11845333e207883e974b2e9441d4ccb999628aa666c6490879332e6108a2699931fac663c21b0e121ada662c67d0fe1330e10d87090a1b19f43b086b68a17142c2864cc1891e12ba65fc88d13b122a603d8885115132f61eb83a499771fbc3a14cb9829e16ea65bc78f107532d618683369967183c41f4cb187de20ca657c14f079132b63ba806c91e722344794cab8ec21f6a625c7f7189523be4e988ee995330a44c74ca78e262042652c7f71905328e64e881c984300ac0148c20994311e435a4c9f8ef22e1a64ecb77122d326e33486ce91db322c4764c998c7a1ece3d98856992f123c36c4c959076261e614898699270bc40474ba5974a27b2648c91512691436286883a922b278c48a4c8f8c4215e2646c7131019322e4f18990917f263445f4c898fee15e2643c7fb19053216639880299071c444054c818f0a1b4a63fc5f518fb11d42b34c7b923a27bc4994c799112274263bc83d18eb1b1440148c193b62302639c9d113a624da638c1b1085d31be41f85191079228603d813d1142230e4ee88c298db30ac41f4c6b911e27b441f4c6987de0f0a633c62f179d3196382880a98c711ec03648f187a22072445c88b11e131863f4891313de270262fc63318bb13442dd4c5b88de159a62cc77f00d930fe3fd8c3e98af1e7c42c4c55903a314e4e78c5193c62782627cc2912253136438880e98971be44054c499712244a623c71318613116309883e9887183c2bc4c418a82198a61fc62b0af1307e60f88f0987b18dc2bf4c3b879a0e8a61cc4d30b7530de2f185b4986b223448d4c33939e278c48a833692d3278c4b44c31871e2042617c995123130b63fb8c0498572734614c9ef13d9309e5fb89cc984b18d42bf4c238b862072610c6690d45307e4df89d491d3272c4744c1d8746249e447892698370c3c60cc029004e0cda60bc47f0af5305623c84b098271da44174c118c5a198a607c48f0dbd25264e58948981b19c43f44c0b8ee620d2604c79f0fbd2f265e48914980f150c50d4c0590e2202a601c7fd1803123c2bd4bff918e23ee4dc88fa97fb0c3c1eb833297f70c341b3822f066e2fe6367891317ef27bc4cc4bf589fe01b25f9c6690d412f6627a8bd897e30c344f689f3111e2224489893312420cd421c810706b525064a689db12812f8e35c86b70a021ddc03645298a522f8a5f7c2950e912fb63cb874897d71fd43f84be98cd61d343944be78cd61d345bf872917cb277c4f789a497c70bd40474be18fe6219442b4bdf8d0e00825eec66b0e5d2f6e430885c97b313dc4164bd7876616d25eac28507892f4e430885a97a31dec4174bcf90c22f363d28856979726445e4c9e3139d2f1e55f80cf15d92f164918bc3937e267a5e0c23104662dee5bd800c977f0ccc0fb86ba977b1fec212863f10bd2eee06283369773218442c4bb783060f0a5dac3c3036216d25d9c14f0b6926564458994976308bc1ac4baf8a061d025d6c7630e812eae3fc8ba98d061fc25d3c7eb0e812e964478966974717c40364ba187e61dba5cfc327065200825cec7430e920b2427b806c973721844174b998ec620ca5cbc7990e852e56430882c912b228443dc05910f6225243ac87500192e4e34484d30e8d2e46344868b00412e3e006805910ea276c4494b8d86b22e2e4e68b8993de24725c3c77b00d91dbe3b8876f00d92e162688b838c7216ca5c0c41910792dfe1f0881a96fb123c2ba4b7b80f621e44ee88a096f3228403d4b77911227925bac45508a61d025b9c47f0d9d2dc6070856c96df039c2b64b6d870e2b3a5b5c37106fa2b925b4c02f017205cc0a8807d00d9) (ReplayFast.packedGroup 6 0xc3411783331ab226626cac99d1b2a2a226c1c8930bee2a6454a8613106e385c6f28a9d1c32312c5508669107627cc4e9899d1b0637dc5444d838142027c03f80811b4a360c3f04df78dca1c4c6fb4e198142027c3c187dd1b461d8c55087851549385e43588929c2b362441d4893911e028404e805b00be182433188931c2721c46b08aa89127223c050809d00b6017c304866310e22aa444986e50142379454e809b1c231b9c6608aa09c1f028404f874b0e9a1f6c3cb8aa49127223c050809d00b6017c30486631bfa223c02d805f0c12379454e8aad0b7a028404e8663152a28fc0488a011006273c4e889e313a621a44f089f31562344c40c881d11e22a143ac87570e9a0f945468059154a0c8444989db1bf2227c41e883f0a32187403d879115422ea63fe8ba89bff314c4014de59bca016c02f8dff0c1538363728c149b03103c4e789d113c6274c4f089f31032349441e874b1b01382e3fe8b7c9a5f027c04d821b0d6e09d4137874b044e206454489e51b1634ba704c8710cc5381e1908cc49c0b1bcc36d4e0390d2198a700c70b182937fe3838c149bfb21c45544de59bca1c1c6d24dfb9856200a6fcc40f151137de6b586cc9beb1fec2ba4de5911e028404e805b00be1dcc6f2867d1be218146f9c707194137c643786629bdf1dcc050809f10d61c143f04de58ee6028404f805b00be379433d86f10d6a1f8443784790c0937b6540838d150937963b980a1013e01fc04087b710c237926f5c409107937a63fd88569bcf0f3418783349bcb1c1c3f04ddd8cd61a82451c8a300f535a637886b49acf1dcc5cd498b8142027c6b448899b1a0d6a443c98d1315212e02f805b109621a4304484b90d22ab46e38a89108e223c2de8a4100be016c502860d10961fc41858b9f06420ee454285bb07c20d94229881d13ca222448b8335018a15b2425c05b00be18346e38a891096211c44780a101362f845548371110e200c3728575091e12c455084791acd221e55687ef0b7a290450289cf110e27846ee8aa5103220743a683cb153a3794340867f078e053c0104ddd939e221c4f087ef155a223c2de8a41140a2e440a785bb0e7e375c1e34ddb803a053c6a64dc790ca3774447805f00b62aa44308869155a18346e387991bb5371e44785bd1bca0f0418587ed0642217c5448a8506e2344c1f089e51b8e222406289170669379603f805d053207cc0f88de38ff61fc25f2cbe50e553786078835a9bbb20a402e805b080221a44328a8900b6017c414860d15322ab41e58aa91bba039c6dc4ddf8ff615e26eec371111e16f46e38ddb8ff6217a6e3c79f154220744f08887139e200c3738dc70ad9370e04e809b0722370a6ecc74b0d6d375e1e5881c9bab0f5c40e484f909e1d0260ac0a1013630526e6c713101536fe55287990fb936d63cf8799154219c45524d718df61c1c55086691539223e6e68dbf111e2aa44c8c7f7101d223e6e68a89132236d45568ab11ae2183c2de8dc5111d36fe6e689911b6a2ab4558860f0b7a0d8c6528aa9111f028404f8dbf0dca200c4e689cf111e221c4f689e1107620643c1874b0fb936fe050809f1b7d374e3348d349ba320741018dcf93d630d41994dcd932236d430785bd010201f432886410b5a2ab45448ab100fe01f42178ccf13da223c4ef881d07960f841e88a85151a372e19083c29b93028404d86e50dda12c46e3c4791539371604e809b06c60dac1bb8a8514fa370e073812c9b83336440e4dbf8fc21f7c3a587831b7b20646ddccd9107536e62c38a7c9b6f31444c44db59ae2020403e85ed0bee190260bc0f1182d36ce18683329abb11fc6ae4db1818a36824ccc91d13320d6436684030f0621626d4c0e1069d35861b88a889323016c02f862b0c6a1824050809f10c235844c887e10fba1e0c3cf8aa1154a36a433886e50e2a2a041c38803139a223c4cc86cd045e2a22643c0e714f926466b8862b190e2aa454c80a1013a026c4c8858714fa04ac09685710aca12a24c8c36300b6017c31586350c121dcc54e8c87155221846b08aa50cd635c4050809b13223694604878315421b9c40189cd111e2664365847f095d26461b18aa90e961b9440189cf110e264434f845f0ada1c546d7c39701ce0e6a643c05b00be18ac31a860910c2321a6d0c45f0ad935d61018bf29ae3017c02d8d710c5618d43024d719ae22a446ba8da1153136b61b1880e9b57080c351473b8e760f226d4c7111551369e2c08aa89b4b028404f87df104a1f6a6d1c0a1013e21ac37c87de9b4316045548d9f90d632926cec7f71015366e3a5869e9b33123c37f84ae9b2f033c19b4d958dca1c2c38b8a9d150219a46c9c22f0d9935d63288d751b2332945544d8f86b236364f98d8b93a624826c4c9f31b0f274c4ce4d858fd227044478913131e0cdc2af86a29b071d8c3db4d818f0635fe3a08aa49afb223c4f68d7b999e2a226bcc6830e8135d63108a95152216f4558854315120dc43078d751aef223c4f68cce9aeb35cc4e689670142027404d88030dca12bc258857108be049406285629ae7161453e4d7180be016c30686210c1535be3b986b69adb006c00e868c9ad708bc5404bdf948228143428bde9ad31b943ef87e10f3e1dcc5508d678dce2a726b2c2030675358e03f807d07de109a6b0c0a1013e1e643b187dc9abf)) (q (ReplayFast.packedGroup 6 0x260c44d4e9b8b862c8274cc669164921e643c800c997732ec1e049459396251274bc2d305a20d6274ac29307813a4e0628334928727744a14e91817205cc0774e8f83ce0892746c1ef03da0f02745c5c310313a2602484b093c3278c4f0881a9d0f0ae41e04e858f06217a741c7fd0e062042740c2310cea1b3273fc53b0cb939f63c2883a9cf70a541e04e79890e15ea646c7f7191939de19083c09ceb1fdc6534e73879607dc1994e718fee2042737c46d0d6939b624385749cd718d442f4e6988ee1ad2733c3c9078205d45ce4cad8eee32b2732c6a10d4e19b4233499d93a626743664e63862a10641d24e618bda20c472fc5b50b660b240ba8bd900d939760d6842b836215e2214c42b011210a272dcbc90665396630085ff00d909ae2fd85fd00d909a613582690961395e034806b07f139563738803184e1b3a729c3d11631394601986b89c9f21946524e4d86da392e18a8e49880a0d62723c8651b39391618587f09c871c4c6aa4e4193861fa271fc20f0d6d38f60d685789c7721946254c938082324a71cc7a70846216271bc3050f4e1f7a685cd0b1c6700bc019856c9c5f1c1435e4e29861e0c3457d4e09840638246ba4e25835a15fa70bc6690cd62d5244fc9db113d382661783329b8f114c26b4dab805e05fc64f4d95805e00cc2b74d91861e0cca699c74d103134be050809d0cc532ae5028a411a652e7e3cb86d89723028404f8797195525ae4e9896a9327274c4c9491d8b0629f2425c91d1552212c435891d1b21212e5448aad123a2aa43fb888f0b7a15e40788dab150a212c5c88a8d080a31da5c8c5bd112624745548a89111e1fdc2bc80f10aea28145208b9f08ae16ec1dc8dc7156227b62078c76909716f4449891d15522ab444787f70af234bc6d585750142027c03f807d00ba016c5028a410102017c70480fd0fe227b45ef8b9102a22a845528e01153a1e043a6881913ca274c42587b70e221f6a425c91d15521fdc447884b101637a43c18d9493db27b43f84e098fee15e404f809b00fe01f402e8a051482020402f8103016e15b43fb8579003615d43f88e350cfa1a0c1128247093209bc6e1c395102136ae4498d2f0bc62a6448e8aa9111e1fdc2bc807f00fa2904040805f1b8629f40818d05017a36ac55887f11c6a16ec39c8e289b571fdc2bc80bd1512020402f8e09080610646d58a8c9c131fdc2bc80bd01e22ab4544883700fe01f4040805f085e06fc1b78dab151a0f4418a8de5887231ec1ad4dab9bb60f243f88d818e7e16ea697c88f123a2aa4050809d00b6017c704860c98ef0c3468983651c5d27b65c884591a9927463828810933f19a43748daa923b385c48e492580fe01745028a411c4924764cf8ab1155a223c050809d00b6017c2de8a89123a31dc4f68aa113a2200c718892493a3028404f89cf13a2278c4e989e113e620643a587dd0f06338a63bc91d1512223c050809d00b6017c6e2892493db223c70549258cc6183248ec88f1c162a241b8899f1562103c48e49218ce21e146c9491d923a03c45508a89133e2ac455680a1013e01fc03e8921085e24944f289df13a627bc4e889ed100620f469286e50dce1e0c5528cab153924963f687eb112616f440c881d11e2344c3a583cb151a2a141e185af1b02200c37386eb153a33245404921911e15e248ecaa11512267c5588aad111e01fc03e85bd18ee10bc1b8857912422a241b88e33151a028404f8819103a344c3a583cb150a3794697835f123a24944f7893b139a27e4401883d0dca357a697caa1013e026c113822f15020e3438a827298ef2a244cf8ab1155a1ffc449807f00fa16f4217887306e2178c548858514fa38cc5468d2f07962074490c9e513be274c4f7892113a227b463b835e9c6723c418a8e2f93ca362c1ad4d2f86e21fb43f5899f1562224c050809d0136016c50285bd078616bc0a78d8110061b9437386eb095e2a7454085731a5e03bc0924e179c2e224a715c93b1249267e449899f1c2f179c2f68a991b6b1604548499f933e223c050809d1c05267e3fd888f00b6017c3068e2b1c5e27544df899f1c661e0c3cf8db51c2e2a8271ac01d017a3532719c88f155a016c02f860d1c5638bc4e789e313c216f46f488f110962a32715ce311c562a82718c6e71c1a2a72717c8031c5b37145444e2b8ff6223c03f807d0f3e38a642f8de91096109a713c73f079138960f98b910531371e4478dc710b5388603e805b1c3303040a84de580fa29040818d05017a0f0a449c88f0142027402d805f112618146f8860a9b4b15940924893911e382c449499990c21e7c3fc8856912726645548aa11bca2a7437388930bee2a6454a8e211c321fec5448ab11b8a3692711cc2b107538864cc8aa91bca2a7437388930bee2a6454a88611562184c6fc8d611c3b37ec41f4e1993322aa45508de5153a19a437388930bee2a6454a888f1c322ac442b87831c39387e19587f09c3b26645548de5153a19a4373888f1c3627544df899f1c2d386e6b088029c33184c6f0883b13e6274c4ce8e178d9637de23f85749bc3028404f87830f0a1f743b18aa49b4b184c4018d8393a2274c4f98cce9ac71c541cb4d599bc215e24ccc8931bca2a744478e171b062ac43f9885b101e202c42b83630dca1e7c6da87130f722a84540882f0796358c54282031512) (ReplayFast.packedGroup 6 0x6400a801712ad3cd6187893a9e6722ec4514f319dce3cbe49d89f0989f10244ff8c4f107d3cb64618b789e573cac1ba838115c93cae566836b159d27fe1e689fe9e530c541ac4f27850e1d12792cb450b862ce2791c51d0a4e12ba790cf0108b215ea78fc40507a210da733c2951ccd3c7678e8acf07162ada78ec37706ea2aca78dcb070e9a2c0a78cc1ab02a53c5e5a485c316793c56040807d0c813c4e5a986ed15c53c4617782f303e908fe11f86e29e1f2c2458d8ee716c93c3614a8eb10e853c2e75887409e131c1c35a4f07811a148c782c74913ba0a5a781c6fb0db13c06021803f0af53bfe0df864c9a8b19c46a24efd9dd63bee204883e9deb3bd477ccb610e9a2d4a77bc1ab02a13bd65b08ee916a53bce70b8ef18e9a1a7a777cb6116a63bb61e88d369dd7333c57d4ee98cd61a7a728c0311ca13b9e20c883e9dcb2c5c582831508320e8a6e9cb5315c62d6c6e98b0c9dc700c4017834c9dc31a2c76fc3230fe13b763df87c90e813b6e34487f09db311d42544ed788d612a276ac6850db13b4e1a5835106460882747c3150cd608a40fd827f06ba078c4914e559caa2b3c1b78ab29cab0e141b68ab69c8315ac2b380e91b8e38260a885b88657003c008832a9aeb2cfc2c38ac099fb2cfc2e18b3294f32c0c5268ae494eb007c0f884d50e9129c653686090acd29b62b681810acd29a619287f09493223c2f58a4894cb0adc3a14a6192ae170c4d84a4580360c945224a5d80d2054252cc031005e0d4252ac04300821b8a4e9c1e713a5294633e87430d6e07c44e94a4d84062ff2524c5ab0bde27740364a4581c229061a6834b058a088251cc6ff102127fe187837913df080c19949e3880a0db421b49dd8e820af43a449db837e0e1421f49d38572087a4e5c315080a0db4117835918f610da4e4c20117e5271e3748e08938b1a1467e4021943a00824dfca15137d26e651c89b8936328944d8498d946a26324c1ca3d130525ee518897a92ef28444bb4975941225d24b7ca2d12dd2596514896492c728344b14961943225824abca2112ad023e502808e92632814498403d805a00f24e0c0311d1d012e016804a804b024c01a8024811f27fc04740198032023a00bc017011d005600a808e8043296401049bf94a200824dcca75004126c65308020931b29c4010498394f200824bdca6d004125de526802092eb2914010496f94d200824b2ca650041258e524802092c32954010495794ba0082498ca410041021604280208107020c010404380860082020c041004100f601e8020810f021c010403f807e008202cc93100b10036498800c80f7260c03d4881930622024a9c98312a522de4c188b6913326e444c48839372220a43fc9b910fd24264dc8908919f272c46748c99396232243ec9cb10f9253e4e5896e91c7272c47148bb939622ea459c9cb11650c7e4ee831e927f27744d8493d93ba253a47bc9dd11ed23864ee88e09163277445848d993b62362465c9db119523d64ed88f491cf276c47348dd93a62372227c9d3089d24ee4f18e40925f278c4bb492993c624a246dc9ef11b522ae4f788aa914b27bc452491193de25d215ac93b056922b649d88ac833b24ec0ce416f927605ba05ac93b0169243e49d892e89df263427748cd931a2332453c98d114d22764c6889c921b26344bd41e3937e078a3f4c9c90fd124064e387e891bb27143f448db93821fa22a6c9650a9923664b0854c919f258c2a644ef92ae13ba227c93d089d233649f844e863f243c18f48cb921a0c7a464c911063d0ad648082b483c7236c0f148ad91ba078a455c8d903c50676467819c914f23340ce48a5919606720b7c8c902dd02d645680b4913b22ac05a407b914e01ea44cc8a500f5016644e8058912f225c02c488391320162006c88300192206440800c90ff21fc006487d90fa00325f7c68b17dd2fc61b48bf099fb006467e4bc180722f025c3c09d170d340e3348e54990319c46404c578ff2315a634c32118d12fb63748d74931721844c545338d0e340a07bc03701ed12163418bec8603025c18041c1812a070206ac02701a9081e0148206841300a410440f9806e03e211bc039046d08d601c8234890700ec241446780761212023c02b08cd009601280468133026429940d3804e034a768c70b1ce13a3e15c8e8e9cbb1fdc72e4b918de22e4267dc03319f5341601f8d0481d700bc07540ed805e03b2077c02f01dd0c2604f8308838f02740e341cb813a072a025c03d0095073604e81cc8a53010c2944103807e040a122c041048909060208240839302740e442438082090a123c041048d11f6019847c844b00c4112422180620882111c0310445087e018821e9d2300bc7484dc789e6371a1fec03307f93b3e38688109d9b06fc1bd84389d97060c3068ec980d61002606c4d10b65270e4f189c318193b1e38a87e09d8b1d8c4174ec38fb2147c3f04ec1809212ba4d5c9bf13553afe024812c99d71ff46754c978ffa325a75ec333122f274c48b4ebb8ffa1fc24d3c9e3134d3ae624784a69d6f0a1417b4eb588ee1af2759c1ab07852e1e4178b8710613ac63b2876700d93abe14683c0913f227c03d4ead857a0a62755c7fb0c56216a754c5d91d4f0fa440e4ea585c20b7c1ac4ea388423a8630c883e9d3f032c1f483349d3b05ac19a489b80b2))) (q (q (ReplayFast.packedGroup 6 0x27c463c88dd125e200c2d185a10dca04dc15a8f671685288656b830f14413f0620d878d107928862de83810aba28827dfc3810a860c3c3768803139e24ec33386690cd62d045a187fd091e1bec5cf4f4191b20bec5918b310a863d047decf6f167d3eee48789f89e832b5c18789ff1226236c3348f4098171fdc6d64a21866a0f2c60542fb91b20bec5978b3d144216045b24a21965e150c5718a211f733dbc5a94f998b062b2a510c7f7061e202c4ff891311b619a47c942fb91b2288417d8f990c263ede2c08b208ba317542e8887a9f6b0e047b9c30f1ee53e662c08f988ab30cdc3f185590d453e665108381165a3e647d9c8030dca1bb43758b25164e3ec63fe867b1f57123c64b87730f461b7c35b8fa183ca090217dc2fb16762d8c3fb8613189e31945a842fb85f63bec3098b391f5e1fdc309860f061e3e82390cc4913fd0bee4f8892f13e60c3c1ce8fab165628cc5378aa71672150c2df861311ba168c2d08667026a04e409b84b3189e2d3c15a8b5d1eca1da4417882d0e8e060c15d82ef0c0a0a5c27f81e70d750ad622689f1125e27e46868679096e12f4390887910ea34545bc83d303fe0bec15a4fab9f56184c7d789f3122e27fa7d7cf6f16653eb62a2854710e93eae62787f713f222344f98d8b122e0c3c20483cd06f210dc6c8824b06b2202c3828b0294432b4c5108f398b022b7a510cad515a616fc2a187f70c26291c505830f08120f3441f89f313e227e46c588dd125224bc44683a5074616847668139026e078422688791172203c07b836306b62b3a46cca2111b22d1c56b8b31167e2bb479c8f6b16893ce61878ad716921fdc4078d9d1e722d0c20489ff079a313c489892718520e941d1883d0b3a09dc3c1876311b6199c3a14f398dca0d8c1878ad7040619ac7c889f11e713e0630780f119113ce65a48409107a1e1479c48d994423e0446c8aef15d6184c5668ca515ea1bb47d14fa98a9621f27d1c409070e387246ccf8114420c3c46c8fa307023dac599861308120f3441f89f313f2245c63c888d06663dfe7bf88029ed70e043768f6a9f4f1d7402c89b49f473e8c5998b4f0c261fdc77d880f13e627e41b189171b16223420483cd086e36445818fa584963ca27d1cc4f061e183c3098b390fee3e864078c8906c603c420489ff12262e241ad8afe91b323641878f811442153c56c8ad515ba184c20483cd107e27cc4f889f9122e362c63c8929111a0e941d18ecd026a04e47d08adf1e56200c37386e515b61a0c7bc4fa1879a0c3c3fb880f06c610dc6c88335159e0aa474b81fd01aa3c8e14188fb116923667c08a2111b22b645408ad51f421b946ce8adf0dce2b6c7058c031ef206bc34286870c823c8c4b14fa18c263e8456f87f7101e3e8c6258ada9f470d8c3fb866b061e1e1441d89f31b16361c365847f0af603c47a88ace9f43184c7958acf100630ac7734f9f907627cc63c8f9b9e56200a46ccf8114420c3c46c8f9b0c1e184c5998b390cd6080c3fb8d9d0aea203c372847f06c63e444cd8d4918962cd27cdc8d9189e3e6a7ceca9f14ce22527cdcca5169d2366187854f07023e6c3098b33143e2a4c33582030dda200c4e78c8b122a24ec35086a306660cdc055874f0ea2111c1ea88d91a293e6e7cd86e50dda1bac6e48b4b1c16300c7bc81af0d0a1a1c32089651e473c8c07e804a9f370e044018f99939a30a477d4f9784063e427c0ca2115f23e046528b649f2b278c5864f938df22d6a7c8cc8b122a1a8c6d883369f032d4c5718f1307023dae40189cf122a27fa510cf6f1f02183c5108b4914be2d1c5118a97144a2a6456b8b31168a2bb47b583810c3618745a18e0b1f222d0254acf890d6d28867c0860f1ede3e4c3098a2115aa2a545758b3b16720e047b58b371c162cd43758785100627346148b8115fd3e4e7c0860f1ede28f45b28a3b14ee2abc5588ae316ce2cf457c8f6b0702184430a8b611c162d6c7c8c6eb1006273c0f189d49f1f19dc7c6c5491275078e5e1830f0ce224ec2a585491f061b343c488a310fa09fc0fc81e29f0708b41158b7a9f033dbc7c08b6515c62be41c0830f1f062d6c3758803139e245423c856d018a3e2e1e683349f1307dc68d4f878f0a388e71188029f033dbc7c08af715c22d8c1c08f8316b21bac40189cd185220ec3c28b5f1f0b19f43b08df29f0719ec3788f789f031c1c7198479182a159c72c877f0d7a0b144174f75879a2d5c56d8f7506fa346c7bfc253086d3df633d8f789ef707dc35e4f799c16300c64b852b035e19027bbc6b90d6a0b1c10f4f7596ae2b6c1c088029ee70f4c7b8c1ff06653dbe3fb8c649ed71da47b58e5910593db62a58549026e2dea7b5c77f0cfa20bc16282bb0d761d0c3a384730a4a34027b2c67d0ed21d04416882f17b23d927b4c92b12f234341d14f678cfa1da4416882f0d6a13fc7b2c1830c093d8e44689f89ec30bf444a4f5f8e0a1ada7aec6f30fea202a7adc41917613d664f989f113f2245c494888d1eaf0cd41d28ecd0872056c05381891eab04f406a8f53916623127a8c41906b53d3e3388785127627c441d4f4d8de21b627a5c67b0d693d2633d8ca09e8f1a845bc874f10f53d1620e841b11293d0e06a887f11693d066258b409e7f04e45c74f3d9166225a406c6f910193cee3b1882c9e731be45a04f37952a) (ReplayFast.packedGroup 6 0x2a64512839d1fd2397c4178ba305821c1c3ec4ba5974a2d121e9ce6107a63f245b350158b062b22809c5450a8e21e2808c67d0d6d403e0f682969f932b841bc8ae1061e16045b184091f2627fc7e44f93922a1fdc5858c43923e27c41ad883f01e2310a1e9ce6103c60f4c57183791f253fee1e68ffa9f27401c571858116ca0c3c3fb8f6f10162d4c58689ff12262e241ac822f1f25401e2028b0c9fef236c4c786a087a70f4c79c83791fed400e049809704b9400616a82df04ad3fa68008fe89fef163c1e98f391fee186430b84091a3220f4801830f079a3fec2c08fff861e29bc5538fff12262e24493835b200b3ccc05683a49fff0c3c7f3833501923ffa6a0c9cd13b22e244468d409fff29bc5538f331ffe247a799c35b1d4a3ccc07b50038b022c227ffc929074a3f1c1d14ff78b1e3bec68cc9f3122e3dcc7f3830f183227e444689f1125210241e68ff1086e0e941d18d91066a0bf40e980c90b0204f453788c5118e21f447d8fef05050f4e1e983791a3137be6f78a9c9a330f4c8028ff7061e0e748008fff0c1e20e48038d191256400c41883cb074a403609785b4a017192421c50039fd21d2c18785f3079a271c8018c9ea00f0e743c1882f105a17cc1fc82c10e221f627ffc3d31fee34644f98efa9fef3ffc101839d1df6183c8008fe91fed400602d805d10960fe44184fe9a0023fa472f4ff7873a20bc4168e570be60fe441782c1105a17cc42583cb1072183c1018783073a401c48a89351d9a3fda803c82f058220b42f9884b0796080c3c1830f073a0cd40678ff7a00e3fda804c13d17fe0a0a803c7050fb13fde0318ff715813ffe7ff841d200d3ffe2c78ffea00b40146f589f31a33245c68c50059bd60f4c80286170c3210244f989171fce080c2c7900913f222341e68439012a3cb43b98a62a01327cc48b8fe713e224a40ff81f904060c3c2c7839d105e20b41e5884b0be60cd41d283a307f2032409e8063118e230c47d89f9111a27cc6c381f7087210dc04a82fd0496094c5bc82831a8a298c533867b0de62f8a802c83b13f22234802841d1fe1401e4fc888d1fe140162c783d310763ffe4f989f1125227e44468ffea007312c51650018ee628a27ffc9171fce0c3c60c8d8b08120f3421b8d91066a0e941d182fd05fe092c0fc80c9027a3ca446288c711f60a0c7f78ffd949e21f27f7c5450cee23721e9c7f71b5a2a0450683d30c1e397c5d185f30be20c3c1ce8fef0f0620e41e68ff715663fee0678ecd1ff3324419a4ff78fee15e42ba80ff01fa05442dd852108ae135c780876f1feb1a2c7f9c28b0e853fbe5408a0d07a6183c72f8ba3053e18645238a7f0b1e10247f7883c87a7102441f8feb13f222344f8892913e6245c1e68409148e29fc2c78d911fe20f4c7f74ff1879a06e421c43d387a60c3c151840907453fbe4f989171fce27e444689f112520c3c20483cd1e5a10dc1d2833500f23fb6053813d118e24241804feb86ca2b3a7f4c5f3193d3f9e18783d51eb3034419a4f2d93f222344f8892913e6245c1878409079a0e941d18335086e029c09e82cf1e5939860f18ca51cc23d645b34fe5803200540204fe3866a05741d24fe18ffa15e27efc58715913f4e2398fd29fbb1cac272872e9eb32d8c570858f1eb13f4e3b086ba9f8319ec37886b69eb30e045558a7308123d5c41e883f0a32183c30c8fd310061bac7058b589cc30e747308a3d15622b8c5978b650bda0e04418882d1cbe0f2c164891b16a61da47e083f89cc339847ac8b2a9fb719ac3a7872a9e8f19ac3c68f469eb32b4c1c08a57151e3d6430c86171faf3ecc7e9c9cf13b22454494888d1f8b0c3c20483cd1f8939867e983791fa617b4418882d05920f2c6ca839d1fae3bec3078e610b6a16cc02f808115522da448d856f153a1da46e3491b84061bb448d8d909fb3080c3534fd78bda20c41e5830f1fab3f3c4f94fd38bda20c41e5830f15be3f4c4f98f2b1f9d3f4e2f68d951502397c7e8c60f1df53f3e48b8fcd866a3f2e062856a9f933dbc5a84f5793f222344f8892913e6245c1878409079a3d5a7e3c2db11413f1619a83a5086e3b3421c80a702b60bf406a88b31145397e4188e5f10593d66187858f08120f341bc8f59107d3d560538f549f871dbc4174fc182ea05fc2dc856f1f57148c6e34f679f760e927b2c5ed106220b41648d951cc223640bf806d17b216e405c8ef691b317b42b541e391b2078c5748f4195da32942c08af485f7256404c41e391b20bec5918b4715ae2cc47a08b4507023efc59f81e3174b30d44ec8a219f62200a0f1cb2315ae2cc47df8b3f0702150c54b8a2314be2d241878a21174a186c30e8f65066e0cd40fb83cb18262d0c7d88803139e27544b481e30ac62d0422f86f519e93d96598861d0c362c8c56b8fbf167e0e042a18a971446297c18780c91f5627cc7d88803139e24ec7e08b431eca3d9c3c186f5107a2d0420d86730cea2dea7e0c61d0c363e3c7e04fb195ae1b943758fb116813eae56b8c7911ba200c33386e50dd62d043fe8faa9f8319e443c8fc116f12e965918b3115ae3efc59f8a210702150c5a4830f1f860cdc19a81f70796304c5a18f4f168219ec3788cf5192e117c3c18ba50ac53f0e5918b3115ae3efc59f8a2116923bec59180c901a20e045988543152e288c52f830f13e6)) (q (ReplayFast.packedGroup 6 0x3a6a7d7c00503c63ebc7decad715aa10244cf4faf800a0c3c0f183d71f5e2cc42048fbd122630d44938c2913d60e9441f85931ba93ef62048fbd16620c3c1eb8b4512362cfc82590431baa414c48989272099410e4f289df18f230a4401883d0dca1bac3c18fc92085414e1eb830f20a30cd40628dd5209f16f42b5504d98520e942c9883ea0972d141878b230b92150c6ea89e513be31e446e8c291006199c41e86e50dd61e0c821cc97168140f623c8cf4a0733f2435b4faf800a078c2048fe3133e287c52d8a932072410c59c8faf122630d461489eb207a20fa7d7c99f149a3eba821c3d71236200c59986e50dd63df459a503f82fa04b24cfc5c30c26375466c883e800b00145718379133d3f360c880ad02793ce6187903e933f3ce40028ae3061e078c1eb899f13ca245c19a8a4d16a603148178b2e933f2cbc5718f5d16ca0f5c6ea8fcd1232265459785bd0ace117c8138c4b16a6267c5ad502b8cd21ba43514fcd8b7a30727aecb2f061e0f5c48d8b5320860f5c48d8b531eba2cba60ec30f1f99001679c858f03c6001456b840906f2228654b8a2314be0c3c1eb902b168a30744f289df122e249c6148335074a20f441f8c6f02ba029c6ec81951141307618783d71baa206c2768c1d208a05840b583a520930cd4823c917125541162ef888312f940ae591830f07ae246c59f902b2087279448b903f866a40c6062902ea0572c8c1eb891b167e3d766ea89918b7a409a002cf390b1e078c20480051eba0d8c7958990a03f005c4b1499193222b7a7aeca0b14fe0c3c1eb8fe31eba20fc4f989f1122e31444948d91066a37541d283a30546074c05385d7112e226c44188e311fa231c104813d1a6e01d41414f5d9fc6291c53f830f07ae186430b904313ca277c48b892718520cd41d283a3107a029c7e3400586f20012467c0171319001680f858f061e0f5c7f1902b1faa27944ef8917124e30a460c8d911ee60cd452683a5074620f441f81f9014e0b6c30c813d118a231c45988fb01aa0a0c3c2872711ba233c002903f15363d7454f4fd5861e0f5c6ea85bd20863f5441f4fe3861e0f5c7f1502b8b1e0c3c1eb902b13ca277c48b8927185230646c88f73066a0e941d1883d107e07e405382db0c3204f446288c7116623ec06a82830e4e23744678005207e161c553502b861e0f5c6ea881b0b7a175c60e902b208620fc4f989f1122e24a460c8335149a0e9444180c5014e22d406a85872061410e3228dd4a03f407c820c379061e0f5c57e90411fc73aa44f289df122e249c7f15041951e286c2c7830f07ae410441f89f313e2245c6c58c5112520d6c6ea83a50322175c810504194ae2a3c50d858f061e40f462887f7188540fe30b8619061e0f5c81e89e513be245c4938c29066a0e941d1883d018e3f1a81ec6170c320c3c1eb8dd51036175c60e887b11362de44d9903d107a27cc4f88917125240841d2503d861e0f5c3c682db07461d6c4958917149930761878c1ca0773cf406a501f951e286c50e8a910b1e0f5c595838112362c9481c88030b0e1b943758abb203e2c9a81cc30f07ae273c4e68c51122a24a46148dd51d520e9441f85d70c32408281bc78516ad40d63918282a06711e435e503196562d3c817c4790ad940b62b58b2aa0570f5c5538a8f12362a6c813c4790acd40962398566a0430c3c7b983351106029c463813c8a9b001c005854c9e73078c79c8b4915c63ee61bc85d31baa279448b8581149a3ee45b24f3983c6102479c8ad7204240941bc830f07ae409c41f89f313e2245c62883350aba3752813c30f07ae06541d2892b122e3ef65268fbca04b408456b858f204e0de454b8a23061e0f5c6ec90251079376618783d70f1a1e4416d8b4316820e8c34186f91256243c48b89eb1b22293440d81f71bb22cfa813cad7152e288c52f858f06f2409a814c30f13ca277c48b88dd124e0e941d181e10e4e0a0c02981ff027a032419c5027861e0f5c8118c6f204b27cc4f8891718a224a47f38f731baa0e942ed83d311823452811c30f07ae226444f88c72046375440d85db0bba345460ecf73054e30744895023861e27944ef8917124e0f4c1d2502195ae0c3c1eb8b450702246c59f9021139e273462889291852206c1d1883d0e961c7c13b87831f921d0c5a15021968a2b5c54c8a2510061b94375858516822afc80fc67b0ffa30046758c9701fe03f44e287a3002e00fa79cc58f061e0f5c2e98dd513ca277c48b892718520e941d1883d107e0b6c30c86171e72407c53f8a4711321fdc4638dad07a5407e4f2858f07ae0de416d8917061e36447b9833507a607e42aa88c711ba23ec7b2c72705053d0606883389e73185c30c8f390ba637544f289170b1e0f5c2c08a6f154e2de446183d306ce2c221e9c30f1fce0cd4064813c83c70e740f183d3150a2bdc7a08f6515d140763358af2a037160c55a488981e2222280cc58115d9405e37d8c969fd315e40788d4715c92e96337866d10f10f4e0f183d3168e2d2456b8a9714be163c5d28e6113fe3ef27e4c67b0cfa2d047bfc785168539861e68409061e244c4938c29074a0e8c41e883f032a0b6c28c89859152261430f4ba595ae2d241bc83cd08122d1448d8b3f174a346c73089f313f231e44468f7e9cc32d2456b8409107e183c41e8783079a0de45a2891b167e) (ReplayFast.packedGroup 6 0x27944ef8917124e0cd47aa83a49f9b0dfc7ea837f1f8b27ac446904a9f67153c204899f20d220fa7c9cc5118853dce013802906713cb61bd8fd69e4704a40958179039135066a08005016a21ac5704d41816a0c3c0028f2310d629cc5558b2d08120f341bc8f730c26186430b8f930fee3f9c5858f2d1702310c4948d409ee70de420483cd107e27cc4fc89171b1622346c8843704963ca45854f23861e153c7d98f2314e628dc59d861308120f341bc883f13e627c44fc8917125222346c883351ee60e8c1d28f75086e07e409a813905fa3f1251cc7f514713f1606a88af11ea21d47c782829f6702d42a7858f08123c8c8348aab14e6153c187883f18de183c30c87f7191203c4585836706b6310c7c98b89125224cc7e24f23816a21ac0024d198a42135a605cfcd0b6502d600280b5102a21ca54ac7610d6922de45980d4856b0aec3a140b5816a27cc48b8c79056a2d1c56b8b450702200c37286ed0dd62cfc5a0867b0ee62a5215ac0b5116e302c56f8379116e001405a8c0b16562a9c5378a3316c62b7c4f8892f13e6245c1878fe71a323ffc59c85430b7e24ec2d085a30cce12cc09c8137056a313c5ae8b4f0ed21d1c3a089d30f7e1ada68cc0b5116e302c5958adf0b1e3462605cc0b0b022cb2605c9f318f2302c1c085811f6522de05a854f1e46184c45b906a9e4702d483388b715be2d8c59c8f7d20e22d5c1bc8aa714de153c4fc888d13e224a44f98d87122e0c3c7b98409079a3fc47e283a5074610dc6c8833500f204d409c81f904a6092c06a8d451e4541c656f89f3122e0f341bc8c4f1b222d3c0fb8d6f8de219ec6b750538b8a414a837cb5d0cd62d3a7bec9f9111a3dd62048cd5879a3b3245bd067016a27cc63c88b715c20e0440186e50dda1bac5a88f7d16b122de05a90670b0e153c66a8ad513f222344f8892913e6245c1878f2b08120f3468d83a5074610dc19a82a9026a04e4167830101aa22dc4854cd5816a27cc63c89f9111a245c002838110061bac66a8b0508323dd266ac6ed0dca0e046c5830f19aa10241ad906d81e2300a66acb030cf611e466a50678b1e153c05a906720d72b7c834c3791ead419e2c7854f1e563d5a05ac0b515ae2d141c08efb0c1e2c0420c8e0b1eb62d02832c68b0fe1418e2da9061944215aa829c1350b4502d605a8efa9f9b06ac2dc4fbf9132235a63ac4b30e8128860b980b901d502d605a830f073a31d456f8b63081228827d8c929126928863098b390c1e2c241b38a21122624545c48c4306b21ff41178b5698eb183c05a8c7515c20e047058b0b16b210647adc6eb045e200c5c58f2898eb184c307830f073a3d6c56a8f2b1442382c4898c35159e2b6c5c489d908322e0463a83589eb7183c1c08f5b10061bac2048fb11c162cd27d8c30f073a17b45108d950b6a16cc2b3856b122604bc2798173124e0e945b483cb00ba327c4194f5b8c1e0c3c1ce89cf139a24545c48a211c162bfc7ad8b34944317b46ca85670ad616d42d980c502e602e40a8845309e60cd4045807d0796135c3b7883283c70c3c7e640f98ef620ca05ac1e3168e2d1477d8b230b0a2c8c5108b310c36187456b8fbf167e150c1c08a971446297c1878fb11006273c4e689d912762e243338409107a1e0c7e38b410f2219d4363867316f2228c1ac8879117604e406480f901693f1e37a8c969a830c3c19a83a5074603240ca8fc69443163c580841915ae0e0454b8a5f061e0f347308d1b13fe35045108b3e83c7078c77d8fff8c262c842c08b389ff71da44194fcd87aa3a72787c4ed10f5078e1ce81e31dce3c3c2c08afc83c73f347fd86170c32078c30b86190b1e1604584841906ce2e041e68ffea09b1da435d4ffb8b06161c5954d1f861e0f5468f4fd7861e3fea7e6cadf181716045694a5184ee1d0a0f1cb2d151e295c59583811fad00160f1800515f229445768aeb0b864132528c00503c62be4576858f181629444f989f11b163144494905315ca17642eb8fcca0b70f6440d82a707453f3620c83151506283c3fb8d9d101e416c1b18d1507a20d6c4608fcd1cc5416e1ec881b0eb21c145774a51800a078c57c8c0b15da416452850578eb227227a8c3151ea136b6204904a94a32b9420c8ee71702294462887f71b5a40f2605c00503c62be46058ae920ae27cc4f88c7918a223c42de905aa0bb161c55a505b95ea416c5668fa30dda417282dcacd0c1e3e6c375905aa0af00140f1905715f1417e1d183a7063a04f282dce0b15e1415e57a905b13ca314463c9056a0bb409c5775057959a2b9479583150832200c62186eb20ad416e57688f120b3191477d50578ffa2bc282ac6e50dda1bac5778f4915e1413682689f120a73144478504d95d62bb47dcc6131df5302e80c8af518163ee2528c81d10320f641ed8a509f73406457a84091f72314481e504b87a2410e0df8438a07b1fdc572831518853ee67dc8aec9f7b2a1400a8019002e25da528caed0fee185c30c874b1506292c50787831f7a2de443d87570ea62bbc57987050cfa29443f84fbd8f061e443c68af115e61a0c37c8c969f73174c4784faf9e522b92002c1e3000a3ebc571837915c60f5c78b8dd51f722cbc4f28c79122e364452681f716a63ef47b78b649f7b200c37286eb207a2d6a7dccfb916913ebe00281e31f7a0de47d74e9b8ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x258c50a82030dd20f841178bf90665435e33480130022003c86b896304061ba45fd89bea1af38cc50e87ed0616004c008800f07260f8419a891713ca431c2de85c90ba6255c51286210b6a422c64750d587222822869c12d025206840e450d1834a0492867ce330c0943363d2808ea1970344864c46508c62e3a863c0130022003c47889610642344c4bb50c591b6277a861c5230b7143063f6880e834b06940e450bf8eb20f8c4114ddd840a377285ec76d0ed601b285dc0e7069542e603480670f0142de38884b0a16b0fd41fb806c97eb20bc41683f507ee2fd2672c82f105a1adc0c18ce4a16738ac3f450b1828e16e2857c177078d42b63f683c307920aec20050ab87860aec1e450a985ae076414050a79b960f1c1768eaca14b086c35b50a387c20de4101909ca143199c84fd0750d3d42764c989170d42426e3f28332a133138402350979532005c00a89b0a12b19bc18888dc973f1a0c5cf509387ce1d6440d50918cde0c4449d508f807621ec843508d9712236c1ad83590ce603cc07a8bc0a117069c08150898d0a1a1c4bd50878a2a066c5bc508586b60b741ae5083818e0c4c19a4c638ad615b40c18c62a1031c3c83fc04909593c163f78f04a0fb1bb4401507b802e006401f50798c3632da48dc381123541de3cb86daa0eb117c2b3507388f635a2838c61b107541ae22f88a0a0d321bc41650678b0a2b0282ac5430b45414605b80eaa093273c401504390de20c2820c55d06692f265e48334a07b074c1518282a073075c1045035832a0b6c5bc50298ce62372811c9df12221682810c90f13d53ffe09c813501a934461bd8d109fe7178c2b54feb8c5a18a47f24fe98406096262cc77d18b134be80182031535223e697809d0142223c3324fc78bee15aa7a0c66b11b522762a1830f019204e444e4f39861e0f547a04b69879620c24f1c67b1f8d09367b1883e800b278c57c8acd15da3ce40028fe90c1e184c30c861715d61fdc2048a831496093441e8575091e2bc43c2879115e62de45b48c51207a0db45724b699506283c1ce88f11fc616f42eb85d30b6616d443d8ae909960a7c5b4856a9fd310245768acd049a20fa7d7c64b087109461c28dac849b27c462888f10ba62ba42eb85bd07a2206c7f189f9111a27cc6c38d8b132610245418a0f0e22409c57785671a6e1d6422f8af310f609447d78af10dd219a481586cd0496093421b4faf8e221e5c7d7425188122a0c52587831f5e2bc43c7879120562de40dc843904a210ea7d7c7f514721a0c36d8363044e3eba7f1c5d907b62072002cf39102a21cc0024fd785aa0b7c12d4fd58562206a7e6c7070cfa328279cc9e3000a2bdc4358f389f7f16f46ab4fa5863a0e927cac3851eaf06fc21e4f3993c62bdc5768af51e7216045744f498cea08ac3664f3993c62bd45668f3915de1bb44f18af915da2b341ce8f2b08123e8c401860f0c2627345758b89185217b42da85b31c1620f42b3845309e62bc446c878316d21e1451080db0ef62bcc7f489770fd63fca79cc9e315f22b340028af515da409c2f6882515d641543098fa29ddf102482149e3816a2b8c4f183791ddd36de6db864c9ddf2b8c7ab8b6507ae2d2479c8b530406293448c8c35122a26544f589351baa206c777874b1e922b2c803904a9e932d242e98b2f0b7a28f4827856701b6117c8158b5b0fea1e5c34187f116ea1d0c0f88a549e732d2479c8c3513d637542de85d3204e2cba79ccae307ae2d245fe8f39165e174c6ea89e513d6362c4468f489e730f5c79c4f49961a3d242028fa49ee721ec0dc82fd16f13d76443864c9eaf2d241c085811eb9278e05a800516ce21ac4f14f499f2a2b8a6ecc1bf01a9278e05a8b4916ca278c6a0c581165d2eee2c38b4893c702d45718b6507022d9c1e6891b16a61dcc5dd89cf122a278a5ddc8030dca1bac7a48b5a93c72b8c5b28381079a246c79c8b52914303142b743d3814a03da1bfc1f7177502d61878005016a0f4c52f8a23152e2b5c4358b4707ae10241bc88a11646278c41f8c6f107a37641bf8d4113ca277c4f58917124e22347f383a508720654730cfbf038135062048a23152e278c41e837907ae297c6ea881b0b921d2c73089ff17fa2cfc0fb87052071278e1bc83d7061e27cc4f889f9122e3144494888d1fce37541d284390b92176c0c4902091430de420483d70a9e350430788a11912278c0788c77160135061bc840907ae0c3c41f89f313e2245c628905086ff0f5c187837f1f9a244c61a892713d60e946ea81950b92408a0f0c1e12069278e18785bd0b2615ac1d280c52091267e48b833487a70c3c6a083d713c629fc5238f5715a6174c6ea89e513be245c4938c290812267c1d283a3107e31bc41e819505b62de44618feb07a53d5e4f18d4107ae02d41878409133e3d5c41f860f191203c4567836506b631dc5c48647126610e27abc54f1fd63d5a7aacc51123d278e6a083d7016a0c3c7aa8409133e3f5c2e98dd513ca277c4f58d8b124e30a444683a5107e31bc41e81951faa3dcc04b89e3150d3f5e4cf904116413f5601b803906c2293a7b9c30f13be249c1d182db074a279448b8f7300f622645bc88fd118e40a42a39013027a07e47a04c9d993a37527e6c37f1a213ece64e83349eab35041eb830f0a9e3ecc309861908123f341bc8fe31faa) (ReplayFast.packedGroup 6 0x3fc28f8662940b2814017802d024a15f40e1852882472984504812321993c6650a806500c2004c008800f0806101442d885912c218bc31886251e31441e1498423079144161f0840f061a0d944f989f92207245c6c5888d06660d64125910187c210da7acc3df1eb134761b284051a39023e177808f0f5e0a6287fc903060143f6019802d0e2a2f3a87dc83f18de2612530c0130022003c530898d1fe338cc7f850f981e230fa28fc51f011d29860098011001e2984512858321c928365068a249e333c6404782ef079143de0da865e94c31c4453050f58d7243ce3f5880aa1e33ecc40d50ef8f460bac36d50ed8f16227a7a0c03300621b943758f40884310841ad90eb833220fa7ecc7571fb2439e2748818a1b7029c09d50cf884203d41ad508d8b0e25d281ac44509813fc62c28a1c9e8333d45164e518026004400787eb0ff225bc712c03300621b9437386b914512fe62038ff094b310747504165887a059421b433d90c6215a16fc7ed0af101960098011001e019416f89b910de0cf451247b9840a0f7419942df8026004400790e51c4a2fe44ec888d139a2e2461489cf125224546288a590f7228f40098011001e0c2c50189fd004639444b0832112ee28541f08d1316fe103c1ad8359066610e40b385db107a31bc0c582df05622252728ca0313fa008c20483d11bd623c482d8c6f074a0e8c21c81670bb621ec81a4e2597f2273461487b9147a004c008800f199e26fa5fcc33d144a29640098011001e2fe46f2c98d1006358e3728a618a82379252cc0130022003c5fc898d06e226fa518c41f1d4a20f219ec0130022003c19e4a1985261d0a506c0130022003c2de85d31b2a00823dcc065001e00440098869144a0cf65fc832b931a160487240659c4a283451e80130022003c4e78c5100ca26e43dc87ed10b2215c0d880130022003c31586350c7a298404788f11c722582032ca590f721fb45068a3d10b2215c0d8806100ca18ac31a863d011e38e4195833d219e20c2506c7b914b20d8c0098011001e1fbc5018033004600c471289cf13aa273462889a7178630a45c48e51141a28a435c86bb0e121bc43a587610ee6258c4b78a311372351433887850e52206c40c83e3107608b46a4883d07ca138c8474a0d94b20d8c0098011001e38944e68b891852273c628830b140627f4019802f141a2854207835b1ac60c8450c8efd170231bc0cc8ea516f222a44de8f41004215bc87385bd11e226e27a0c36317123a941ac89fd00260044011800f211a258c11782290f26404c7a0508d86c6280c4fe80130022008c00786fd071a25bc4ba8231202642326b1ca5917f2358a506c0130022003c4df8013001e00443f687b90fde296471289cd1712436c36d896f13b222346148363061600b4018840f06b60d641178a0d04de0be421e81b501e22fe43f6802f005a04941cc83210af243a63078efca1c706d4078802f005a042c0928a08a1b70d8c18590da9ca3004c008800f17f226343f6830b0fde1b947288a290dce28b436d90db844e2854863c40f06b138963dc8a5906c6004c008800f17f226343f788030dca394451486e7218d1ee652c8363002600440078bf9131a00cc01787b910061b946f2856d143a16042a08a248f731ee451e8783139a30a46718a148f731e0c52c8363002600440078bf9131a1fb43f7803300621e7c3d387a50f3225bc0478a310ce21ee435d8a290dce200c4ea8bc30d9611fc31f8e2510b51ee63dc87bd1bcb00cc01684b094b3004c008800f14b243925e7c541096129662a780130022003c5fc898d14b225dc019802d06fa37941e583e1079a26e44b0882f0ec61dcc50a8a3114522f3c51e90db10061b9437384ad091e28b286dc40f0fde2734614883d1a4a1e0c863d0171459354e37682031aa6200a633c1b118cd2f3e417876310621fb403180111c720a645e7808f084a216c633c1ab07892f3e0308065179e319c31c8604824700bc01681c3035a048a6f2c011001e004c52c89771bca28f40098011001e2fe44c687ed140a00cc017802d0b0a16045048a250a8204b4755862b0952070c29488569bcb004c008800f17f226341be8585141226fc185840f005e00b46f24a59802600440078bf9131a0c2c0318061005e00b41908a59142a0f2c86390db147a0ffc871837121ce28742c28a091bcb04b409481b501e23792873c033005e004c008800f0ade17b42fb89570c262892872ce330041438e0098011001e2fe44c68a15061600bc01683711dfa27cc4fc8d8b111a0d6c21c80f1036a048c0858974a1b7438c3158a2521ca436c50450e5802600440078bf90b0e2632871c7ed10b6215c3d387a51c7a023a866c7a72199431e50a832114321fb42018419147a216442d87a70f4a18fc0474bf997f2284419090c714b2438c031806110d60ffa871d0c7218143867d690df91be081a86ec6d921af1b7c3d18240a18f431c4048ca4a18f1fb440588711c6628743f6880b17f2284450a8321143210140098011001e0d8c1858a2510d621944dc8a3d0ba6310c62890c697f3004c008800f17f226e443590d6a1b70184017802d21a54366336866f10e9435e3f68c8297f31c443f68bf906c620425fcc7ef1ca228a47198a1d0fda0c2c019802d0026004400784ad102211fc247896f0cd2435c0678a090726)) (q (ReplayFast.packedGroup 6 0x1b25cec00f17391dbe007876e9743003c5d050d5830605dc1e250cd89e61352834c17502a141362fb90689d8b003c762504185720a5a7f8c17702a5396e1b5830d1cb6200a7b8c0211e8316044d84f198d061fe43714ee386960d3c1c782209d8b1fb47804e518ffa1b8a719c863105936561f08822840319a41008d951c4a38ca6cacbf313923652719cf8316f2095c156887a9c4b08b480086cc840308046cac1fb171d358e18689be9a8707f41888336993b32745fe4d358d061eb450c4b698f52216251ec48f095928d61ee8205067528a62a084a8944b06ec066816e943b0f3418789c6942b0f942e7881c9423187441f4a0d8f0a20f2504c2f90fb5280e209889492af16cc295874085a31ebc31c885e811f06340c7883e80cb217c3df885a80c3206c019cc51126900c6189893a805b0b74016402f83b60744199402d85a210da011c67d2099004e18c8547127500460528b8e801f003c0088013005a284450a8033062a25845b489b9145201940178031011e28f42078023144a0d341a78a0d079620744f289eb18f222345048439146a06fc86a4023805a2844032802f00620d3c1e58a15011e28f4207800f0022004c019831512c22da44dc8a29004620744f289df13d631e4614888d141220fc21c8a350c1e06d44388c40804700b45088065005e00c41a783cb069a28540078011002600cc18a896116d226e42de8d95143a17244ab8023146a0e4443886210026003c0088a15062a2584030865f038e27f60a685b48047003c0088013005a284450a8033062a25845b489b90b7a365450e85db0bba023c51e840f1452280c4fe80231412273c4e689d918a230a4446881b107a31bc41f8439086e0b540c782ad1129023e0078011002600b45088a1500660c544b08b6913721f945148061011e16f46ca8a1d0ba6172451289570c4a358c1e58e25131a28244ea89d91786223469a840306a621a462b8f1910ba25bc7288d429c4b1fcc4338cdf10b6197c21281c69a6b189469a4d63805a2844032802f00620d3a69aca29087206d4434865e96d301940178031145b0fbc1a7408f8026004400790e5005a2844032802f0062358c69a8a25145200b45088a1500ca00bc01889e513d6362c63c888d141228d4516834f16d20f2c047835e9ac7003c0098011145200b45088065005e00c471289e518f2282451a8d63069938960168a1100ca00bc0188d35903a0f2c1a74033805a284450a8065005e004c008800f006200cc20289611a6a0d3c1e583ef1372283440e8d35005a284400780130022019401780311c662874512834d1452279463c8a09146a358e1c8858312e934d650a8033081e28f44348033142a103c51e84031d5528b650a840f147a1fcc4338f18806700cc514c02d142201941b18ee2806700b45088065005e004c008800f006228b448f89231b1638ac6458969178624dc4ec8a09146a0d341a7838f07220f2c4b18975087210dc17e82ff036e06fc0dd8a2516d221c46b18c4b12de00cc514866921ca280c4fe80230d9e1b3428b8b7910f61194815869f03f613b4809810f0ac500ce01980310e0a43d2516c0130022003c69a893718f228b44c68a09805a2844032802f002600440078031069a3fc4504838d12c6200c3768f41145128b650a835906b603c40168a1100ca00bc0098011001e00c41a6838f12c608bc6018a2c9bcb172440e4d3f90d6312a69aca1506b600b45088065005e00c41a783cb011d2da60168a11142a019401780130022003c018834d071e258c1178a2d14c321c46254a0587ba3dc2444c3dd06660aa615484368657174c6ea402d80260044007802d21c904662e98d12805b004c008800f023226e46cf802d144a004c008800f1111046650a832b147a103c01683e1141a207463b89eb111a0462444c5811319195e44b88e304110d5e28a86ca865700b451280130022003c727832a823328541b2808fa1c610e2031c30d06ca27944f589171b1622341998d3f06ad00b60318061065a04642008657147a1fec3158a61141200b44448a1500ca018c0098011001e100c20289610782023c42f402d805e00b40e180ff0249222650a830d06ca003c0088013023226e41f08657147a30fc078835b18ee247c2de89151b2a410450e4657801e0044009811913720f845308a09142a0c341b28a0313fa00bc016840f0cae0d6c0788125036a10e449b8933122e30a419a883d18de10840528f328caf0f8450189fd0046247c6c58c51122a24dc4f98b7f1a260ccc8808439107e20f463782b109da059c16a818f112904665308a09142a0c341b2802f005a046451e840f140a183c5b48657199e22240924b69823228f4502860f142a103c5308a09061a0d94017802d199e27cc4fc8d8b111a0d6c0788125036a194c5b48438940b21bc50a8119147a103c5308a09001e004c008830d06ca00bc0168a050fd61fdc3fe898d12de389440189cd13b230a45c4888d1a4a0d6c4bd80f1024a06d421c83cb1d89281650a8119147a103c5308a09001e004c008830d06ca2814078835b124638ac5e189d90aea11fc247896f1bca01940098011001e203c1c9880b0fe2258c37286671a6928165308a09005e00b4094832d194a43f41cb451f85261d22091c2f5085d04665308a090ff618ac431885710b60bd40918a050232) (ReplayFast.packedGroup 6 0x2aa439a8db498030ab421b4bdf90c620c239ac84b0fd6249422a856b17be1a2c49880b70af61cd454e808100fe01f4425856b124a11545ef868b126203847de86671bf22aa43418aa10dce117c06d8a7d0706200c4e78c8b0d46080c540805d044a027c04d847f0932340c113826e97bf2a945ef8735153a37e455480a1013612bc2478aa10dce11fc6008bc313aa386a600c735153a37e455486e708b22ab433380a1013e35243658ab10f0621843ef4bdf909615ac4928df915521fac37284990af615d405b871515022f7c4ca89d510060e041c58c8715092f7e492845f0e6a2a7422c8aad1096199c03e80810d3e1a8c3a58203105a20cc5ca8a8510de19041f78e40924b212c2b3487788063b3239ac67b0cfa116455687070142027c03f80810ee61f6c3f088610f6d1b560db843888b3212c22c46a9829e0f1a22ccdf915521fac050809f013a026c354865d15321b542c08587152229f48138e0b0aea15e42b380db153a2a8423f84590932045c54489311b8a07ac68182751ad51b56354809d0142197454c8df9155215ac6da46ab8e9a1a82354c7350d52028404f807f01021b5454e867b0e0e1aac43b46d5924a2a6439a8aa51bf22aa440a805d00be1a3c3a687810daa455c6fc8aa9132a27542c088031c5a2a42492c735154a37e455486a91562183c40a807f00fa0174040805f0c42223c79b8925204e2a743c0874d1c261b544018bcb21411b566fc8aa90142027c04d86e50dce1f6c25786d5154124966fc8aa9154a2a442a185c90fde161453e8c0117be24945508785107627c4628881d11e20f2c8938a8c98032a9440a87ef0fd6027404d807f00fa017402d808100360a6407e812501b230047488fbd08022a841e38d171e9d1cd66fc8aa90d0619f45508a9d0dce1cd444786a9156237e4554860f1c2635f64018d7d13991cd635486890d1624c43f580a1013e2a6478a91450ace15ac05c80b70b7215ec39a873909321f6a8a2cdf91b6a2aa2354cdf915522054354874b228a2a843558a9d0dce450c54c914d103227944c99157a14236d2355c0a101361c1c35584b0a28b017402f86830cf61e02354c6a922862a648a28df91b4d454e4ad8098a29b01fc03e80810c6a18ac79b85c315311aa63158a9900fa01fc04086351e6e170c22a845f0fd6017c8a686e50d522a748aa84990df615ac2bd80b712621a2c552874d22923bca8a6c0a1013e1f6c42487e09c1f0f2c19d4df99096454c5488567229a028404f807f010221946fc8a9d0cf619f435486ab10ed37e68a6887115322194558886b155a212c8a98a910ad61fac388881106c6455c5ef8e0f1bf1455e3f5805f1096454c548856708aa1a3c388881106c645344388a9910ca2ac44358aad0ad6028404f807f00ba02048ab8df912621a2c3c088769bf32ab403f807d0102036c0708a7d1f7a06fc1f08b7f1bf245660198438a2af1fac050809f00fa02043a5874d0fb62a9439c868b126202e405b85b90c8215e28a9c0a10136017c2a79153216e455622a847ca2a719f433d914d0142027c04d807f0102219438287b70fb61aac85b5151829e16e28a7cd89107945363f58c829b7f028404f874b0e9a36fa8a5c799154945264ca89e71031451e7278ab0a28b159c548514390d2223a370c7eb0dc14506073856aa27f1a8c3f28336a27b115c3a0513b87de39da5b4c7f916d144e657d8b1f12422c6289bcfb1074544d614a8746a25b0d341a4817f225944ce190834922630fac1f6806ca25f0c8c340834d06921adc35c817f0a0244b6164806ca2571fb41e183c903060aec0365129871e0e44025512787820f1c201812f1086449682a9123921a27da890c6810d753fae281818300d93ea62a48fa89d731ff42478c03202e1b8476a80fd0d0e01022bec5410df62a243fe848f1d7244848918feb224a11f41fe8501224e44a4889862d0cba06842be51298f4218a429651278f461b8417287daa24b2a2437d848f0a823ae47f591230ffa300c70581af0c52444c29989bf016e15aa891d12115121bec24785411d723fac27f8cfb0bf2300c705806d035e19443149113060633e2890ca890df6123c2a08eb91fd612bc3fe867b13c633ac36f87a3222618b42be80ff0202012c11d803c9fd71ff400f84551daa15d436f87a31fd5447e88d85fd04d6327c88ec3f1105d446e418882d07e6327a88cc76f07ee20c288bc993122e426c3515115847a1b6a889ca89002e005400c89bea223382c60181af0205402e80586451039402e4f5888d2015443e19183251d89443641e8c6f011e0b545bc4e49963a39245854f05864a1a0c3f6832314aa0c8478284570db21b8c885c6fd0481442601580290d4d43f602c89b50eb543d634a909aa1cb03840748152a187430c2da50e3861a2fd61b28358801f003c5fa50b5801e42d27f5c00f1fd541ee007907a98b3003c62c50bd801e42f27e1c00f1f8533960078ce498c7003c6314e5f801e397a7f2c00f1fc93c360078f0c9ccf003c7334085801e0212785c00f1e1529260078a488107003c041403f801e00fa043c00f010d010600780409e03003c7804043801e010a52ac00f14a93c860078f20970f003c5c34e59801e3962656c00f195909ae007826a9d63003c7584cff801e33fa64fc00f193d2e8e0078ba297c7003c5f1406d801e))) (q (q (ReplayFast.packedGroup 6 0x87c7e9405f80be2ac43cf807f00be2ac43fc845906fe2a743f881ef17231bc436d41ef83de0902542ca8d1c420f5c2dc8e311509017e4c58aa915022a241ba8803139e314440c807d00fe020439a8a990b863cdc2de8aa915022a241ba8803139a30a41bf8a9d0de230241bf8a9d17221bc4040805f1076183c3fe89c51a9d302641b8735102a028404f878310e61f7a4c5c37f1c022a721bfce7706fe2ac44c588611811321e0f3822098132aa46438a7d228e2ab4604807f00fa02047de83e11552330438a8a810406396c5444cf7852a1d0a604cc0919822aa46438a7d00fe01f40408e1b139e31448a38b7f1f7930261bf8ab10142027c3a5874d22961f6a4c5caa906fe2ac460486e5131633da604caa9190e29f46048dbf228f1cd454c858110964504548514381ce0d3a6dfcaad1b7e01fc03e80811f7a386c851c9cf213f31445bf4f6187c2428c782c9e5103530266048aa89daf006c0774d47880a351a709c38d01ce3afa604c37f1562384c55086fb1811384e1bf8ab110961cd454c845900fe01f404086bf0b022a443fd8e13106238443f8856b132e0f2c1858cab018a30d47de837d066936fe1bf8dbf1561321e39a8a99190e39de1bf91469c8b1cd454c81bf06422a3454483d106de10148ac881a9c6311642698cab0fe138b621c843f05a60c02709ce1306fe2ac4430884b105a1d2c55086690142026c72384b11552117c718869e9c27212c1bf8ab110c220b43a58aa10cd21b9484f4cf786fe2ac434780a1013e1f7c3cc8cf69c2311ac2b34dfd861a0d726f0c66f03a21a8265fc7f90f3e32fa660caa90dce2a8437280a1013633026e7c791107a0b744ce4d1795521cd468b4da399161a7a6cbc01d01d535f66e0883c9ae3174c40c4d6b855a0acc21f4d5785560c024cec6690d99224e2e18d32911f0e1c83e437f95120dfc540836d133a338c550888f155241f44e68c291125338e20786690dd208bc8a786cc911f34fc447499d911e2a241bf8a8106da1e0c4ce89f318f241f45548ce31b462a82671c86b1bc126764258a8900fe01f439a8a9908b202046b98f37133a2a84671866b199e2a9430787fd0b6616d42698e130fe1338e4ce8aa1111e1e0c6d18aa915120dfc540836d0dda223c425807f00fa02046718fbd0406354c72d874b1aad338e03e807f01021cd454c8d731e6e333c30787fd1c59267603e807f01021cd454c8a891ae63cdc447878306fe2a041b6840f106e10bc22c8785045e2a946f0876310d61d043a18aa909a6338c6be89cd1712438c7948a8518d22a32447ca8906fe2a042078735106e028404f8aad111e35ac3a6899d154935ae4478aad06fe2a04544840f00fe20dc03e842f1ad62a146b88aa50cd6365c41e89f118a2269c40d872b07960f4413b8e771519365e41b87350142027c3c187850fb61f7455086f910e535c639a8a8906fe2a04447840f106e028404f899d933a1f6c3ee871110e5223e5568a8906fe2a041b6840f0e6a2a643478a3f01220174500805f0e961e044ce888f1552338c4e789cd13b23144614888d1032206c7518ccf18de05b42eb864707c63d8421e488f95120dfc540874b1ad62a14207899d0142027c44787110fbd35ae1b68203061a0f846e78b7e911f01f403f80810e6a2a643a58d7f111e3cda4cec7830f2e20f455089f30cd21ba4117899c911f1eec6b5884b08b2016c00e84d30b661d242dc8ef7077a223a6b5c4591956223e3fb87f086ff2a2434784590142027c04d807f00ba017c44787831ad62aa438987df0fb621ac3a58781155a0dfc542838f04e635c41238f0517d535fe2e18cdb1ae50dfe207837f13ca2dfa6b8c09f013609d40f282729ad72a24447878306e2338c4e68b890ffe20dc6b58aa10f0a2a9438a8d709afb01f402d8d7d00360a540a84d7d80fe0174498814f052d35ce3098cce9ae31cd4050809f0fbe1f6c3b188729ad711643fe86fd0db6089c72290c699c7116440186e7202e2a82447ca890142026c4478aa906e2224c4f98c7910061b94708489399c62a22447ca89081e20f43898a89081e27cc3fb837f18622a121bfcd8b122e212c04f809b06ca0c34871888f044e2a44137837f0ad5223e6c58917013e026c1b2830d21c6089c137827303ee0e4c6cb8a7c8e6b223c6fe8d611ae62a44449809d014219748a18ab10c1e1cd42478aa11c6235f239ac88f1ae62a4444980a101021cd48138a9d1ad62ab422c809b00be12a476b84af08be13543728d710f921efc40189cf19161a7c3a68d7ea2bf059c21c515d818a0cd40738a84a2b70f84720c30d0669224e6b98a910bc6224a6f6c3e51af7177440e4d73a2862ac4050809d109619743078d7b1ad62ab46b9914315623904554809d0142212c32e807d00fe020439a8f370b92150c8ae8d6113e627c463c8c5122b6200c6898aa10dd637b28aec60f0142027404d812d025603142b88a89199e27cc254896b08be158a8adc0a10136358440186e51981455e1b8835ea28b168440c84b30e961d02893c215069d42863c8883c9e2b27cc41d4d739ae62aa4720c871111d38b622c85b50fe20c847104e138182388419389309bf30f4440d4dc587c610da6dac4d30b6530ae615883c8e6b028404e86210cb9116622c8aad0e6a2a646b5c86f111d345e2c08a98990f161c55447359bf2) (ReplayFast.packedGroup 6 0x6446751b18a02140c2b751af80b6086c85286b90a0244b28d6c7e506b946ae580822f168146a6340867b0485469e3f59176a34b21c4652513180b644c285dd0bb069a468e16291a183060ffa8cfc2c9058e0d428cecdad233700cc6fc48d39162234a8ccc5d31a65465e02d876f0e85407e02d8019203d465602d90b50ee639a28c9c5bb184a16cc8c8c1771bb9463e2bc8eb3816e040a4cbc1b11d6510ce1b3822f0dd219a410186a3131e265c5c488f3186a0d6412b8433066546363f687ef0dbe3b541798240a317016c2fa85f900d946266c4899ca30f17ac2dc51858e8e1d041778296a307016c00b8015003225828bec74122fa1d128c0c8b1117145fe02d87991e161d1442c917d8d1645ee1768296a2f3016c2f885f3216a3f0a88cc05b223220b28bbc05b08f2409c35a86b914da140c163806ca2eb148422b84d4981f1c0c6074ddd834e37728b9c65f0f9a19728b8c1f7059545be08a8179038d45b62e48818a2d7051c1e35169851a1d0a8b3c6e715e1459638a84aea2c718a48b0c48b0ae945763c28af284e71c541394d219a4204aa8a6c5410cb9239e3c186cb08fe37d246fc8e711bd452e1178231040d436e2d385a1032a436a8a3c3030fb944d62c28ab4a1330404041508b835a030a844c2a10601421e4f88b80a0f7106418a8360a0e703ec0415057800a2b9a820c81919b2333a807c2b706113f96058813a9fa737ac66c8df89f9f08ec1384f9d927627c44214dbb9b7634ca7c1c2c50781077e0ef82829e43345447a82809e3337e4783ccd91df53bce3c28ce29de319ac7784e9b95ce0c545724e7789ea135a722c3651a7938c686288189c432c541018ad094f329e45674e1b86ca0de45674e0d835a109a700c5bb0b6605dc0a84def80ce18326eec0bd02a132ae02d885b1956215a6e4cae5156a2b9c6dfc36f080a412a6dcc05b002a41ea6d9cb411b4f160c5614d619d362c8c2e48b309aa7126c24e85049a9f0ff42dd85b302ee13fc3064d4981fe15e2690c1c9039605e402481289a2f05fc2004cf380b6005c00c80151371330625684af09f211f2655c1ad0a5109ce024827299330bcc03ec05b00f902d619680b499271c647794c158ea23772370c7eb1e411b7602d817300d9181e37086dc8c07180c0348606816b20dc05a4c0980723e0a558c3811aa529d63f78a74955b28ac7ce4a1d86f22872502c37914092aa63ba907293931ba44e44aa58a563c1a550c6711a9127163fe89c4953b1ba482b4a998ff63262548c03b210d08fe343823e951b1a2c89a4a898f523c62540c4452131078615381e094fb0bac807492583ce410248ec0bd21151cd6341908888b3016c00b8015003225ba1bfccf30101027e2468f028103016c00a8019002e295203fc05b192501f600b8fe480b70dfc54e870700b60dfc54e8c15013d016e492808100fe01f448e8fbd06fe2a7439a8a9908b2016c1f0874b14fa1adc54881f70ba62a2465180ee94fb0dfc54e8459194128fe201883c926310647944925955a0dfc6f7491d86fe2a7439a8a99123a2aa47008a910b0629f41c88ed0923b1cd454c8587228e29f21b4c3e101df0d946d940bb864e1fc2050c31301a9017600d80ea80b7017454887351532369c02d87f708b21fc204fcd171521016e02e8a910e6a2a6402d8da681370f5c878405b8616017454887351532174c03f807d0102016c05d8329017e0c945468fbd15120f5c41089e5122e026c53e809d819e0da419a409b813a026c092405b86fe2a74382805b1c8a29f4031c3911ce1016e39a8a9900ba2a4448e805d00b603bc04f808100fe01f47de8a8115221cd454c85d3013a026c1f08d95024a2a241bf8a9d0142026c0788063080a2a34193893108da121c254409f810201fc03e89251f7a0dfc54e870d00ba2a4439a8a9907c22dfc4f28917013e0e4c48e409f8616027c04d827503ee0ccc1b28a88940318d42d9405d86fe2a7402e8e011551262e2078bf1199d24961bf8a9d0e1a027c04d898a80bb1cd454c805d1b71212e30b8cb680bb249402e837f153a2804107893101b635844254a01810201fc03e8a3f1f7a01741bf8a9d013e026c5008aa106fe2a741b18e0d1512200c1f0830d139e24548ae4a01954a0d8c425ca89010201fc03e8a3f1f7a0c341f08a0113ca212c7e74a01810201fc03e8a3f1f7a28042b54aa580ba0dfc54e809f01362a863848274947f249402e837f153a086c6558a3f150b039c1c6834c947f1cd46dc8a98924b0dfc4928a9c940316f46ca492588e624924c5c21b1a410aae1eb881a832f0e4c73840918ff21fc202eca8100ba262c6e48aa880bf103c871405d95021cd454c80911402262c554805f15422a2411783751006273c4ea89cd18a2222c5e18b8900ba28fc36786d1103620643f282ab0bae17641ae835910f6065c54287fb156128fe39a8a9915120dd440189cd1852275444589cf18a208bc51f809114021fec55888191d46206c2eb85d9055621ec542883b107a107c8434a85947e02443c8878f16f10aae15782ab04ad01764c58aa900be2a8439a8a9915022a241ba8803139a2e244ea8bc3139e3144117845900fe01f4040881b10321fc42de85c306163cdc1ac840300ba2a943388d450d9a2ac43c1914d10bd017622c87f1150a0dfc54e845900ba0ca419383211262)) (q (ReplayFast.packedGroup 6 0x2cfa93fc4f90fb931ae93f92c1002e4adc94392b518d54a1e34086b1256531ae3888c6aa2e30f845774e0996a62be45868ae316b63be4186836707c2271a636c211059531ae95b8e0921860ebc419927f1b8e16cc30781472582005c21182e705da100c22f86e50df64a94635914118d937ee1b88dfa98db1b9422f84750e2a01b48b8928698d731ac6368b6698d747f4958929f139a31ac77a4c6d98da4ac295bd27f25824adc00b52c183624afe0d485b4a56f4ad495b52bd93261a8a95dc58715954ae67b18250a56f0224704801b0ad64a6c86152b58d164a9a704c7071c114ace19382f1255f0a3c0fa52238846109400b4e099c1249fc00f847d07fa13e42d987110362005c1738423255e488a958d1fd10054abe41983af0b71488e91192a2a50b2d9c5a9928525554ab656c8b4b169a2c0c5068d8912414aae4478ae29c131c1c70452a9800a3e6c58d52a785ea0bb43a14e09803e11f41fe929d00d2006c7044417882e2cba952cca916c94a8e3ee92a18c4221ca94fc98f132a30a44ea883f10062d9294ec1b1035216da94dc17302a14a661878cbca52f19c4366529596822c5c5788cd515854a4e5948671164d4a468d58ad6a51f12642ba526da4da2c92946d26f25171a8c6498af304062b72944cb5d169e3bc45b1527fa4fe4a0a943d26f24ea32a4795926f1006273c4e68c8b18521a8c940883c99532d745a78b5716c628346548c92a50b2f2c77a5283811a022c2175037a06e2d72940cb4d0f0a2d2a93fc639170614846fa527d90d2196a93dcb6524b7496c5975275a4ea2d9a93cc6330b6549de18488730fb949d65b28ae316a63be45588af8a4e72d445ac8ae116162bdc219c30d086549c63438beaa4df385c5a68671169549b62e98b3ea4d716dc1d78832a4d30c345c647b38ff21eca933c7fd0af5499603684cb1e15498e19087430eca3ac48b5d13122d54986178842ea4bf17bc2b5525d96b2172459a425984060de412c4c278dce26746138802a4b716045a444178b0218845a44415882a105c5bc5259845a495e3c486cca4ab18b43149225802e48928f8d1f110612f461fa8bd0945b0c8451650c3a186371c2dc4fcf841a3f3a929c709235d49463d4885ea49f1fc41918325008549363f7834ca4971a0c3d48c96a4932dbc073856b09fe396485a9247842e0d4279fc1351e7d484e2479212a47b18fc91e52459c16300c31f863d1b713ae637d8eb8a4871a1c34289bea48321848fd523f81fa030a91ec63d00f948ee3158998a47319ec37a9176a46f0f5c1559235a0420e92919c7a710bd2ee63d38bb881d715b453680eaa46319442b34ce98f3e33a2917c493008548b61f08438a457326436f522989261b8a913c2e70fb9410e41691f12085489600a80191305488e29581b105ea005a910c7df0fae0b0c184521f91c6225a90ec4d32309486e2498495002a010a806c8f1074a16f480651f587a2412c8fa8934a43301b423d8566a42f1a1c342803ea42b314474552138e06181a908d18b0ad5483e2458576a4171e7446fc3050fb50b5e0e882d70546237a64acc950c9943b63c690ec905720ac905520d87de32c4905c34b01c6327a904c7d30f920b2a903c22f160548162b5856702fe140403652038b6a16cc0a384cb00d93c3e1f0802d086e0ccc444824b11bf08dc46f82088023103c363867300210ab61f0893713ca27cc880843916fe344c156910d02ce3c3a648cc91066548063fb85749d5f0fc47574bdf8bee2f7a8ffc8631d5547f61c48371156d47ee68591f123f320bc41685ff216900461f08365061a20f44f989f113f2245c6c58c51111a0d641ad8d1316fe222419a802f02d613b4008429b85760a6a8fbc20f0d7138563c28e151a8947d66288c22a3e720c441691f18ef242d28f7c9ff0cd231828f6c291002d47ae0da8e12a3d319743e8865ea3cf0f1c0d4815287e70fcc8f2c3f100d9478e418882d07e631628f0c4b71129477e1f88e58a3bb218488d4daf869236bc1a7511f90de447a5f2c66b1a6e1d345f24d0f907a31bc6874c0185663002154c2af0551476e1b683170452431a8ecc9291cc5475e0a9806d03520fc414483c0a2f70eec8bd51d586c60d3479551d38f361e7400a51d1a3a21a243458962a3a31d043a382ef0f36407a8e7c7eb16f9473606d856aa397472c56c86eb1695472e37386ed15b53fae5a886ed15c1016e02d8feaa253016c894512b80b644aa896c05b225944ce02d9132a23f016c88f511b80b6446a897c05b225d003e02d800ea16b016c85a4c5980b6316285ec05b21793f0e02d8fc299cb016c6724c6380b6318a72fc05b1cbd3c3602d8f0c9ccf016c7334f0b80b63c2a00bc05b002d005602d80148033016c00c4e5980b63962656c05b195909ae02d826a9d63016c7584dab80b636aa685c05b1a1533fe02d8cfe993f016c64f4ba380b62e8a5f1c05b17c5012e02d804a8a53016c294406d80b601b25cec05b17391dbe02d876e9743016c5d04ff1878e0f040d48ff0a39315142a38bc0971b1bac1178b8d1005471e373820517e60acc19951c580b601f400a8019002e010c30351c38cd21b9c34f51c18ec61d128dfc05b0bde17ac03651bd81ce46ee0be856a8d5719ac35551b9858a0892841c37b210546de4348eaaa36b016c85a882f23670b1c1a748cf80b6) (ReplayFast.packedGroup 6 0x183c9a1926f19f611f41fe934700d216e49528ef11dee377440180b906c604a2944d2891006273c4e68c8b185220ec940934126714a169428b64a68f2d9493a9141082d4d0e9a18b65268b4aec5a45343a54a3bc478e8802a6831e146498b58a67f2d14563858316553bc64e789cd191630a498b883f251e10647784ef596a62d845b38ef516ee34ca98bcb1d16b22d7c585878517013bc67788b14a51f4a3c5814ef19de22c62947cb071e363ba289cd139263a47562d9931707f944e69798d4f0df61c547ad926f08be1b9494787ed262e16f42b28e5313ca277c4c98d8718f230a477a913923aa4a046f5533d88122c7299dc7851bd54ce62048b18a54b2c6c584841925494cde1018af6a66b17b467d5329802a054298ec5e319f53d6e58e8b6315c22c2c1ba84051eb5475664986a316ba2b740fb91d520f94c5e2d98aa50116371a3e9c7d305ed4c165ae92fb965247362c08b429ca7473440e8d331ca5263e58e8b4715ee335456448059b922bb23e1c6230a590ebe38883ae885b0c8498e43afa62e10b497d929d131e1ac440287c317460fc4951801908a2114c31983aea5470bb417382ca8f87263c358842d262e4bec94e845108a6201427f92a30bd201b498283af8b760eec1d782cb0faa1f0a951c98f100a13fc216931708a6114497d929d08e64a8c21193290032147429c85bb02ee183297dc45508a61d1c9538b75077616ec0d892faa6671ff42ba498fa62e11ac4c7530196060dac57752a390e64c04217498fa62e1154229842d100a4a8c5d1898f26370a343a3498fa54610b44028ba30bce1c5437d84a1262e1144229845f07e24ca4372931b08060bb417382cb03ee263c998cb4f16ca2d7456f8b57265f3bcc584498fa4de496c95686a3131e265461489d525fe223c995c58115ad4a8e40284ff0df610b498b845308a2128499487150b7a117c37292a31a9e16ec2f483bb00da2e4c99547c3a4120b2c91387c3265b14b400c532b875e0eec20192a5250a49bc201931b255a0b9c16581f70d46263c4ca8bf713aa279c96b888f1a662b72951c42d262e114c22884a1265206c431992a300314ca62118425003218e43d2852ca53b06c494e53278ffa4c963f8932386520c9c780532196aa2b749348b06a63f273c946cc8b25194c5e40284a109324bcc98b85ed0bc621cc913931aa63b0c9c11152f78fde1a2c97b531b885e06b40d88576a63318d421885291bd129761908a5ca62f201498ac70719f54c4e0d68db8a5f30f4497c8dd4a62316ac42a8740a61f0dd45c6530d8fe23b841928082a5cf007426992e6a617001458f530996924c1e7cc8b2ea60b188c328864f244e0062981c5e900d94c062509226a5ff2ca45978a0d164d4bf60c08183069d10b6383842ca5f714ac00c52f9a0420e8a97bc0c301053d6e58e8b0b16b22d8c7ad8ae0a39b23c458a442d893210b4218c7fb0c6a15d2216c42d100a47340d885ab25ca10c28e6c42d093215d42bb87eb035a4a9c218442d8e224bdc0d88805239a178c25085ed25e610b4439922785ea489a97bc805093247342f792f325ea15dc6e381ad011a10c297ac5771bba16ea979c635093237d294ec08b0352371c2dd51cd900a0ff42508cfb003a47342dd929d08514a8e17382f525454b9e8e685baa53b06c442688550c72489c00c51cd82ee06a40a84c6b8f860b2a402c70710092976898834e900b29749608805085d297631a8a5c900b4a74960880518d64a9c97387eb093247342b58eb30af54bc68828cce94bb29744028c6b25df36d45d992ed807e010c2bb52eb86e2200a94eca5d100a31ac1fe929d22a216cc97392e90a56006401080870e22233c3108581212d4ba63a283bb0b714b9e17a8b75010929763838a5c981b303400a4a5d94ba4b042188a5d18d620149608b8500324b6600a926b9b72010c6124aa5a4d616d252ecc6b100a297417a92a716ea1fac042849925b215aa52ec3fd253a4b9452e85b3154a14ac8aa806b22f929761fe8a5d0b714b9617a8f2722f94b8e6c48a0ca5c33dc44c652df802a148c8a852dd97664b442d94f0f805e3c3a96dc56b0fee4b6605b857a9b530c946d452d796be2c2c5ac892115c144e658b913915a120163838804a5ab2c6c57a830f0749306e18783cd07492e0e60d8a16940302342134805970631ac861814f25a216cc1d7883307724b04500842f02460b9c4028084a5a71e1442152bda57a27ca968cdc708a6021a7d8c3a51f623bba967ce2115cd45768ae8af0a59b2c341b58af8a5734ae477d52cb96be1e145ac5279871a0d2a5c1cb83218606a4935d2c70ad52e0e93c83fd170649ac416884d25964a742174b83a5961c445c183fd253a100c22f86e5259a183c3198015119e1c549448387203d4b361fe85b297070ff494e8499170636e461252cba4f20ff463582f508460b9c2dc85b3029e0ebc1dc808510662012962c37d06ca2c22402c45509421f7440292a0a53f0dc457e5289a53e3bd441f89f318f2200c9444805900a1fc293cd2c507fa4a74965927914b94b2e1fe85b894bb006400a8a5d08f94b268348832a58b0ff496285b30852213441652c587fa4b142d952c781724a6a962c2e705ea12843ee8711109a4a8a961c58315714ade5968581168d3bd677a8b66a56b2c7457b89ff15c14ace59292878b02))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec44c689831e5642343a14f118b720ed43a346b1864e1ac2635c63b0652053c88392de97af1c54383838b1e2a03ec901828d0b6a05342d984d10df60ebc22f86e517ae0f0465d842d18d52f5e5d98bd7058a4d343458e671e22005a9a6c98d12ee25944b789631f36080c9a64f8786121f7278ac7151f0e03ec9d18fab0b72051c37d92f30e0e0e2c37288330c1e117c1e583f100da11d4954939d15ea2d7456f8b4f1e2a2d5a9cecf9b139e322c9378f9f273a4574351820327572b6c3c28adc9f0f1c547c3527596a62d849cf8b669f0f4bcc383838b01f64e8c7d58c0b0df63e1c19383af0dca49d41e08e8d13a607cc31992aea4eb49bc93a860f08be0f2c9ce93a916ba4e7c5b153a38df64bcc07d8f87064e1c1c937838b075e117c37293a30e2a0a241e083cb07e24cdc93a53a99f36273c645926f273a4a2c97086a2a66f49f4939939f266d4e9e59793a58b0a2b2a9d1c5b30b6a13cc0a3806ca743103c5834f878df603ec1c586e525ba183c7d59151131a25dc4b7897b274218d47c38982a7430dac4df53818702388a99bcb5d169a2bcc56e8b070406396a98ac5270a561b8a982cb5315c62be42198b0c9e2b080c1bc8785222e3c52970d33715c14ab62078b049d0f269c39546b1852a0f221c5c0fb075e0c84358838b09fe15948df91311d0e29721c5c711071549f6581840f255942363c18e2292eb11ec52e438b81f61ac41d791410ad603a4070838b08ea0c84898806d07820a244c6908d13610e2e35880fb075e1bec2b580e101d2450419086e5094211d438a927d226201b41e0828d051226344bd92dd12ea25bc4b189830c1e0e2c7c346b1a62a1c4435852d18ba62ca2358c6fb0e0e03ec65883af0d624544190845f0dca4e0438a92e1151a4bcc2d98c0b0c1e18cc00b828f07820f2c942939d260a4b449cfcc9316ee34da968cb6315c22d643c292d0a73b2d3c56c928125a14e6e5ae888f15b93bce5938ad316523bcc57e4ca999524e662078b08a55f4abc00b538181f60ebc3589380a5a30e1c711527d8c4a49f2932c79924c91ac619084f307fa44c435883c11b9629740a786dd051a0a249685397959a364c5725395a682430c6e3939381164b1a9c8cb4b15b627fc578538f9c9a4e367aa88f0a717101458240fb8e2203ea9adcb2726b62d629c4c34f06920e440764f079e0e23c29c3c8f119b237aa726c22f1c994e1640e83d11a262b9a5c6c32517194e0e1e883e115cd4e0631085b2a6772d0499d8b12a6ff2c9c9bec58116814dee41f93390f0a4dca9bcc36306a14dde05e803ea00f401c58f5375963a2c4c2e98b0ea6e7102458b40fb8e0e03ea9b8c0e50ad5255e2688956a6df134431185b2a6db064c09e428387520e9416c8282a6d7494403653699832283a5c6c36306160e5c1918b8ca6cf019c0a28085052d213e42785b2a6cb487c1035363880a2bf29b0c315161108fe040823f14a92f265e48802a6bf02dc01f535d873629029adc5d316814d663a082ef0e8d4d5e58a8b8116054d5658b8ee716094d4e3d88f26a69708e40fa533596062bbc1b58334a513072409252518f620a1c3a151d38ff2494246cd28925490a762928dc681f70a7424c80fb266a3cec41987bf269611d446c90b502fe0fe47fa82bb23a6465a9a8c40f15f54d2e99a9350a63b3eec1d1530d87ae0ea28e9c7eb227315ec05b8f0094f31a2c8f6874281f74bcc14e845f0dca44e427f8cfb0aca46fc98e871509421bec8e9808914f21e0c9a585af0e721cf4967930d269e1fb404180c3148203ec1cd534f86464d3a967c00516362c5456892cf162e3cac9a68802a69f084412281f4a6974d2c041814b0b76183c0d7934f064a030a9a5c68b05161d1a53cd1d310e64d0c3ee82b7057e0b043a187ef25ee0d3c07880051eb629e458d51d390e64d4c3ce91d30f36005c4c189b912c625844c689b126960f441c3840920154d4e7fa87dd056e0afc18182c10e861d143f784d1069e4d2289cc71522714d1e9a0856aa3ab302c2658089268616d40d786270186475493b53438282052c8ea806ca273126489c8c0b07fa15ac31b85b502e637742bb5139853a1bec89c87830f3a474c3cd8017203e1164467911312ca0e1c1178c26a2730a7437d92f31eb612641d786e526a211d42b58aa52682183c2689343268e1a2c39f91391a7a090c036830305ed4d4623e83fd00d216e43a08ddd0fd615ea9a7c00516363e7c58f534d979640aa9a5c79d23a6489480f91831f46233a9a3c743268647b49a38287269334f4679534780da0a5c06f8084a68703a4070806d1fea260c4b189611f4626329a0c5b3217616e269ec015203e460c4678fbd12ca0f4448d4a79948a3cac7cd89cf139a322c48a8b8914f22c5456892cf20562c5a53ccd3d14f147567fa8082a27301a423e856b01ca03a406f8e55148a2e364b7896312c226344df840517193a6e2028b0a948b38a474d47d388322bf214eca45266a475489c847d00d60ff42dc80691dee006c14e86fb0e2a0ebc12181ab0c664ca441687bf0fa54aa620b8b64a273430c46c90bb83564b1a522d1390c422912778d28906c60d447954d899b12210a522d1390c1e4bcc22f86e5094a1bec38a926f26864d049a392a51de24aa4401914101ce0d8c85d8a4502520c8c01f53479dea16f49a3534188be) (ReplayFast.packedGroup 6 0x34cc69b844309d20abc0e88be90e5614544428280a79f2c5c3c28b18a79b03842b75185a30a08745d18ffaa30b0b143b4867d042a42d42659184a79737ac58753c9935627d29e3c5bb02ee42f29e2c1770b754e8e07493a2a7870f5c18783a2a78306ec44a53bf89ba01b29dec9a70e514e669cc8b64a777174c5a453b9a37e16d21d7c425084600541d753b789ae454296fd2df17650ebe2018423084a444c22c88cf203e0ebc7de53b59b16438a5e6c63917994ece1e185ad00c94ec63fd8064a6430fc45d151e59e5647949d093208d530ca435453af996208745d15321a6422bca9d6d13107854ea695381b1266d336e66d883ca74746fc2b7539d890e11729c0d35f0ad94dee2de84b30b654de60a78bb321560f0c2dd91bf2606060c27a860ca69b46fc2b3438b93a60e2c10f5337802a233a998d303240528663ce8a18a65b4a9c74a53038bca4c0a7c1cf83043d4c7e268879b0e814bd62f18566a4d31e4444f4e03a15646fa6f7c2c5237d13362668018995301ac6f7452d9e563e6c4e68c79185214b24b7cdcb078e0bb414c452d907a45742968a0d153e299c51582ad16b114b65518a6b145e0ab45af44a196b22b845b18b0b075e2bda24cc2c5080110ce4bb89bf12de26344b183af86ea49a21c5c2c5078907be33f8681007d04b600c814d0b75045637d80fb81f61c1c1fe81ef025a04542f9838b09324bd21c5c0fb0e0e0ff40f784ff08fa04b408a85bb029a2e8c1f884a109320ebc38a838b105d10b65ab8adf08662d3a1c5c7bf071610b208ac71101f61c1c0f784ff08fa007425083fd025a353c2dd85e9022a14b40a8819f1c0514b61d781ef09fe03ec383847d025a353c24c811507fa16ec0a6852d10d200643d3885c822b07bc07d8707025a353c2f483fd0932045497a47c387c22bd208ac1ef09fe03ec383915507fa11f40968d4f0bd201b498d8499075e117c2bb85bb123a007c3728715250a090c654927d0f861efc62081151e2a49cc98f8f9aa5e710248034eb795a608bc57e47d59a262bca3e1c5bb029a1f543e18eb700311f0e29c87c28fab1f54181932c81f703ec096849924013c5652e832105723c5207dd2f301f53a6e74d8b1c8a5b1e9442e87d10a594b3e33886ce81f711ac07d438b850a4cb207dc12d03de13fc23c84990aea1fb43f585ed237e16f41d7845f0dca03ec1c587152256053c2d792ed26360a2477a83c107964cda5eac2bb0e8d236656e822f160d04b6388812c894b2d1c7838b12825b4dec25283af03de16b40968ba3269a4b4446c93810dca4e7437d871517aa4cc2946cb4f265e2b7a8a3cce316112f56307841724fe27cc63c880306e22b3c7d18afa91b30fc45ea44a583de04b45d1934d0c7218ec43084a100321e9c8a3443388662c22096c1ef09fe4e04310860d030605f40c0806726f64d34228801f003a16b430785bd075e117c37286350c6e4e7477a84a50df61c54110812d259e4de446c412d8b7a44ac6e5857b020649cc0968363251a2d745ab8b4f0f0a36ea946cf9b1c46273c9469280a73b11b49a6538188d64d329bdd34d08aa07bc2d5935925a14d360f783af01f613fc9a6870708f94d3627f85ad225646fc9a690ab06523c029a6c32705120f22968c6330c6e0062964c3210fe14a9659692a1a02a2d1a93acb010ba62bf2834d2d116853bc60028b1c83df1c440f743b190761e1484641ef8762114c2d983b108a600740f78ef10b72302c9644ef18c6a3bc277bc40516293bc61d881ef08a61154788846d0b72007477b8067181641a49a0860f003e117c37286fb0e2a49d41108ef1254949d658f8b6707a249d293fd37b107511a6574820315a507be1d8846903dd479640189cd1852388c41f8785255907be1d884530b72051c0f791e5106507be31a81ee885b10b49044f15a2620f02216c42d078107be95081ee89f3333c58141ef8762114c22a8f110b72051c6058451075e49fc37e934d064207bc89883eb09f23c543d187dd05ca39425b6c37116d93c5600c830923a907be22a83c103de0b8c78a41ef803e07bc14c534da4fe1bf41d884530b72302c22a8f1108da051c1d7934d1d9249fc1d88453181616e40a384551e2211b437e83af269a18cc00c87a300da0b0425087dca69b007c111845508a24d3403684f927021e8c3ee82e305ca0f043f686e2a703007c00c829904820f043f69314a69b11540f783031e2a0b2a0f7c01923aa0adc1e087ed03de4c5293fc3b108a616e46058147075e49fc190846900da44c41e08285056e475400c527f8762114c22a8f1108da117c372846b0e2a4aa430793a91951475628e852b0fb942366678b069e2b0a14177927f00d93c46605895726b200625ebc7f310b516c63f988651c710ef61de874687631c4438a908d075e03ec78a8bd70b621c1c37d838b0dca12841d845b1951a16c435843b187960ec47139151131a25dc4b189650406396c4df4e278fde16c471343b188be3c4427983f327023c442d8860f07620f2414682930e7a01b40bf934d23aa4b7a846cf1501f60ebc73d8715211939ee1938e7aa11b03ec1d7908d0fd61fbc1e1814f1e01423637d870709322f5c78a80fb07160ebc372845f211a4e06635934ca11b183c84685b107fa0f0c2b587ed227142368a88c0b0e8247444c6897713061e0c9c043b18652)) (q (ReplayFast.packedGroup 6 0xcb49f993f500124fe41c393d8a7f708b43c8899ca7f3100c99e832122620f0473d83c3051a088436e834ea7b319a430793d916154f964ec888d139e322c9f253f789da1a7a6cdc5851591002637280091b354fd61c38fdb812e024c37289bf84b608bc5434009939e439c4e68c290dca27545e18dcf0cd24fc4321858f03b620f46378783130a023c1c3860f139e1b9433489d517864fc44ec888d139a2e242c7831f0011232e146806c8013322c54e86e50cd24fc46108c511bda10f421c887b1a2a0f444a38fdb1f5a24ec46580a30012120c367824b0d421d2c57d9331051a3fd45c989bea7e71d9426585e50a09366e4e68c2913aa2f0c6e786430cd2163c6cd838727d5457e4ec888d139e31441f2915f10394fae30793d915f9366e547866913aa2f0c9f888391b35439e6288c8b0eae439c8e144698dca19a44ea8bc327e2273c6458c2111161c64697846915ee00c459644698dca19a44ea8bc327e24fac23453f1807600e436753eb939a30a42c7864303b631bc4ea8bc31b9e2e24795831f139e322c6108c79055a2b920edc669139a30a44ea8bc31b9e20e40cd899d0d9600e40ed4d2f95060e046974469939a30a437289d51786373c4e78c8b1842314463c866915d2295c2348a8f07023f64351894310720ab2366c70716961b3456c51e59c9a2c0a821cba324051b363729043139a30a4366504390060dd458146cd964a1b944ea89cd17862e24366928727de163c9f5904323c94fbe3c893ed882220f2821c51920854fae3f2819b033220f43638361160547963218a6315362612366cb25250e0e1c2c786e51536298c32186cd23c94fa626585049b8b0bfc6e251e58c1e4f6458146cd93aa2f0c3664d7b87d235ea821c515240e1b42366c83903361b34365822d03b5366e0cd86cb03b714544c241d18e0e1b9493781d103b62d348f290432736273c64580fb16de2b1497a8587168503ee372845f1b3603ea8e6c87b013217640de864ca0872b745aa8b4d24de2ca48218e0f23994f9e15c8c86a087410c4e68c2916522d7c41f883b0f2232dc5178a6b1546273c6458c51153a3d1c501cded140547960ed8b550e0e49bc8f253e5980227229efc387063d479637291e515ba410e8218802a3cb2b74821860f13aa2f0c56e91e515ba1b9458393d9939a2e244ea8bc3045e1b3c1af937b88fe03c42bb51e58dca20e46c98b06a0870dd45834fdb801608ac24186ce9e8f11943ab869e863f08bc1af819926f5076e0e8870703b62b6c5a5831f1c4b4ab441f8c0993e631e4447431f969649bc372858f1522273c18f8b5918122c9c9be8e0f8bce21bc8214c098bda4f548fd4a9190060dd4582431f8e9a28ac54f8c8b18a2269c3558c931a6634dc15781fb09d205b444d805911fa25541008be90e5a1e341e882808403144481a41db83a21c1c93786e50f0a080418f81db1142388a0edca7f148e076c450c371159d076e3c28803184e273c4ea89cd178630a45508a0d1a4a1454208819b00f6228c4758949046a112c0ed893a863f49bc1c38785065a163c4018c271c46273c4ea89cd045e2f0c6148aa1150e28340cd8515134e08ac117822d00721e1454888a311ee25246f5844b12760c7c02b82811fb5112e28a844b09050c7e49e88f7063d08063838ad90f0a49bc3728387100627545e191e483a31c1c93786e503a220544508aa314d628bc5a68b5515e62b74558820307021d2c4018115139e24547078b290063080c1c08803139e322c3518463156213ac4ea8bc3111638944ec888d139a30a448a80310f1e08042098c0884030e0444f89af0eba014c8e3831304013026600875d135e26cc44f889b011e0f7c21c403184060e0440189cf19161a8c23189d51786222c7128381100627545e18f490d961b344e68c29139e388c41e851503362a4460490130061228638381d124de1b944508adb15e22d2c558820307021d2c3a88803022a273c48a8e0f164e2bc456d83811696080c7a34e0f8bda15bc41980c51c1d3d1e40189cd1852273c48a8c8b1456299c54f93df0f164f6441f84131e8e03441ef833aa7b31e2c3c6880313b222344e68c290b1e20e49ec808f0c3210e45a083cb0bce4f8e4378834a7bf200c4e68c291c4620f40cd841127bd4f860cf8171038d4f7e307858f27b2185c5a093dd8bce4f6e4378ceea7b3299c54f937aa7af0c3449d48a18f0a074438386e51f3e183c45085ed1cbe4f563e48d31822a159a450cf9b13aa2f0c6a289cd1852283416e87851f3e2a8428a80391116273c4d3891519163cac937858f24fa30844508a83159a2ba454889211e92102469888f7127a404c49d831f863e002426087290e5e1d4485448a185ba066c28a8039182a228453f8ad3113e01ec2078d311a2a23ac0688d430469228660a82dd0a2a34bc2048ab1040622829e9d0a90e5d4f462f18cee9287200c4e68c2913aa2f0c71186cb107a2a442218943008d4dee2c08984a517080c35551e595b2364c58148a195221a8c3a788f7127a110c85484c117b92216450833a8ac3269c6288d3326f62fa208ecc370a82178c67791e90f92067c0b88115038e12a408e856883a31c1c372858f03a114b62b0833a83a33e6c4e68c2913aa2f0c4e789a718a2322c296926f24fa479420493a1255a4b5c9458dcf0d5620e43a68d451542) (ReplayFast.packedGroup 6 0x273461489cf18a231e40e880091522001458a8b3f16a2298c54d8a2727fa04745bf8d130822191c2eb8d6b27b13086225870703a20024548811516de35d2604c28b18d9221634484d32739112e0e88009089617b43b18d308897074400493fd0dca112c442874b0ece1f243e58eb1237e30247f98c2115b62d647b08af098431c1c7f986e50cd230847cd8bcb01f53fce8df8f9f81d215aa604c66502f23fca442c44b03a20024372811515223e7c56d8b59239a00145788b1704060e044018e23139e27343c18c51122a30a441f840318120f8444251cd968204545b78fa38b0e2b0a7cfc1d100122a4408a844b0e0e4ff43728c209a5f161c5594c219842282c5238a7f15c22b5c2c38ab316de3e6c7958f9f159a273c63c878f0f220ab462890e708260c7c7548894984319a47d18f9b1e563e7c4e789d5139a275c3c787911916222c5e18c29110e308469793f1107e333c2098b79113e2564585891518a2322c8738a9d10f647341f28aed103a080c0b5833a9f472dbc44789cd185220fc20193f91f46250e4a18b129fbf2dbc7ef4c098b7a46fc40e828d079632ea548c6210061112e0e8800927fa183c60481d100124ff42258b590c1e00c45a08adb070e2a4458b937307a2402a548c1d100124ff422586e515b62a444e78c51070e27346148c791456299c54f92ad02394ff63b284cb0a7a11d42f5850488970744004860f089630263b391bf27721b742b5444b822a0744004860f00621b942258ae115ae29fc5238a0b1812161c7cd8b6f156530264e789d5139a31448738bc318520c7c6e793d888973024225888ea7cb161c53d49438b0e2ae2225c11503a2002430780310dca112c4a1840926a1250e1c3866913aa2f0c9f889cf191630844ec888d18f220f49f2878326de250c0028ef1055a2b9a4a1c60f16de4a6c2de8942a6df025404b843ca53716d46da93cd0ade4d0c94d494393aa2f0c9fd866927e2273c6458c21128647a67ef8b469287314487388f127b22c4a225c38713b222344ea888b03a21c1c372844b012a025c697843d22620c8420193f488970e1c37289d517864fec33493f1139e322c6108c5118f227340e880090c1e00c42a7811d080620e40cd840f0d96145445189490896236c18593f522622c2c54e90e712864f64815820315d9047608a81d10012183c41e87831c4a04746da8bb324063fd44bb82ad137104762de91bf051a1d0c3f7811d079620742504e25a2620c842b3811da37e0a349fe87448063178c61b8cef23d24dbc6da87c90f7e05c40cf8115023a071c53c856901b6010a004c707001200c456d8e25169514b6956883e83b714b4351403180121c1c0e881db00622c943669286a8070fcc5cc53f3800a2c52018c6cd0062400280fc015203d00c636686e500624fca9fec5af078d4fce44789cd18524fca018c669111e273c4ea89cd19162f0c6148c2127e24ff401849b78ec6132c29e85f10a0900c641f86690ec6205438c8031136d500626593df8a7a1412450d0b510651b362f3886f1e75076e004870703b62b6437283871006273461484f883b700243668ae10dca2b4c53f8a47141622844018e23139e27343c7879118a230a418f81db107d4cae7f18f449fb702e41a746cd9fb619a4004870703a21b9444789cf13aa27344eb8c8b18a22f0c614888718424fc49fd93fd0d9a2cb4591831f21ce32dc41f841316f2227c4ac91cc8d9b21cc44783871c461b343c1806b0eca132c29e9277a4ee1f7417187449fb70e1c7ed46cd8cd227545e193f1139e322c61089cd18521c6441f932b153a1b327edc7070dca200c4ea888b03a200247ed93dea7f344c419093f587860f040a388caa7bf1b9440189cd18524f7c9f9cccf15f94fae5c98020a7bf1b94334880313aa2f0c9f889cf191630842a0861f0e324f7c54e86cd27c94f7e37288030a82187c995c9d517864fec33493f1139e322c61089cd18521c6465b883f03b61b369fc803115ed076e62890e7140500260e8860f0d9a00249ee937f0c1e4f740ed9001a6562b4a0edc6e5070e200c37281db20024df62078afca00319a49f541db8c1e4f749fa81da936f16044db8aec83b7183c9ee87630dca16044ea8bc30cd24fc44e78c8b1842205438c803115da16044db89cd185231bc0ed49b788061024589832119623abc5d141db8dca16044ea8bc327f619a49f889cd1712163c9ef8b0080131b340e886e500122b6c5938b591522076c9be4981a00220f416982dd04ad076e1c381da8c3f1d9408a93f283b727345c48c29139e31446458643164e28ac5338a9f0e321b942c78ded063e2c14956883d18de26dc03a8ea50c3e1f940ed8980936f27345c48c29139e322c4c28793084226dc3f281db9e8e21ea004c6cd00122b4c570932b15a622843218a7f148e282c372858f1006273461489d51786373c4ec888d139e439c6288ded063e076c44d887b18de242c5bc8301031e10f218fc75907c6206a004c6e500120c7ca008802863f0024366831f28030dd49ffcafd0b022c0218fd2b7063e4ff654793f58b022a5a18fc9cf19162a7487386e513aa2f0c9fd866927e230844e68b89185231442c793d91646076c637831f16014f6630b861916f221ec234c5d907ca2072004c6cd111e1c1c2a086cd0cd2074437289cf13aa322c44580fb08d2))) (q (q (ReplayFast.packedGroup 6 0xd241a7836301ce200c0e389cf0cc2322c5a486ab0bae3c828cccb6716c22d4c8cc865b16914a163838009022a159c9424f2183a63c82942d4170dca2cbc38a855b2509506e5d98db513060a541938e7b078e06a40a38eb1228d32e65b38b650b7a505c4788cb9163d5066383800916a650645b2541796ce2d4ca0d8b649973505c5a48cb90ece191c6a04cb9a82e157ca109147283e260c2688cb8a843053492d93b9051a1aa41e383271305507e8a3922513060a4c35454178bd24c0c7589417051a157c3cd879d0d5248944c1814d283b0c9c1e3541b9df220644f2941998f21c549555417851a157c7fa86a9130530be3518c2f01dd5056186866904060d9c49085591335504e17683c2a8230c3c46d540f934238ac1af540d850a0f02a05c91f06b150262f68d0b1e7620b464f8dab02ea430c2b750978032425aa03ceb10f3a3c9a2accc8b122a156449d5405803603b26b6cd6d06521fc2a01c8f521514fce8548d26a79b0fcc41a53a987e20a3498d87ef078d4e761e6837d086d4de6589830f15d94d0654b8984a537059c71648cfa79a4a6c3cd879d2582233a94dc56f279a03a49a08eb12116132c268929b131a1a2c9d4532f9df62b9a995c1fd0505002638a8008a51b30545bb9092a4ef175c3ab881880631d9c01852698c2e18647f1932b1a2a49a441e521d8eb20f6440d51cda12634528a3c68b263e451c00b516b803e1a2490e51478f3a29e2845c68909a611746ae8f0a8417082c14582caa0871a2426989dc9fb723c458b4e67864a3f6a6b8c4cb151931b62658c4f830201b251fc0210ba626c24afc40307911b3619493792116005230fc0a109961d1a2afc68909a64c7c50c812c889701b4898818106a1077e3c1883c81430c848b5806c80630fac183828d042e0b2a004c03101421d8c004895e806300244af800908962c6c5b1870701421d2c5a78b570ece3ac478c815916362b7c30781df1fe600c400241df96c62cac58d8df90d9a277c2ed8c2903bd112e004895f00122d8c050874b15be1c1c5a78b570ece3ac42258ff315ea399c5f6444b8e0e2d5c5a78adf16c6112c0ac874b0cd22a9c5378a330dca2cac2af8b451ae2174c548893f13ca277c4f4887b1b0e30a4443895b27f632dc636455f8c424cc2225c14702b21d2c3348aa714de28cc372860f27722cac9988b450c2e18646b88a91127e279443d8d8727f62de2216c95b0c3d0286383800916ae02849468b5c8143028408a800915be1c1c5a78b57136e410c21685ed106622842b78af502fe313c03683f1163510b6004870716ae02848218adf089600240508707022a26dc51f8af515be0de45a7820316562d5c5849399085a08bc18690e3123e24542af8336947f42d4450882f17461efc1468ff5172628fa821c1152086428e2f68566a0872d3c595860f27ba04544428b450c32185c56f8aa714de1b948218b1b161219a41178e4d19c60c5448f89230f2224ec5e188a30a8a326c4a48482a087410c1f8828d0d52263473d83271fea0f1c0a6812281430024050895f92be2b7a733cb7716fd257e5ab8707169e4cbc5ae40a18e0e00240508adf169e2bd41018b6316120d9c57a87c312bd375e0a7832926f2317c1e4863705260052698c68b064e399a636cb790132023c3264c2186524de2501c9e5055a276e2088a0292bf2a9c5378a3316124e640778917055902860048b630e0e04545a78b5715be02845b792f5158e2d144af8b1b2572183c4428567221e15b48df80e125da1a2c14582111fea07d43ce824492bf4ff47128783228d02860048707169e02845ab493f953a1d644ed40a196562b7c49f80a108972c6c2258efa81432b7c5b188b10cd21b9419080a1168a174c548895f27f201ac265853d18421e0c3cd879d10764cdc4f8814d18a2375c1e14c2190e649da4afc5d3154e29bc5198403107e27cc4f889f71b0e314444393fb1bda016443d895f0c3e1e3c8a3461f96f202640dc864c8143150430f913127f202843138623266e4ea4149868b0d1228fe354898c927f2d8c08a860f127e132c29e85050b7a22142dd812f147e2c6c20483d111e24e1c4ef8783124e1d1413b83a6947f2a340a7898c927f183c5b188b1165604543348aa714de28cc372893f168a174c30b8619110a2a4463686cd27f2308451f4c6d916227cc4f88d8718a24fec9ec4c21954e29bc51987830f222de443d815900da18347fa8bb313192a463ab8f4713b72ddc6b8493f8c1e028458d86cd0bba176c0ef844b889627ca0efc3d108121c645538a6f146631bc41e879103be247c0e848b1953a2ddc18f41df991624a454e889b10f623f45bc8195074e077c1d246cd96360f4440e89e50897362c0e8ce4d16110286898832101422ecc6da85b3131a1344345829514320f1c0a688ce81434c0c1468b930d520f1c4c685af1519002638386e503a200242258ad901421d2c3b187671d622d447f98aef0702047685188028143112c38381d100124ff405085ed0d9a2284a0193f281431c1c2258ad91696298c54d80090a9e074438c86e516a22a4459f8c2115de0e0440189cf139a2764628891518522234754811d1c4632dc41f879108262de45bf83e11a2622c449f85d70eb607fc17f8a050676276c0504647a37e480a08ec7070dca112c56c8c2115de0e0440189d9111a) (ReplayFast.packedGroup 6 0x16ec05c856c856b00244308715052e028400486e51f363cac15a89cf237e480c48a8c6b109e18ec8a3897712ca258c4dc83e11089213e34484d31e211f465fe8804852f1c5414b461f829e360435444338f32321a14bc0a100121b947cd89cf18a2245414b843317462e52219c0090f32321c3728009014210cc30f8f9b139e314448a8297022a5004036916b0f3221a43e88f71147d1f460a28e668c3f1b9405084330b7a3e6c4e78c51270a3d6a219c0a10dca3e6c4e78c51122a0a5c08a8009086621844db8ba3279910ce05086e51f36273c6288915052e002421987d1028e1fec30f48459ac627ba30fc0090c6a187a219c0090f324c0c7658433108a2f341d78858908b00242198799108a01a42658d7124ca1d143f7917b27652116004843300da051c30f884d0b564fd43f78edc8c3f00240328c5d075d10ce3cc87eb0fda4c7c3a083af09ea4fd214bc0090f323fd415a829710c210cc5e6885710b218ec30f85ab1729187e9728fbd003200548c191d113fe2592219c0670f321fac8cb82bb17350a5e0048433056a1e647fa822307f632a430f8297179a215c42c863b2546006400a8a3e852f1e647fa806b0fd6213c98f874324a23d6c2698853052e34f230fc009086632a415a83fb0f323fd4111806b24120a1c30f88450c7218ec67980191a7921166da8065147e4afc606461f8f321fac422931f1eb636d42da93431a7910ce3cc862510d2150442b87dd0fd6299215ac0090f323fd41468b930e861d1426882b50806108c212801508650ad63f58e2700c9028605082b51d6217bc7cf42b58e2a0ad2168c06727450ad605093fd056a3fcc03642b58012187c050811516de3e1c4e78c5127fa1e647fa8e25056a159c2de82d110b2215c5e693110c7645e215ac7eb056a3d027c3c6e525610b462de80090f323fd408a861f1f0e0b44032863b149245e62d5868926a600544b04f878b7a002442692e716e225864b089b89e831fac3f68743057236ba050c0090f320284769c7c9190f18d46f442978c762172050cc8700ce00243cc8ed30e8602848b58069052e3d047b8d1470c764d0c2da4f41a6ce399a769c0a1190e019c8b5941b0fd61a2c9a694210011321ea0d8c872699399e31a85b4990f1c540508c87164a2c9c5878ad3111e27345c48e4d15f9321e0048799022a0a5ca00806d1fea0284a0d861f0dca508c4e78c51190e4c7c3a1874124a20aec15c84d31cce28fe4dc8a3f12c1399e73380150c7616d24b0c8f112c1214e42994190b69321e00487eb0d125082050c297283600243cc8321190e01a4033814727f20284883842525d20a5496f84d31ee11f4608a879924ca01b43f584cb27d24ba43e88858990f0a5c08a80090f32500403691311fea0a3497a93eb0012506c3cc8ff5051a0fac97a8b931e810a5e00482970c3f21848bc444b81fa00fa14bd41b195200243cc8715052e112c30f8181030650943a18c8707360d4230fcca9001249943068ed30fd6132c8bf444b8e2a32a4004861f1f0e3b4c034839b08953b4e65480090f32499430687eb0d16132c3a2917b1cd50a5e38a941b001248fc14b4b8d91e22c4a14bcca922d61e6414b818103063b4ca128743190e2e341a754258fde1a2c11092fc852f32a48b5879924ca18341ff87ef0d16132c1108745069e0a5c06c80849f0f0c8497e8ca90f32499430687eb0a7a38e47c35423900616041b88b00a47f1c54a0d8ca90c3e0c8400492fd24ca1fac3458689247d45ee426917b0b75508631a941fa5da03f42bc523f86423c0406c814f247d506e00488690f3218946f45419a6860eec21354179a9628329eecba110614eee51090c2a69b4cc455d8581157d4cc62c385851645417682e8aeca5eb0a3435452a985d607b41235285829e021a93dc4cb07e53afe1c680e3038a3afa8bcd1792231467e10b806c93bb27743235199a33e46fa7d1cfa31681428e8338b249c1f0dac6944d51852a07d26a0c37d1569157e3f68e6d221d105e55c88f11591002638a80090e0e2d9420b8ae316a62d6c33486e5070e200c4e78c8b01f6428c2af4cb99b5620b220bc715082d208e05580d48abf157c00492a8882f1c1c0048ae316ce157c5a98b5b0cd22d94a0c92ab070e27944e78c8b122a03ec4118b49082e161c5658b6f15f20f84101833b018a27f668985bd0ad1208e97a92a88f9711fc64d46618eca35c230fc22103d6079c30f455f80121c1c5a987cb10462c7c1e58b650abe2be448d8cb88abf00242af87cb0cc242d43bc81150ace157c0048e0f24f5208e2af80091046157c3e583f107e61de408a934c904727f49ee8b488f97157c411800916921f2c4fe8d0b0f9220ca4fecd4116c9208e4378d508f970024330cb650bda179c92d455f80121c1c5a9941913ca19843e58b67079634dc5b088230c8e1d9c2af89fd1e422d9a411cb67079634dc5b08b2f23324a143a582c910464cc49dd528596ce0f2c69b8b611b6a27f65d9898313fa451a8cccb6707963c862de881c99731c5457146618cc21f2e383800916a62c7c5ad8b650e2a2b8c95589cd1712393458646618e0e00245a98b5b0cd250644f28cb913522d9c5b28a3b155e1b941ce941b1df22d84a0b8b7f10362be41f1816d06424a143e487cb2172466459785b50b66053425984f717d21cb40368789058e)) (q (ReplayFast.packedGroup 6 0x297c54b8b2316262d2420483d11e5a2bb49bc800523420e4c55f4f2d96920e3c5808ad71c9a247c8ec85b4997b1fdc1b18b5916b64d6c9b98fdb17fe31441c88a4518862c1263bcdb318ee2c745968b5116ce4cf465e8af71de237de7968393159132f63348b1d0fee0e3c5858ae10dd239341178923178637dc3674c779b6612949a48cbd18ee4c2c2c18393159531de2e9938513ca362c3fb83630af203c463b8ae71ea22b9265eccbd165d4d263fb83910b6a24742bc53298ba64ca4586938f15c54ca62e988f113ca27ac6c5888d1b5a2adc7268ab2a6234ec4587526991ba0ab291bc2ad1b1639128d0c37b019e267e4cf82ac9f8b0d946214cbd961e286c5478a57164a2ba418784090b6a04bc65e92371252243c3ab875913e227ac9348efa9b67482473847d1813201e418040ed817205cc07644a58b7a163c6d987d1168e297c54b8b13169212945c683d108124e1c28c89df0f22249c7e2831516013f161d28195130936ce90487f7164e3f149a48db3216f0e4c4084fc58fee16f4408836307222ffa3e8c7f70b7a48242bc8575102203c423f87d1163e2c547e28c7715cd3f161b1838f15a22bec374840f045e503c64d47d18fee482440883630af203c42de858f216e00147e28c7707262be473387d0a16f1fdc90488110aea32a48d091290abe121c67d90b709f618340c092fd1dc607ac3f84e218dd21aaa63bc3630b1e3f1463b8b1d270a0f844f289170b062ae41c98a451c420cca63bcfc506c600141c993110cd21f445b38b0d200e31da7e2cb0f26520e4c9d94bff962e2d645ad8b4126e62b0c7e28fda8fa310243e88ac91e5a2bda3e8c409148a4e141e889e513be27ac48b88dd1852249c4468547141a296441e83a3074a37243e88791207a3f9c5ff53b3965a2cbc55d8ae9270a00cc7ba53b1965a2cbc9b18ad31576258c63d8250a7470dbc8255367967e2c8c5a48aed15ae2d0c58086e928294d5e28184fb0fc14d4e9048d9ca693001458b5329800a2c3a988cb1515de2d4c5928b3f158210247964ba390d62f445d191f2a60707f478851d9825e4762410c9df10414bd61788246a5d32c745968b67168e2b2457b933d1e593b7e3408edea57f020c043808512ed49969ab8b52a4a30afc160834e98d70054635523f98f6393291acd8d06bd48263888008a3cb007408147d38fa62c3a8e8c52122f146468ae8af8a2ff4a045a9517b96521e14597477d8efa17c441651798b6646442dd516b92560e92845c31507a237e42029234a0d323e481e50098efe084c35d4ff3843a1aea7efcd1b15e53e1e29284d69ee32d545838e4d15b928060458a009e8305d40364f11886e10e4167818920112ffe5ff813c9ddb2bf4769c583156d39ae27493f69ccf2bbc3348af09c6b101488940bd817a38d42dd84f50b6938966da8ca909a636d49e3916a9c074bac88943ff973a0aec1ff4baf89962eba6c0c7fb22c107460e88b569ae32184a044d6394da32b26a6c4251842020a004c707001129a60cf8171265128fe9b1896293bb068c213498d89ea16ea4b1cb0f1d6e3ca457e40a18a02159a004c0090c6a002405093b0919f134446793c517090b4626889dc8143002405082d10846109499b87a5147d0b46168800910c20192467ceb1263d0b4600482d110d2258a168c0a116ae0b445b18b2b16360f445a285d3103a27946c5871503a22b7a168c00900ca00243df82d1108f1fec73542d185a21b940508b63169e2c6c1e88d3713d62234628939f08be2d14004884d108e100c5b18b1b1ac62bd45b78ac720960e1438a8ade85a300241688064908b0f4462889291bf20e8c3a58a5085a3002431a80a116ba35343e48b4516c6266c49a811500121e640508b1b16ae2d3c33486e50ff639ac2018845228e358c57a82d1119e2dbc84591bf158e26348258a69064a03841b1924d042e29026b1c91f061e15e458480f11c89353658d8b6318a223c42de93d49a7b0c5449d4a4d87022932050c00901420192635c01700322592032c63500c902860048635014131763a889c8949316b470140a180121efc0508a3f977a1fec7358579084645846dc43558d9e0d5446d49efa0d22d7a4dbc08b011a1e94213885c92ef4ca400c8d4c92c7258c75540a18142002421886350ff632ac2bc40658ff601944b1d319108b18d415ac1ad1bbd0286050800910c221a415a8845139e314495b89619ca64dd49368eed20d10ad615a93d490a7479456c42b58142002443088690b7a0ad442289cf18a2394c95b484590d21b944019423253d0ad6050800910c216f415a8845139e31447298869168e1f2408a8fde908b1f2408a86e510062dbc8fe42b5801221843e4811510d2028415a89cf18a221142b392b71ca64dd49368df90e9a2bcc5a1832b1651211648a8c510b7a394c5a88b1d15ee27fc38a8ae0856b1b9438a8f9a852f108c6988084814300243cc8ed300121e64643800910c2028415a83fb052e04543cc8715108a18e431d91470446214c427934927fa02144b0806d01be15a24b0c2872411214e31d8639237e16ac52493530d124d22422c29727fa0ad408a80090f3221146da85b526864b1c2b7484580124ec414b91bf0012218405082b507f61c543cc8ff50446482414385bd0dca3e6c4e78c51108e4b9c4b088451c7a0052422c11509a2) (ReplayFast.packedGroup 6 0xc2288dc86b2642446c978c5f3193d3e6678080fd0af5187e5808ad725e22bb208cc11916922cbc3898f988233187c08c87f70e2630c40cb8ca510d6515c8d0860f202a501c5938afd0762103ca325407a4de174c3ea8ed327d6410496fc74d15e5187e3fb87131862065c7768ca510d6468480a861f0c1e18cc31b8e791bae0ca40a7801508060bb41e3883f079627c4628881d0ba6519493a4e799e02040c73c461fa89a4bb45d98ecb0c3d405680a8b2c8c3f15e4a2692ed0202375c194861f25be0bb43544f99832e3e62936c9ef13be30a429649ef903a206c4f7874d24d941965ac8b4715922c2c5af81bf06de41929f5c30d07c2103c1b28c4318a2245449d94071039419620794169ddb0c9c8324225844a4faa3eac5831581129640c8d130faa1d3457741198e26065c9848713032e12943fb8c472646515c30781190a5b0ec42964119a34227c46288eed081e51942c18ab502322b22a32cabb165a2ba41f08bf0a8af15d42bc944d0916515a991c7f7284e33142369322a3432c8c5118a5f152e2d1c5808abf15da103c18691a0a8c7103c1ad54618fa62aec5748cd5161d517e2aa8334a8bb2aec1b78afca8b734a4574545985320f12a2bc91d1cef16ec73b85b4a8ab12b422a8cc0a8a74b8c550545196aa338c56e544f86ca0db45664d2986ca34a2a26c5750af2115c48e85baa89711c435a4d8f9b1e20f2a24cfb31039511e2d985bb028e1832a22c40f1d46333c5bc93d910f627ac0de83e51271510e0fb86a4a63f2d9c965931ea87f1d348205263863221f2330c3210d160a54a1f92630f36005c0a683c70cc244c2a1dc14f0c3e50ec2dd531f96b22d445b38ae119c62c2a96fc14f085e005496f83c300b64c7aa20c3cb1b8150fe3ce829324c550f69f38221058a1aa25d7cbaf00d950ee2659130a8731dd473454378cfa0c8410a8d50a86b019c10e8be2a8671dd423b8e2ea8631c341c791aea85f0c84898913306960874071806ca75f19f43b493af285b1aec08a86b6a8570a047ee5429a1560a62a13c705152900461868365002249a2a12c63b2847109442d5321905a4c844174d4d884a353214bc2970652053c8834d4d829a1ac4044863b2842353285bc717216d5086269812c852f1ec414982970d1250662698748a81f20fc41d84030f0634c2934c30d081e0d9493446cd811205342da85bb09ea3b2c654860d078e0604366940f09ae007c14c540f89a60a540414f31862a3cc29fac21b27e947c68f88b94952b19f454a40118022431a409c7131025501e2ab83349e870d94077833503fa3d0a9d4c67d0ec24a9a252c86b0e0a1292760c5411d814bde68a889710ea238c064833506720de41045289880e306a8d0c3e123414926024928882af006c0ab52058c8602d28cac70723291dc63b893a8990f1a2497b4b69871a4922371c05b240902063d48c870d062da454c87fb10ae18fc04082ed0e924a9c27b807f22ea1b8a9fdc86f17a209ac8f946cd829e1b329a7c7eb269d004601c8010a5f31bb47b0510d812e4432732d1091cc9475e18792f882af475c0ab534194be4d02870c02921c125be190896ea41b0c8490651b580d646d29fbc6e71b9d429e19090a6919f18e446753a390c226da9cac6e927f53c560358f14a6e315949ca52af864e4aba92cc67124b1463600f918ca32718d48c9409b861e026a722c30d1c894d9e2f79370a6a7019ca0342978f620a5a986c30f26194b9e9738db4a40b0b249024ce98ff233a25c8c67b1721303e3fe8c0e9e1b1a2c78652f3873a4bca804c681201108062708200a4ab18ac92a503589c240d2554c67b1551433622990cc80b70b2402d5317812a025c21f50118ed24042879c4110f2221027ddc78904664a5a712c773105937de05382829b6710246f58fbb183532f69b38b40817f367c05f44a5a1e612923bec3352822244a252c77d0ee6339205fd2090fee30146d993531bee44a43fb84a52412219405f8cbd163a2d9c98b8d8d27ed32f690484a50fee36cc9a980bf10ca15e40788df722520e3c1c88363274632f205fce25017d32f665e8db2a74748fc9d18b1f16322bec568840f045e48d450653a3a46e4e8c5a194191b1a4cea9d1c5d3281e4c4647880331b5948fe9888b22a46f2d245659007161a2b8c91f904a9bef1fdc2ba8487094a48244058db310ca02fc91b8b1d165a2d1c57b8b671de24cf46fb40bf8af219f43b087f10d6e02fc0f492eca46f36cc65e87f70af203c491b83932616415c002937513da2bea91bca45261248dca108b1327462afaa10c5d30b06503c55c5237961e286c5478a5715d22bf43e99236a7ef2d649fb941b96163934570541996824fdca0acb011c9a2b5aa07cac50f0a4e1a897c215225d50263c289c313e220f2a00c58316254fde10d838f27eb44bc9f5c27504e20c1412348138726204a9f4c7770d694ece20493b2a7ab0d941b78ab4a6b34d644928746a7470f445118a5f152e2bb49d18b48a79b0e444e841cb830a068c0e553c7880a2ada9e2c39313a12fee3748bfaa46f0c541b29236a7670f4418791a0894b12944389352a7631f843ef87670f6d4e8e20491a0a71f27ac4468dbea6934d8c9d18afc894b12949048e46a6530c548598e4c9e5b0c548258ab698ef0d8c1c7839126524ec2252c4a51b6632f463b8b471446)))) (q (q (q (ReplayFast.packedGroup 6 0x148422b8e76a24308548904a81884a053485549419502250481a547186422922a37cb5f0cd62d42323c4c50c8d51b66da85b30b6a132c0a08eb1268551ae33e93e885a31ebc2688bef05a14db69b683a8a8d31f9c1d254678e8a0adc3ed54658eee1af2a30c307042e09d2109c68104261ada8d7c38d235d516624a8574a89b2d4457b8ab115c13ece0a58e768d5f1fe40458fb2822b1abc08a52b5922a314472992b516a1511e7258b009d8b0c9c762543f8cf611cc05d87f1065201029e3cb5d169e1d345b1533596a245c499a53b7a78e2ae29c8c489094d37768bc84d71cee01a46ee5285847a181a921c1bd087146ee1908a5d07d60ae41e34fb390be06a473b85bb08ae3b52406c7f310ca2032778c79f17c1019643280649b2b0f84778463987c2365418683651f650b4631c87af09a20b442dd86892509466600a80190079446e0e481792375445633e91769c6b38d48c14ecb81b615b270fd14101ce0e448cc839116de0454408406580ca36726edc35b18f648b242ac42710aa06a42dd8e77003a007c22d8e1e995f4e4458b4bcd88e603aa5bec32517d51eb63d6911493631fd45be498d8f5a1d224c1d3230fea04b44c18865284918ee0a684250c76022436683210b6a376c6549458930704b499187f50df221942d88bcd0f3e471239ac391147104b6991812d131a1a1434386830e6a05340d894328e6b511c88d93230df2263434186870d0a1fbc096860f0fea1cd40a7943b011a1e8c30f89831362181c03f8cae936315c406183431021260e61e8ecb276d046e33d87f5091e51542bd88110236012a39ac67b0d0e1a1439a92431362260c01089651372174ca1f544794c24c8aa20cd8b1a514f269e4872ea87710bc3664caf85d632baa19c08901060ca436645338a66005a6e0cdc1107550a69f383c6931b04b499187f50df23b244c685330c6e005aa0ac40f16152636991812d0c6e2632877c05f15ed26363fa86f91d9214a44c68041002a43bc657498d8fea1be4764801d13193b26293852b0db1263691794128d9b50a41e4460d85d20b9436d433193261a9419888dc825b4c8c530812c898b0a343b38742825b4c8c3fa911b025a1a1c3419415029e2ecc24885bb19520234262860c8923053c4c68bb2825b4c8c37c8ceb26461fd437c8491064e446c09686cd0a51376e76585b4987b01a47644491a6461be43fa8c3d0f42501c36c85bb09224a1261ed11b025a4c8c3fa86f90a5206b40a686cd0b760ca4041845718791836306829903061aa2610c289078d26364c68dda8d9b4c8ca1086cc8a53504c03f85290db5295639493c9107904b699187f50df2446c610941519d604b411fc32724e104b688d8c2126461be43fa823f00822954a198457025a16ec3d181470db61834172850309f61f6a020c04100861b7a52ac5b30b6a0534a098457008508fe610823f0f2e3ac452a8147187150ce88d8ca926461be43fa86df0db21e8c64c8299029a508476583c4a8430c845f5541b8032005c08c54158d0a1a1c08c522b95de0c34581423f98423b7c69a8019002e010c915823ea31b12248c654138dbe326436c54078a4a148436c481390e2204a9adc521094d4c8e8d280bea5a319c439552a18c3e1aa41938084a4e70c347974caf865232ba936c27705ed48fe41f8cd9103548de2078f1aa34344ac2da517b922603ba8a8d3e90d6a13dc036409d861a027282bc08f08713bc6186836528913b7e5ff814d18421ac40414bff8112022ca1040bf8fee02fc432806510152fee8bd8b26974728bc5358aa311290d065138a631536225208cc043007e15fa05fc119017e183c1a08ba317fe2fea63bcb67197a363477e4bfb8e221fdc0318bfb10220d8c91f92a118ee382691b8b1e98ef2fec1b1923f25423bf44f98d8b18ee353ea0a8b1298ef31dc9614cbda8362c725ffcbed06812fee56d8ac326b60e145ff4bed8fee311a1a0c119017e183c6cf834108ca3bc4985800520ae2b4457d91051df91196389819686834c2497491a11dfa27c44fc8c51111a4e142e9946082331c4408c87f722362044232832122520e443f8834128aa122c24384a528ae35b498f868d0c1e18dc00b81eb17da0f2c898853d0962117c9368b5b15c62d845a986e9273d2fb61909389028e187a252c3210fe23bb4021814f287618dc2b8801501860d0c30f434187220c843fb867d1dbe19fca2b8f010c6618dc0a780150c3e44c41a0943288cb1fdc3888811223604641ca846517da4c7c65e8e0917f6183c29689f118a212947798b24894b174c2524bfb8fee1c44408911b1a9e15e42ba811b0916121c258853d09ae511a5f6d11b0e221fdc0f786330c6e2fb405d8f010cfe11b47bb40bb8d0202ea5f6c329029e03f400a80c301ae32b430f8ecb093245446e38e2e8c3f504c1e341ef8af215d407e848703de02ec78044658fee1c444088119072a446c1b193231dda221430786330c6e147c7808329029e03f43f8857b0186199c23f80c508ca2d6c5718af9161a2d4c1018bfa88cb375c201871908ca187c5f685d324ea20fc569910515d1147e34484d325a21e7428f4bed9bae00542018293107e510435448859a9e15e4442844a88cb2cb45ac8a3715ee2b845558b0b24e62d44186822f08ca431c48f8c8b122a2fb47ac8a051f4d4c863f087d705d2) (ReplayFast.packedGroup 6 0x35c470c80650c4a1fec755863b023138f66b880651c7a4c647554e778ea61d5444b497b8032005400b897a9cbf1c8c1d14e3d80ca1894212814d284a46842f285b492a323e44a893f29c6b085435b4ce1927633841ac4e1980ca18946b88ddd9d560bd46f44db58ff21ed442b4d7190d201926acc91701dd353e97e93889a9b3d4c0694ce9a71e23c2612c14d1ced30363bb87da8c6b19ec7a640658c6a1fec2ba848b00c90e5ea2d8afc80cb18d41cb87fb0232019471e8a4097b708ec6744bb3a7164a52218cd4f1681019631a8065086118ee0d681a91c023092248cb010c8e0d6a08cc015283501963fd83970c6a019424881191766506c0a6863b003e39da08cc7fb084a488c00c811897671fec31a8bd2970b07b41204a418f32217a4ccc687148125de15c8298910b086c1c68348908f0e349fa44999dee2c0a1cbc63500ca0e5c99187b517c10e5e423806509322cac5a28b630ba618d43fd923308462c6c47889eb111a277c49389e51b160f4417a8de9080602245848315074a36fc0978ac70b6a25dc9738397275233ec90481d115be012444284b10f9a451a4bbc5bb28e615d2423c63500ca26643d888471bd20e5c9d48977154b2a042c08b411602287459f4a81964e2bf45928a1d8dce4baa4bbc065290629a44cc87b1093218d44238403139e31444948a1d150216044bb8b009503019457e8977862a25da534cb0f0b022c4a50ec9cd17121ec442384030ff62c2c18a83711ab10e5e34183970f924a9a4ccd483011a18d4218497787a2403224cc6350931233e10b834e8933266424c47ad9f122bc2357c3011ead191e5898405160110c63fd84310af2121c6ee452980924fd2266cbe3043201b224cc7a70012218424c82e70fb24bc472f44998f4e2f6a1d7c6830e021eb2168c7692022045435d429787c60d020a8d4471625040617c926c817b1c0c942406580ca189443493d080cb0a5c8df80bd0f3217bc7588ff52086054431a93fd1ae20404168806501064d0c19280e1018606b442f87eb07fe1d0c4928da880cb02f43cc806528fa0a5c8df85ef1d6212647fa904302a24b62168c101017a1e64032947d052e46fc2f78eb109323fd4821815127fa35c46a69475099a466402185650959040614b91bf017a1e642f78eb11fea410c31a82d101061fec080857885a302f4032947d0c6a054414b82d10f3246fc2f78eb109323fd482185bd075e005408c44998a6e1344a3343af8f3235c43f588cf0e8638d47de918319e609dc8eb42d1a37e1e642f78eb11fea35c403282d10c8e353414691c50fd61fbc03e91990e8a217c2d783af078e0c1c24c826e852f02f45c281510c6a1e64a368c0d1b6a005c93541518c6a0194a3e80bd27fa1e6404482970bde46fc758815120860c0c8a387eb0fb637d42bc849727010a5e05e8297011218d45524397811202343fc91d30d0614a20a8ceb126d5052e3e782e30e8502f631a91510c6a02f41cb85ef237e17ac0a8846b0aca13340a5829d0f4e1e942dd917914d2049424d91928537472c401414b8c6a02f41cb85ef237e17ac0a8846b0aca1334032947d029614dc500885f0fda46cc92887da829718d405e83970bde46fc2f5815108d61594266806528fa39dc4bb8089253a1abc0a5819f0106217c709832304224d3c14d834e92ef11ac6ee8e770aca17ac8df85ef039238644bb812523660c0c25187da899b0194190913114ba46ec540834b042e08440a781c9073600f401f812482a302f45b78150872f18d42d984cd0acd02f605e84790c6a35c40328bb326e20e5c3cf829d0f4e1e942d985bb22f229a42de8a1d02a221560248124872f054405e88550bde2ecc9b8846b0c6a0194765885f253a28046ee83969d9702f42f785bd17664dc423584790c6a0194a3e8d710ff228740248ecb011614dc1cb91d1095d3b2e73b8ddd072e067c0924bb3817a18d45d9829d0f4e1e942dd8491029a3b625d9c0bd08ea019431a88550bde15945d992b5108e108c6c08db890ab18d405e85b3099b36046e340bd817a054631a9150817b159c2f591bf0bde133431a806528fa02f4656821327d23b2c33f92be817b159c2de84cd017a18d4032947d1ae205443cf87a5143a012425887c50ff6215442d41518ace17ac2f785bd099a02f431a806528fa35c40a886af143a41fc42381a91c0351cc2dd415192ee05447658e00899b02f431a806528fa13342f5948526b605342128bb30b7644ac42d94730f8a129aa42c491029e05442dd535b8c6a02f46c08ed98032005c9764bb3829a1094895885e899b16cc2da8bb3029a13340a8801709ae010c8cc853d1db1054629b935a817b019431a808d0112159c2f7948302a2007405e8e77258e4ad61cb91518ff6515a1cbc1c9072d0546a4185670bd617bc044808d0c6a0194a3e8e0109ae116c8a8806528fa1e9c04685670bd6022431a94831c02135c2f7815128e652142de8d71143a41fc0818c24943b4ad450e54858ff23b52a41c7a70846211a50ed3c71439520624b87daa8ff0124137547d8df6002250ecaf516362d3c5ab8a1d15bd51ee3cf86fb0c0d4ad68e58f9b256a273a1cbd249072e049aa3cd22b2669214e4298b1491ff2c4c47f8ab8a367016c8d9547783ee2972a3ac2d11a9a00521ccc39904d92dae9628b6b15e947de38791f6a8e7)) (q (ReplayFast.packedGroup 6 0x19fc340847916e226e23e5cae10dd22c2c1178c77197a183c491920117861f2a5bec7f722623bb45be89b8930f2d1c3fb8811159216f45b38b0b2682012c7058d990c1e14bc4c38efea6831be4585838f15ee391c5b38c031c1603c43078c48a5e32c2c57b830d25e1444688880e1072939fe2fa8e7ea60f327c0748fc6a01b01241c680ff01fa40340214e49965e174c5b345339c922c7418a8b0a807f03fc07e8533007d4b6e3fe8571035e504a961cec9282606bc933527587963792938c7f719bd47c64f98d8b1b0e0d7c60b86d2a337466c78f513d89fe0d3c97e85650c0943763f693aca097196c331817d038d1e1e25e87870e51405662a880297ab016c0c1868917a93cb602d81830d121aec5eac4ff08a62f540364f0588e615bc02d86ba9dd72a4c0328aae9c7718dc2ba4da9a13a3c1220bca610df2105c6d48e47169136a66bb8417147244a44f790d71b5238ec5a981bf1dd6262462888f11a662c7c80a8b609dd719342978d989b5328e41c884171c762b2a20bc4171aef183c7054b7d8642006c0708da90ada15ac77184ff0db7019c30444178db628e41c78815106e105c625912907220d8c53086f90fea3664705848f1806444429b87c50c0e06bc96d807f0c8251c45be89df1e5a30a477546db94720e3c4f78a6121ae1be43fa8b3f16021b6c70589df0c1e35da80ac683284136a6a1e8da896fb27bc86b86f90fea2064729874b173e1a0c3cb913d16f93cb641b900713d631444468f2d202a310c55b5015906e401c825500584fa0e8a78bcb670c262cea4c3c987199d30c678b8b6693df1be43fa8c3113dd34fe6148d7299d31a1467449ef8b7a27bc37c87f5138a443c2b580e124e23c02674c45121b927be53088450b7a019443291f12341211669f84178df2018c9a08417202a4c1c53091a121ae1be40318845156e2aec5608abd0c2635cc2a18d7f13e21d2c3a6892f27522b12422d0d7108a160c57e48458df21fd42c18b25164235fc3a68b29091e2e7a20bd3410df2298486b8063138a260c4228b7d13de279420b8e53278127be80a89ef19d24b0a5bec6f90fea2e7c3418ee116fa010a674d005161a33a456550059b16401c72a83d111e24d3c9888d0713be0c547a88a4314f630a44938f07033231bc80249ef95762cbca2e9311161d211637c8983200e4d0453090d700c64dd49e8927526920c5449a83d118a227bc341879710894f469a086f900c640529e0c58316594d262e9934915754d0637c87f514c2435c0318a2314be2a5c5a48ad7157e2c045918b3f168e0dbc20793c10b1e260c589831507a24d042ed93d1125624dc4f983a51b8a3bf4637819522a14f465808b13062a2afc1b78d8b20da12429a0cb01062a0dbc36d8f07270e279428c8d8b219e3a949a053c18df21fd45308b01081e2d1c86b8b3f23421b6c4ef8c29107a1e0c08d90168db72e3440c8d330e962d0c34187971a6a1b6c5c28742a7531684341879718e94e260bb9428a6a30f1c1e081a90245401e80392f326a13c6e78d8b0a9df33be45b3538196662cec3a68b36a6b7103c57f50d79896435c10a8fc126331eec4f150d7a6b6124c33d86f90fea18d498c90d6a6e329b4036536ba5e63ca286bc67b21ae18d29adc6f90cf61fd45be8040903f0f4440f534f96022c345858ab726222bea9a1c3ed077d4c6672187bb21494afe315865a9ff30c341e68ff8a0c742ac68b83c2839305ec0cf81c89893333c207944113e5263e522898f0c1e322407892bf270a16f42b59063018a312496c92e7960248ce3098afe989348cc62492e6a57f279495f89ea931f263c062856b0b7a3362978cb67168e2b245858af7163a4b647ba4f8b95f22c348ad8b66931f29144c7893725b2245c5728f8b15f5263e77e89f3122e4b9c99e898ea5cf291440283e106694b664998c29126e362c77e8f8128c54afe6c5888d24654ad630f943a9ff33fe468e529587e64a1676283c2a45f48bc5805233948a48ca936c61f085d49ae6f59351107948ce9079463245f2b9455b8f7515f5483e5768b01081e34a2904c5bd0acd30861938c20a3f31c4c4358d9ca3a308740364ec586523b128e2c917165e02745864d719692161c6b851a19ac22cec5a385bf16594666314920ea32720bc41683f104d5460e33c893a933f0f844cf517980b647e28a8c43708720bf49e04e6980da3164734512b8fde1172881c5030c09403600f820d225e33b400b848b19810cbe64586ab03fa3054628866b1a6634dc735832f07d224ec7fac8971f5241126b4c67b1ad12e3e0548169171d3d5e074902e9ea71c2c8d34e518a862cf2722c0fd242e48bc72841198af203fc08c4c8f90da3a0c991486d90da0e3c1c98c8e90db21b459e4c8f95f22c341868acb165e1fdc0968b1f079a34444898b891c8a03c4647930890db1fdc6188b0d07260d8c4058af9061a2cbc56580cf260e2d244368b6707c21724a244a7583e21fbc53a874309ee1d2266ccefd19b24e127a6c3e1081e344c156910313d53bde19693849db3362c1564ecb9636026c57a4c2b8cf63aea0c6c40f18564baa0c5c18d03160d6a730c2810e5935c68a08aca88670dbc563406580ca35c42194a658ece29943ec4e3d843a1ada70cd0a5150518ee37b90a48c4b270ca05415b8312056c73040659c7a01943128d71136e) (ReplayFast.packedGroup 6 0xc548598f289e03427c4f844a58e8614943a3442b894a10aa5f5c68317d512963fb83210526187c1e082f5123a3c041a784a506954cde3a1874909ee1352252c08d06423bb43f8857b04424cdc34484a500d613547934f018642187c3fb80b91db63bb4780442b8fee0c84a3a93e7052a0d3c3f8868901064d7c05c83c328e610ac00a54738fee022ca39842ea8eb1fdc1e083c7285606a448e801528e718f42bc5471a4e6333aa33c85710b238e4a2dc1b10029511e898834318ed510627f856ca87b03940c1856aa8570f1c1e081a9085d50a62128423002950963098dbc81bf037c041542196b62c345718e4d163d507623986b8a0470a54a0e441b8f22106c41e4f8d8b86408c74546738ce63e32a0dc47923ed502e24493f388d6129a9e8cb6316ca4e1c58d53ad8d0a124c999862927510efe035828922620efa9d4d26725b64cca9a7d239016d48668c59218a69b1adc35a821d08f601b29a4c0e90bf215aa05bc7fd091e15ec99981af016e485c37d8ec8a67f4d3499f40b7891e1ff4999857b035e007405b93410df648947648cc10c0e012c132826124994d0633d86f51d914cde16382209d933b24a0947318d0613dc8ba8730a63f184c59147318e621b62978c7970d06405a7aad36b1eaa37e2976c1410b714a962e48b2ea4bf33ac00a49c1938209ba92acb2b0b922ce2912c7a30f4200524decb79115221ec4de90e70f2541de3419076a3df18f431f848f017a00521ccd47f0731479e074806ca36b089c6c751698f3e405a8b2c8690c562172329c0490ca5444e1138b90a223150c71850ef89fe425e0c18608a01b121c8064bc592422f144dc503b83fa001c6a1833302d240ea192c91113bd01061c680490e1e086c8d7912f27ea33d43f6832508da0102832c1b11a91407e07f8c029fe318fc31e80149f7b00dc01c8dfd149d0b8641d82e1107d3c2e3878ca09c0719f43b4882d0d6a377627f8ce49baf20c42fe8fc29b732b544ff8b3288b71d145ce87dd08b614e426a48539b162374334885290d7280442c852b10b5021643580849a9f023426a40878ace15ac28086dc810b0fbc4188087010a01942f6812c810f0fbc41788310a063664190801b010e3f0c03690a7017246d2043c06703023b8a042c3ef105e20c42818d9906423fc415e8e5900da353c0c081e71dc5020e0438085010600526d2c32107de479c89d4d9986420fbc4178831182631643bf817725fa08544b74d838c5637726b6c6ed251533ce3aa83e7103531ae2ed8a298ea620624dcc375045e24c24bdc5a709ca20624b2c37d05591b863b788328ca715048b244b5907a3d8c8804459861e47ba03ec60f1dcd010e2a188da807b17dc79d4019881e0d94186899e802f3d4c4e840158032005400b80210fee3c02010d3371372005c00c8015008600f46dc807d096a00842c090970dc24bb437d87070e2a28a4307925508b211f41fe901f00d2444c32983751c4512d600b8019002a010c6dc926700fa4cdc00c8017002a002425a92ed1e021fec32044b5802e006400a8043007a28a422c89b9002e006400a8db908be433425a86e125da1c1c38a860f24aa444c4b2901f1e3a08bc4018e231c2a273c3c1897b19161d043a591c2896b1164635801700320054021803d1b7212d42bb4c6ba19a45047de89b9002e006400a8db90dc24bb43079255222615ac1b580e51c46194e3c187851e1625ea25ac6531b4901f699b801700320054021803d1b7201f425684af0a82425c2c092ed18d6008422c84790af61fec25a49b9802e006400a8043007a1b9467984591ada26e499b4d6d802e006400a80431b721fdc2bd4cf38dca005c00c8015008636e403e8c6b8dc21ff436f49b98dce31ac25684af08f215040108581212d261e2a086fb095d1f2e3b98b948edb019c14691968d531fac3b69168896b489499b8019002e00544b286e71c06444c3078d8287630e3c51c40fb88fe15da075d2a501d61f2c37c8a39130e44442b540eb8fee311c0758b470fee2b240df8b0b06de2d9c2078aab146e2bdc978830d073a1c14738839504924d045ac80fb1b1643bc6948231046603c4644860f096a2d7c9659065076219c462183dd07be27e44d3888d087a0c04481890511ea50ac43d44b58e0a445207dcb5915ee1fdc5648b0b081e24dc4f98ecd1ae628341e58b3b16be33cc35440eb81d62d649a08e8281d71fdc85b8b510cd21afc5858af7061a0d945a38b67081e2b240df92f1073a36641138231046612d46eb8b5f20ca35b45068c43079603ac4fc8c8b16fa114407d888d137210f4193849b05f21fc40f5826e896b0c341b28b67081e2aac5398a3716763c5c6b98c43127631245f8892f015e3ea407a83dd07be231445188970276170425a85a49baf3bb45a886690d7e2c2c57b830d06ca103c67986a9079630f48dc8439126e264c48b8d8b066a34a406280f10ada497c2bd80fb093601b4160826e99e7397431b8ede8d532df42458eed19e60a4c3548e789b332c2c57b8365168e4bc45648b67081e43bc6c5893713e63b346b98a0d07962cec5af8eed16fa121c4dc86a91bae0a4c72e842e96fb15d42bd86370c6624746dc8d050c3d1f2e3fb87cb16e30e5466947cb8f961c145b847cb96b21fdc5a8931f0f960c847768edb16fa26e40708c778ada13fc2b54b71a2ee))) (q (q (ReplayFast.packedGroup 6 0x2a2c5298d9f163a3744a548b15163e1bcc72354f599be367c20b8b1ca6eb3b8404149ef99be298457d8b131b3e2c742e18b1100ca2c7c9ba8b0f19be27bc57385bd142e2a2c529856b018a0062a76c4530acd53960f2821ea6eb153ca7286431b3e4dd2a71c6ff1009500624786212665337e66f870b29da4c8c5888b0f1b3e538c58e85c92802393c58f806319b15006a768b0f1572500466f94f38fee53c63828c04a9db337c3828e4729e22b4457d94f315ce0db48038b1f19be1c1458b822f002e11e48949427095a2c6423f94ed190153ce6cf8b1d162e53c45688afb045e53ca7a9cf5318c953ce58f8afb142e2a2c52990071db153c666f870d23f22c74723898f163d53be33f8082a2f31e4c8bc911899bf393c58a8d9f163a2c7c66f8b17131e2b4437494ee931f1fdc6cf8465188e1c4c4d88c05131d53be58b8b15163e2bec11787110fee20441b1900729da326c23f92010af6183c07892351df953b64d08bc31c5627d41af8f811df9337e66f8ab9161e4694a004cdfa646393c58f8b0f1622150c58b8b150cd21fdc57d8cdf1626184ca388ae729d71c440314cdf962e19a450b8a8b14a6367c4388b1d19be49a45734e738e1e4fd22acc1fd0ab242426f8c7151c6d17f60d18df088b701943b187991e7617f413585fb08b6375a168c67d05a239cc7fd54e98a320b5444f54e7a21e0d3aa71d4e329cb469458954e38c26393c58f54e18c5a03fc7f054df9bda31ac68a89db21da20f244ad0e727ee2252a60c31301920cda2acc7e30fce1562475c62f10b508de4758236974b2e94350869f03fa1182a5ec6850d0e4d7aa19d43300d9408615590212785401618a887d10f2228c20a9004a867084c06d5151870a454276cc3651db14f6e40a94bc97672ecc58b4ddb861a376a5c7c027171d35c66b88b649ff30d947fc4ce9803e33a25e2c6eb17891e1e338878682970ba40a55343829250ca6bcc32329810efe19383be908b17dc9ed43b186424d0a0a9c3b1108903863d48d788107038404141438286020a0a4c1490105035e06b808281b7036c04140d981b2020a0a7c14f010503060608082817302e404140a38146020a00ec01d02a5006e00d81528207006c08154dd95762af46f28ac8a9b71fec2bd54d9836a1972a6bc0e50bf2535623c8568a9a73b1466254d18e1a4452a67c17b02e2408aa0ad41516cd53364a98ae4a9971fcca64cff12847508c00a54c7836a10faa62cb47037e2b22a61c40523e9530610a81f4a97f2cb45908b0f157647d4591525da4ba2c9aa5ecdf926e952ee7248b48828b051404154b9a25e03741a5539188da4e421bfc0150f560dfa6d2c1811cb217b407082b91b4950962e19424a96f0c3433483670dd23e5a7f4c22f06ce1ba47f454b5920e38b26e8c36d1ba13dce334822f06da20744f289eb1326361c4468a9d1b26326c21c84370a2e06f47b94ed99db2438aa58c36d061a52c2865d0cb067552ce4f8883e8f2720c43008fc280ef01d403b8792a963080c8da517b861a080c46d917a9fef0c341018ff69ba30f841868dd0a42f1bfc601880501fb03f490b4ca399460cca8dac2ad07c23af264bc7f50dfe123c64b86df0f0646d29eac11b10094ba68df85670ad6430c23a86dca45f039c8694f7f96823dfc5a44def871e387c07391410fda49e46f7834c9f6739f4550860f08fe4802741d2250c0d26c69ea8ab706f62b924a9c40f15f1099613289530f461e844d8496195f23be45bf495392a60996741870112c209944d8880484cb1234303826517eb14dc25749b1a9623ecc00a4961847a484a096d32328fa04b2402c953192d04b6991812d1362484c31b9224825b019409693232966401c52287010fea367c1138c0526124ba44b089e513d6362c446922f17ea2012647c065191d3ece31b801d01163ecaa59c3b1264543468688578a9631a143438082a95f124c76a4db582fe0b141a383f897af2f5c3d98db5084a005288ec3c70c3e0a623bfd1e31cb21dfc88e42f185e20912a56c799295718ac6f454a9861a3d361bc8f4c989b529c1ca8c4ca94f1c4c61654a58c7a1e946f447af8f5e1ec400a4e79803e00743fb84870aea15ec0d78e78a947184c73e54a18476303aa4fc6110b41478625e91e0a93b0014568531f880a427a7e3d31f16411f4e3e98b2e88b70aec160845a9973342c2fb8cb91f8d526e04580890f6d52662048b108187030c0415497977218bc5e9501da03a2bbaa4ac8590362215aa49cb1f061e2be2728ce51165d4b4e20c92d290a7291448b8853195d37766ee882ca7530bcc17287d892a71bfc24789b10a564ea2100c511050223f44a9807b0c3a0802a1cc7072871524656e874d15b1523e3c18d7ca7c717dc9f151039062440c417503f81c640fa891d1230b415236238806ca9170c243ed5485a90a0fd41fb8c591c65521643194849c6709ac7195489a27a20caa43c9b50ebd521641788310efe09aa06ec0dd010518c63bf8e3c8c5f18bc31854318fd61fb4a1854838fe6219c40552a18fee4b227afc67d0ec23d7a318c63100290ca6950861f03e20ca4041547d872628e25e6cb53179a0cb43fb947c979b0cb43fb8b53278a3bb46628329179a020aa3ec67d1dda33147bb832908e6020aa3ac79b0f3a0052230c87908c221ea1ccc715073151ce19083c6a13f) (ReplayFast.packedGroup 6 0x27545e189cf047e04b4937874b102a30dca4895052396059c1ab8c610826023c41e843d0f0628220b3c12d186e472c40a950508d2542c2a081c713b222344ea8bc3139e314411f926f0e960f9440e85bd0b9e059c9c0843f05f21f6c3c18e230d96183c23f85b3053a129a61bc629186d11a611f81c7139a30a49f789cf18a254944258ced08d2543a676c4131d4130de11f81c7139a30a49f789d51786273c4d3812d24de339ca928ced0dce2d3454d92810eaa283473e8deb082630dc68a950f211e23d428893d3190130dea928ce7047e33b43738b4d0eaa298c54d81c7139a30a49f789cf18a239f49ec950b0a82183c40a83e51bda2074a8385bd0b9e19749c08c3721a64f82676c249047e071c4e68c2913aa2f0c096926f06ae48dc11f81c7139a30a49f789d9111a339ca92936f22be300443d950f120a023ca97457387ca176480a41c7825a20541128715038d0896a82829a838f071ca8385852a0608fc096926f19ce205431488030dce298c54d8225071a3c6c96f92690aaa0062112c1c72a0e1604a8585410b0a540c02484b11d82121c23e806b00d204b43ff802125be15cc0948ed7044915ce0e39507025a49bc40a857327d63c6a010c487091601248068129025603640e1820d19da0082314c81506e23c6a0e3ce13100204b411f86e725022a6c5a686eb23961b9441b87ff102a071c4398d750eaa20dc11f812d19ce54943a588151e3648dc692893913f221ec44689050c523b0c17c9101087a47ac96f46298e960b3418293a9060209cc880838d25bd071e400823f0dce2d3409691cb0dca20dc3a588150a82434c7fa93491e3648dc69289f9111a071ca4d862d0fb60be4183843d231653620e3c23f0dce2d3440a8f1b1a4a27c462886e50a8245648878837038e46f421780150c5246648b1865d1cfe24742de90dd1ca546f6673823f0dce2a6ca928b4d0eaa04b49408801246e24e443d8905102a3c6c69289f9111a1bac8e586e5106e1d2c166830506021f6c21b8f1f05de0f2c9a895269feb190c2a78ff4a2b3121c9f950d38c86153c02490d31feb45c496f8b4d0eaa04b49408a9b14c608fc9378ce72a4a205478d92372a2a49a46be893904623fd2869c0e7071a51849084e13902a200c1b1950507120df438a950325be384c02480e7237a5184869918b2281415e2099056a1f3205478d92371f26207283fd1591039407e43285b1294a532a763c46529213a9e243846b20fd33863aa8e7d141a423c5504c61825a49bc11f93f119ce5494a87950924b22d325ebd18b19dd14e62a08ec685cb173c753423f825a546a04ec30d18c20272096c8151e3604b43cf8ef90f060b949e3840f107a08fc96f83e1220a2fc4a48947d2a0508fe40a82e5082e4f1a096c81505ca4f1c78d812d1df22f5c438950b047e4e042e18d7313e231446898538847f205417293c70df21fd411f881104ca105c1ca423f902a0b949e38bd710e2542c0968ef9246e3c6c37c87f528fa2044a48839125be001488289ef1ae620fc9c0860f295e480411f814f1c01337669f89de97af20541728c4b278d14e620b92de825b205417293c70df21fd43a5806510ca4e043eb85392a1614744f7812d25be203466e8ce12a05147643287f517ae1474a334ce186c62054a618f1a8a7320541728a61278d0b9640a8f1b203e542c1728ef90f3e1fe4a969527080a407ca85881505ca3be43cf87f92a5a549c1e88f1b062a01949c083710a7224dc49a8d8b18f2314449492eb1ca60e94372859719c114e6a85952d2a4e0dc429c86e5100627345c490f91a8d54b64348e390c5e215a29cc8690e961f643eb82f90a723c7ca33952692730f9441e8d7d13f2059c49c42e5a03e542c40a8f1b0e9654b44f98c7925d61b9417286291c150b962a0848f1c1618b491280150fb60b94303552f860210f2a96d237107a1e0c40a8f1b199e54ae3079529a39e405a80fc5872a52540c80f9224aa53161c75c9502aa4f2c643a68b14aa4b1d5c3a98b4caa4718a43168014aa43489403f8606aa3f33ec32d551d8c6e18cc00a4ec38fb23b0c3db412d8e22391c096551b96961d345aa412d825a0cb43218004825b20541ce951d1df2546c9c0898f0259547640a80652702546e232951b06f6540aa8dc7f70b860f5c187839d2892546ca8380cf216e540aa8dc8151c9e263c77c5519902a54148e59014aa271ffc2329491102a4f1c5a58f1b2a2608bc1c892df2a2a545e7278ef8aa2b205478d8a9b144e298c91b8ed8aa2720549e395131df221943f9880eaa2720549e3927d0dca39c2a88c7f719a5499e00289eea3070c5c8c140fd8ffa499c2ba80ff01fa3b2201fc493092a1ff401f550baa162cfaa87d50d169a1d645d1550d8eaa1d341a0550b8e9a2d0aa84c74d0eb22a8c44a8b54aa0f2ca43a68b24aa0b541ca828ae0aa0f5244a82c36d1e354b7e96f8aeeaa072b143a68ac0aa0318bc42e54ffa9fe069c00d54ffa6ee069c00e54fd860e3b1aa7dc7771be532de0558dd886af32dc3c78356807b21bc01e46f78dee0022a7cc36b061a108274ec30d06d60fa474e9014a9ef103c4b254f58c3a104c41f4ef787c2379266fc9ef14d22c6a4f7ccdf14c253d46cf8b1d27062b9ca7b8ab913de2c4c77b89eb111a3b347279006a9ef337ca3e8ad129ea2b9c57d89ef142e)) (q (ReplayFast.packedGroup 6 0x1c2c7238e4900c62be2724c70b1c8e2d246cf8d9d06ca0f8486e94271ebe11e40fb8e49194543761f083651692367c3858b6121a6392440e8ca313ca07dc46e86670ce21adc98c8b5aa1a726448188d94a11f0c3446d4ecf871e3b3a841cd9f16cd41c606c80c2a01319ec8524ff581060d2a4ccc7ef0d0e1a14041899896fb11fc5be4fd5a3de382a7d9c12f01853df67be8fb89f271a1434380829ebb104c0db922c99673814330840319664bba7a5ca67153e28ac58292ad29613cf63fb92010af618b48f24f1b8de63d2a1d7c7010fee1a0c1d7879719d65474a3680149e0b1e5c3a14ed781ba030a5dacbb50c3e16d42dc852300292ed60a68bb4896b023411c92ae87cf0f9c7ea909a85fb0de417e84110f1a12d2763d4f5113e43b48384eab9442418a750ce85205d318e1a8821d18c615b41a58473221d0d461a68ea106a137de06a80071bed38169fc866109961d942f585b9109e053a3ddcf770d721ad40f287bb1c093a863f78f05221d39fe73f8e619cb20fd47304e7f9cfe316407483f70ade1acc23994e69cff39fc2b34e858d0253ba73fc47b114139863008e5918b20874730834f0fde443c23986ba9cc3396410e860118b215947304e538efe0c847298e590bda209410e9489069e398635d900929dd394e3b98cb09c27123c705867b0ffa1bd49614db18ffa300c07f9341266534863c1911299cf271476249878ff637a442c84231fe103ee5668ce715ea261c57886eb15ca2ad4a2792b1139a30a457a80fb0c1e34846678af881f72bd44ea8bc3139a2e246d880f10dd608bc70983590fca03ec3674e138806254c3fd885f0f064a5c5208af29b631bac117835f06ba100c4a987e50ff634847428d929a4318ac2c38aec9a3f18bca11498799ce2bd40258ab50b0e2bb4247898699cf0e54a884caba46a35ca652cd9700ba44e2616c30d081e3e4c5bf49a3a75a1a0c99342bd857a0f12433c5cf112d205e3d3862e8fe70bd498947c190ce1fcca41862b0f4e1e943e080150cc6068c75547f38fe6219c315885685a72af40678b20849b2c0c583866b047e04b4126951105a60e5420b8b051c9e2c34403c62913e2266c7d946ef9c9e2c32314cc8b18a21a7c40c845f24110b4ea888363049a08fc55b8a4f14262a1c5838b03025a0924389838f15ca0b4c6168b0085a70f8433581bf251a2dfc4f289e713d6264c48b909d1356223434f908303fa3b34716843f1206241416988f510ea2e942228d1f1cc10936581824d0c522b3c3748a39160918a673a824d847e2c0c1268e4f161a3294096838f15ca2dfc4f5888d13be30a41f08ab7160e21c44038b011d9a18a473e860f28ae4b9a314c411082609245278a87160e2c0c3ff8b050dde09944d18aff21da227c25e8be6849b0e5456786e9082e2c1211fc12d16062c1c335951106c60e4c1c88acf15ca0f845bf8203044b27944c989170d4a36c419d412d902a3c6c40a8167278e08fc77c812d044a540ca89874d154629ac673840f049a4b7ca588ec6849b20540b393c7044a53aca81423f902a059c72793c6844b20540b393c72a2e20540b393c7047e3c6c91b836f038e21c4a8581bf0fee18a496f8c47292208bc126881705660f941128a0d13e6362c6c3835f182e3202112cce72a4a089443d895b047e04b45358b4d28a21e443c79445174602644fb86191eb9205e11f8ce72a4a505c5358aa3169a1ba47b9424d902e191412684388c5320540b393c7038e21c4a8587f71e360dbc91b812d07c20c345f890f90c8a14b20e3c81502ce32949e34167838e20540b38ef90b0e542c14ec8690ff618ac61f8257995615d20e3c1c72a050896a92806f00e201cca8741c7902a059c77c81c72a0e1604a8588690c56360ca52829d0029071e40a812d038e08944ec888d139e3144a8281671df21d2c314950b0a8221a412b92df07c2344c2de865b0cca18bc0da87a7186f30dc21f425784ae31862de914084af039c40a81671df218a4a8588690a8204b40e3822513aa2f0c44589cf18a2472ca829491047e49bc3a590151ca60f2c190834f03ee3c6c6c9822f0f06095c61bc2f90fb918a640a812d038e08944e78c5102ce3be403293810c86170c68995191ca64b7c1e58321100245045b7861f09fe05dc30441c7838e20540b38ef900ca4e0411f812d24de339ca9287150c52542c2e185870b02540ca838ea7100228541c692df1e36344c4f283e106e20c346ca901511ba328c05586e70562035454d8f3c942b0c14044804904e608e42258d2090031fec7f88d81023118a638a881502ce3be43a5854110d238dca7e87d70c5e1e945eb80152a0e0a7640a81671df221a42a085850cc6070ca8141c7902a059c77c8065270204b43a583e50b9e20744f289eb18f222341128715053a071c2a088691c6e14e431782f9298e198a0e3c81502ce3be403283e52702173c40e89e518f20a7411f81c70dce04b41128715049227ac446891702b2014ca858d750b0206f402487fb2a0e38b4753890511c211a496f8f1b06d2365410480c5039e112c8684469871a48ba14ec801038f20540b38ef900ca0f949c085cf103a279463c86291005059e3ff823f025a49bc40a81c7139e27544e68c51178630a40b386e500121c541ab9381292253d450a8c6082cf11a4a858541038e276444689cd1852) (ReplayFast.packedGroup 6 0x24a41878e930cf1306681e93c28cf31fd449d41d79dd631441eb82ab103a173c0eb8e7687cf31441eb8c191039075e2768eeb12520f5c18786791d2624ea0d0cc5105561d2c032832b03ae06840968b5d0eaa0f9a60cc5bd18390f9e1958eeb125224541eb830f161203bc20281f727864a647e0827f200906860eb81a118a20aac3a587992071075e0d08c5107ae207415584ed1dd624a448a830f06fa346c49d8c19066a078c1f390f503ae225c87e86770e460e8c1d48405014e3ff233cc6790eaa323a0d0cc5107ae207415584ed1c36190c032832b1dd624a448a830f034249541be8d1b18320cd40f182b10aae411444b8a571d25068662883d7103a16f470d88690c5630fc32f81a122de15aa8f2cb250b922cca5bdca6f14662dea802c9a7125229bc5198b3916122d5c7c7813702723cfc80287530f0d40e61958929061e2c2449d84050cce29449e14b978cfa2e5a42dc7eb10b53c163d2863d10b9323e4948f8f0e46323a749c5971f52074c9864e1b80ca31441eb881d06563c941be806518a20f5c40e8915061e0cd40628815209e4682647cf3f07510cae727832a8feb0ac490f903886571fd41958c5107ae205411294a7222d2ff63fa832b18a20f5c5fe8b3d1bca2cba5fec7f518a220543e091a11ba91fd61958065044a2ff43808c8f065601941128bfd0e021fd496e891507ae0c3c6574bfd8656019496e891507ae0c3c991856b018a479419a497f83ee0da2472c07502790cae4948c51061e2dfc2048d130e964f0c94c827711ca1a3c096832b17fa25fc59393230cd24c4c590497f861e31446898b7f0e9624a420493c304ee2394347812d065624544ff929902c213b482d88371dd60cb41ce897f0b1e386c50590450c86527270dcc51061e344c2de891507ae1c4c3fb8caf902215ac1b18e9292ff31446898b7f0e9624a420493c304ee2394347812d17fa4a644bf8cae8f371d0c3a3879b219a159a657c68f122a0c3c196839d1b724c64657497f873a263a195c91518a20f5c187854f065634446f2897f26462ff63418f0492ff245462883d7102a36e4598881329b923966288d131252102494c816116fe13b43a5830f20b63bac48a83d7102a386c60c8bfd066a226c0fb89b30eb61c640968fc111ca153c2ab932328124972472cc5116fe0c3c494840920b6344c2768eeb2532058448a8e1b1832226c4d9875b17fa4f0c39188e503a60824124805912fe39d66288d131252102494c816116fe13b418780b51276190c2cb85de9c37386c1b18e749dd73bac547809518a2344c2de856b018a4c2298cc6692627165c49d4c1d922a3072775cc511baa153c2e985c9152e2a4c7758aa726461fd498980cf14f64c64a788a9aa633245440989ff14fd4c4e04a93099ff22a1a775c91507ae0c3c775855726253bae775830f07ae172448a930901924c4e19a836b150d4c26187893b18a20aac038806f009a24a498488c511f204f40f0930ca6130c3c49d804f122a238c68d90398d2a40e2775cc510b923bac155807100de0134494891507ae0c3c1c08409066a4f0c94c80c90aae04f449d88c711f60782976c5cf20293c262368f089bff37fc40c52dd80ca08943898c8f00ca178c5a485ef1b3e2d9c11285bd25860d8c1c9838f15962be40df83e125ba4bb4803907ea5db0f842de8ec525be100c83f52dfa37e2924855891d19114b762358d970ad94b0e0328e75044949ee10c9032a46f0f4480a522f829e0f1a8f5cec5078d47961b28b0ca3a30894571838116c94716a188ecea37b4b747d585b8a31b1f9c2d141039c16300c0d7810289532dbc2b3856d14da012c041806d090e12a28b1c44b0185453e37a8008a293120c28785150b411e4e8a491df0f252efe3f7830b177d45269ee882ca22f30c440e8b66a1a7060c0bf92ed09a6030a865c5e3029a189c2da508381b615b27f4c01f0d1614927abc5ed106533863a98ce09ca30b140bf806c9c93053c2dc927b176938be9ca87910822453a709c75722923d1a492c67d0d6e249435a410986be04242b14c2f8a7611dc2584b7389360492492c9d308ee11b429249198cfa40443b493590d6a433423b846d011a24942924225844a1c2c48c8af916e611e400b8f57225232b42588e2f0a7a47425b9c22512322be43858063234a4c2248ccd9f16ce08948d283e1123252ec68989e5238a2b2c586830d1c92394470993229233367c5b390d3161908965b98af9044a367c3888b67008b0f845a98b5b0cd22b8c3748203161a0da4617891908be222c5e18fe91ba6011423f84ac92c3080c1bc83e11a263d8465189e50eb20c4c18889172196445a112cae316a62dcc57c91a51b3e2d9c11294bb1ba22c32112cb7315f2367c5b383e115c60de45a9820321062d8477c89610cd60892841c6ff0fea2e7c2448683234a2dcc992930a96e72dcc6cf841716cd38268c6910e96e72d6c8d28ae3161a0db4a758b731c12420a5b9d163234a2d4c5ad8669161a2b8c11794eb00961fdc374808516ce334c77a812d16e618a42de8c31133615ac367834316f93bd6a23842a96e72d9c5a98669025a3bd4388862908be266c5b984aca2c74694a759308895313ec2544c6381ce318a847d08f1619444e06d856a91ab23540e045258e861d1c29284d4a1f301ac2819320a1bb36345d84e49a9e6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc0288071009a01bc9788ba302262a0c3188aa710ce2aac47288bf153523961c082030dda35b44769002917f18c455386f119ea11e45478581152e161453d8877a9c221b2433c113150618c455387f58702013c039805100e201340378d6f0682080c37684ee8c6318c43adcd9f155518c697881131506013c039805100e201340378ba306a6177e1f0837900c3018498b435380e601c40378051009a1d2ca86867b0de61ada089c113154e367c2ef4113870e013c039805100e2013403792f11746025c04980950fea03143ad8aab0c620d04376866b20fa273c4ea89d713b2222c45f888d04b60d4c53d906d02250d4e04b809501ce2a3c5438581152e5004549854312760d4c21e46318cf64d3c37a80e30c6239a23adc7f5018a4bc443380e7151e160454b940129c22a4c2e4875b10db48944f1475b809e01cc0288071009a01bc3ad834090cf024c039807100de014404a804d009e29ec9a783411806223c07889d7117e044a3fac0970fea1b943768a9b0cf61adca1c874b0ee629745438aab23362a2a3fac34f0796321498b475b825a1bb46ff469588ea15a2277c4ef1005177e20b8aaa8a630e0483e44ef983e400a1fdd01112324ebc8c243e7857609aa1d4c46b0ad90e0e56581a116ca1614597432b8cfa38f2155c0830ad508967a4822b1936145c241420b851a0f1a0f1c67d0ec2453c65041e183c2173c2e6889a83c3207440c83e50eae226a0ebc06d231631f20d0c1a1294e08920d0c1a1044a1c4c4368e7083430894389819703ae068457c81e125ba159c9dd856a83c308945658b0d061a367c5b383e106f62d240df81a116c2092451d8a77155e2cf461881e303c2445c83f8ca3019627a44f5840b081a223421f8d2b0ada0c048f0845f1206241444f887b0a621d4c27741a1844a367c5b387131692092451d8a7703422cf4618820b1596075c0f081bf15f2031c1bd83e11a2641fc58689df13d6401c205830d111a328c21f8d2b06022f34481890703fa43647d4908e8417119411241e3818a07866cf8c3116ce075c57c8d951619075e5f68224834308945a492dd0ad603140d08b1f268e132c26981d7159606fc0f181e115f1078e7fc8b0c83c30e3c96141d79b3e37bc9b380db07f63ac403683070415068696e856b044a0684565839326ce329c75887eb0fda213c4ab8a1901b6005414a814d25820f220d0d2dd0ad61fdc586822506de041406292dd1b3e2d9c5a48c471dda2be451092ef07c216e47c584d3122a4c9449a88771c4d064e2698ec481670cac19681a107062d9405980050c8624541eb830f23a20cd40f08ae303f23ed45268a7700523bac62882ab103a13b40b5888321fa25f40eb81930bbe19dc97b40b383420cac1c18b65065a09240f180b3259a0ea2059c1e3049206841c181e100523bac4948c5107ae0c3c5a48c230556207415884ed11061fd4463893b0eb602cc00381d326d9078e0d0838306562d9448a8c5107ae0cb440e92cd03c50e0e433869518a20f5c40e8915065a481479580b507060f9a433c69518a20f5c40e89150492219c1be81e290cf314415583d7103a13b40f080291dd60c3c3fa893b08121d6e62883d7103a078449493c32532074c2cb80b28d2b314419582ab07ae207427681e1056200a47758929061e29bc20493c32532074c0b0889b110634544d9897d0d2a24ec2cb8fad0166092473a469585621a54391875a832707840148c5105560f5c40e84ed05623bac68a81a1061e0cb40eb893b000a3eb447240b383c2314415582b107ae20742768eeb0052226c47e889711c6220c4638929061e082469b8283016604f403a8193183119e62c28abe87cf078c1d4c30f1dd607840148c5107ae207415584ed0fea24ec1588643122a0cd42ab904507520f9c52b438383c2314415582b107ae207427680291dd624a448a830f149a10241c09299066a078c87e8ffd0aae0e0a1d4c1e118a20aac15883d7103a13b40148eeb0cf2219a1c1c5972089078648a830f07ae0ce40138d911dd624a462882ab103a13b40b581e10d1e323c6fb888321fa231c45a8e93070624ec39183a30752064c0538c1d02793a4e7758c5107ae207415584ed122a0c3c19c802703c21a3c0b58df721fa323c0d0832b12522d94584893b08323a4a7fecc51055624a4187893b08123a4e39193c29bef245418783d70672314440e855d122a346c1958b2b18a20aac3a581e106561d547e68b5c991f245418783d70672314440e816b0b7a0aac0628d9106563bac4948557015637dc153905b0752064c2cb813d118a22cc6474df78156155c0b585bd09da03140138883116a323e06a83832059078648a830f07ae0ce4628881d02d6009c6c881e10aae02ac647811101a9323e62883d7103a0aac27681a11dd624a418788af116a23044419093054e416c5a983a9083a165c09e41e1922a0c3c1eb833918a220740b582ab09da009c6c8832b1dd624ec0f08383018e29bc5a790d9239907861878c51055604b438c891507ae0ce46c8832b065a07849808b4e983b379406a41e198a20f5c40e816b055613b40138eeb12520c3c84990911106226c46388b511fa37dc14185c903c12396321904483c331446bd83d7103a0aac494830f0aae032449d813d03264f0c94c88e503c119e662883d7103a173c15584ed1dd6) (ReplayFast.packedGroup 6 0x3ef418689ed123e0f842de8915195d003e10d800f0d79078e81982191cb1025e02685c31d1620742d085a3056613940af90fc812b3204535409384b2291a039c6810cfe420a038c31724c501be37d8cf905ce315a030c089285501466cf8b38809b0134553875b012629fc0268aa700a20e3c5418a87061a0e4c53d836307c2095449b8935122e314419a8d11018a2a3c790856a80a3013455387f70126329c53f404f86ca376a026c04f00a201bc0388073009a01841a080950dce2a7c04b8a97091e1b9407e93e4812f17f4555804f00a201bc0388073009a01841a080950a821b9c54f86e5150e13bc04b81e503c62abc43487bd0fae2a2c3a5919a83c7013c028806f00e201cc0268061068202543738a9f03c6089c54384ef1366103c49b89331b1630a41af8ccf01e2183c7f047bd8ff223ba2fed11f009e0144037807100e601340308341012a1b9c54f81e3044e2a1c2778a8b2476392c5578d8b126e26ca0f2c04f00a201bc0388073009a01841a080950dce2a7c3c1879f10ce2aba04ac4ef100602544ec888d136502562778803139a2e242fe89d9111a2abc45f840303ca1e7c04a41e583c613bc98b83cb1d1a4aa412383c10fda0c845dc81e48bfb078c1138a8709de392c54541e595060954555409583c6024c53f823d09de025c04a87f903ca100c21e41e583c648f442f4113891e36c2030ca8709de024c53f80970bfa2a3c089874b0ee61dd46568aab00c2466c1f08a8b1506086c0748a5c8227044c0498a7f0e12078c1138a8709de025c04a87bd155e0794201843d126e362c72590e315162a0c66488ee8f7b024c53f8709150e01cc038806f00a2013402789c113662a0c49990a5201230a433e8aad1a4a2e8a0f2c86927525404317879f10b6079412346658f7a19922fec113012629fc384807300e201bc028804d009e161453d8ec1091e2ab42fe87eb00822a0c3fa89c183c6089c54389b3081e4ed449b4113952e044c54b8a15155e024c53f8709150e1fec4e08405151602ec0498a7f0b0e29ec23c8ea7210527060f18227150e13bc0498a7f012e025421e89371b16438c1ac8a830616270250ac1e3044e2a1c277809314fe26cc20789371b16438c863858115060c2c54789c184362a149f249bf88f229b20f2c1e50d6d26ce54384ef012e0254207843c83c7024c53f81e3153e303c90986870d0a24669129099180523ae0788fe090cf2a1c277840f26de3d8c41e41e390ce024c53f87150bfa2a5c47588670bfa2a5c0f18aaf012629fc38a8a8709de025c04a89d9111a10f498b8403080a0f2c5458581151e24642c38a7b00923a9c4008a15060a1e9c17b838d1381246605d847922ee15b43f7867f01720f0a475c4ef012629fc2c08803151e161c3738a7b15362396753917708f21a0484141e3950e13bc3ff807300e201bc028804d009e103c9b78933185216046b98d25151e2a4c55181e311c917f60498a7f0e2a2a1c277854111d62aac43785fd155e103c9b788bf12661b9c6148a9b1a4a380c55145fd812629fc38a854111d62aac43794971c6e23bc213862f0bf923ae277809314fe23ac49b89351266362c63c8c511852200c48c8aaf10d238dc477862f1516196c4abc5bd11e124663738a9b150e024c53f840f1a4a20f455186c50ec219f48718e1891df21a4a968e390f4a347a475ca8709de025c04a843d1e3e100c2078a8b155e21a471c88ea91db462c81348678fea219c54587fd00de01c40278073009a01445568a8709de10649b788bf126e24cc6c58c291c961b145c048e5917e1b9c1a048bf950e13bc45f486789de025c039807100de014404a804d009e219c3fe8aad11ca24dc21e48e5812629fc38a87eb150e13bc04a891718f2200c3738a9b234e2a3c2c08585152e29ec88f804115562a0c1f0915b0aba41fa45fd2eb18e64dba433ca87081e1fd63fd8aae8d671c3c8d345df81ce2a1410b921089df0dc454343538dd6200a089c581151d024e0498aa700de01c40278073009a01440898aad0dd60d4c1c3880286a7024c553838713aa222c0378071009e01cc026805102262ab40498aa70dd60d4a049c0930eb509561f093168127024c1b68a868127024c98b936f07a22a2c543840f203e2aba049c06f00e2013c039804d00a2044c5568097012624dc49988ef185213bc37286e91536391c55785df03ee2a1c11782548bbf01bc038804f00e601340288113155a3d7c5d18d25150d13be477806f00e2013c039804d00a2044c5568353812e024c4df42239a2616f48d2902726464682089c07300e201bc028804d009e4bc45d18113061613bc4338a8304462a9c6cf8aab07c2177c98b8353126e07dc75e422390ce2a0c27782230d661fd47e08aab0e960f8403046b390ce2a0c2778113061607dc3598aab07c2324498b46b390ce092408981e9043e0b1411186f10fde3ddc3598ddd173621bc0028ce71515088e4338a830226013c039805100e2013403792f1174609241a088e515561fd40f4822290cf044c12486318df63822277c4ef154e0d8c51c44ef86ea2a1a089c63110ce2a9c08981f7009e0144037807100e601341a086ed070e13ba433d2f1009e0144037807100e601343188ba31b3e2aaca868d9f1556105c2ef8a828c631ff41248113091e1bd433d8f030dbe1e8c7d04113809e)) (q (ReplayFast.packedGroup 6 0x3ef48ab8d471496103c5298a7707de2f7a1ffc1e5000629cc0278a6f148e0cf4521858714be17dc01a83ff14cd000e0278a6f149e00d45338039006e000c52d806514ee103c8ab8d8b13e60dde6bb8cce800701340278a6f149e0dc4523833d1486000c4fd837714963ef418683e1123e38ac628891513b220745bf83691d3e4ac42e682b10d36195a1bbc1e5009e29bc19e8a430b0e297c01a8a6706ee0ebc71589d907ff4ac4372856b0ffa040c24793ad22710ebe0278a6f149e0dc401a8a67007200dc8ab8d47081e294c3de8a7686ef07942c7804f14de293c1b8833d1486161c52f803514ce00e401b85bd0bea462c10b837722ae0d746a38403081e0c2c5298a77226229740488dcb0d0a1a1c0a490e486ef013c5378a430b0e297c01a8a67123e38ac62889d911e220649588a530dca4d3c4d18166867b00d404a8a6683cb013c5378a5703ca0cf21bac62d2449079601a8a6703ca025452341e594ae013c537803514ce07943768a6306ea160443b8a5e86eb013c5378a57067b161452141e5809e29bc0f28375149d07960278a6f10060794527425b8f0654aa0f2c039139a2e240f28a77006e34b20f2c03514ce079452f82558c56473c8b441e5809e079453740958e06024e24780fc809f00d45338c4b1b3e29cc01a8a67006e219420b8a771496013c52d8093148e099452783af0b7a27b2049c03514ce105c37c82491ce2485c1ca404f90e2297c01b86131892293a01dc67b100900d601d804f006a1b946ce403580761fdc02780350cd231945314035807200d49f889a111e602545318255012609549f889a11c5600ec0278c8d06c63ef212ac03b0fee013c5258e4314964fc44d08a47149e013c01d9271148638ac01c803706e60d741af831513de103c80f8a76812b00ec0278f6e807729bc1ff8377148629bc01c803b012a297c6818a6304aa293c4e68b890d7e00e401b825b0dca1bac6fe8a47149601244234255807600e46818a630b020954401409594de025453b87fb009e00e401b803b0c5623bc5278a53080a455c277892314e62f0c19e437794de161c52f8a6f012a29dc8db8403149e29bc1bb803714de013c04a8a77071200e41af892317861fec01d862b11de294c2778a73067b0cf422d878314d619c436944ef806e00e41af8d8b126e247c62888f107a216f487b843886ef161c52f425b807200dc2774095949e0254521837704b6291c375856084b70ddc2fe8a63007200ec12d8a6b19022f0c4fa8d2484b71c2488a858514ad0256527825b14be0dc401c803b1a06298c3688a470dd6200c2c089d514ae2f0c383911501291b4601d80391a06298c52780370e1234b401d80391a06298c4918bc3190229ac2c087610cfa328452b425b949e013c35f8039006e00ec2a0825b0dca1bac3738a4714c60124368840f06be248c6c58bc313e63204535876103be1f5a368ca4f06c60dac7398a4a84b7096c4ea92ea84b7013c01c80350076222c5e18c8119361b445358a630f061d843ee87d705f21c24523837504b517f601d80391a050d0638789bf08f2486410c946485a31ae435e87ef0d0219fc65680dd069d07962c08a56809f013c5378039007607941ff8d0283cb013c53783ff14c6293c1a08a57009e29bc0f28a4b007200dc01d85fd0dca1bac1688a4714ee103c8ab89231b162f0c4f98c81199e1614535860f148619f42af91ae8bfb013c5378561807200dc40184ef93aa27345e18b89235a4fc2168c04f14de21a41684341809e29bc0f28a4b007200dc01d84ef1a06298c1a089cd1712293c8ab8d47081e294c53b87fb1d424b22277ca6f07ff0dc4527434183ca292c0278a6f10061b9412ccea122ed07960278a6f03ca29dc0328a5b10d2218452f8a730b860df468989e518f20962168c58114bd096601d8039009e29bc6818a630b0e200c2c08a4304ab1b943758a5711ca291a0f2c1e514be00ec01c804f14de0df46818a63149e3ef448f89231c5624545e189d919024bac53586e50cfa1d8443786b712fe29ca0f2c03b0072013c537837d1a06298c41b864310e6293c7de830d123e248c6c58915178627cc6408d730b0229ac52d8a570bda0b42027c25510ca07945318d9f10e2297c5398a77007200ec0278c9b134238ac02f8a4e809f1fdc01b86e9148e42dc5218a4f037e103c027425590ca29dc0f28a630fee00e401d8a4b10e2297c12a878514d6096464d86e9188e291a12cca77007200dc4d08bc31c5627d412c8a5320f6293a12cc3210fee1afc77687f10d12096452d8d73149d09669918cb3029e020c2f591bb237d09566cf8a730cd21afc01c803b0da6266c5e189f51bd620f441d89ef0806183c3098a5b264615847028a6a84472e7414a83fe83cb096412a81e51b3e20dc3fb803900761c14602800513de088c6408a6b0ec22a547af89d30cfa1d1c22994d28447292c53986bf13363144111425584aa367c539425584aa09664328a7684ab09544388a5e84ab1fdc35f825514b64c8c70f8a4304b220244e842598fee00e401b803b1ce20d8c527840f06be248c6c58bc3126e32046d68a6b1c0e27ba12ac039006e1c147388363149e103c65541e58fee07947678a4a83cb367c539886514ee1afc0f28a572646296c2e48d9f14e600dc4f68a4e83cb367c539870d0fee00dc7388363149e) (ReplayFast.packedGroup 6 0x2ce21a8c0e7071a086c1a8438b88f60e2a26fceff09be142443d842c981735cc6c690c684d311e428184fb04d240ca075c7f7101621c472380ea857f019c60682bf17c51eee33d87f70f75292622581248eeb056c21c473981d23a147f9806c8e1b1c1c81946f7a65e2be20c2c0e503091b5e0d78d048d9b2bac89d8b1089ef19fc34080d887171dd435e436b86d60c343c7879113ca277c6c58c791852200c2c394f90d8a1b044518dfd11ba22ec05780f681f328ec5158785145d0116898861e801302240a68045003e13dc00483210d9a06c40d68e010aed002627b8045003e053400485ed181616d48de84c707160fcc07c400989ee053404480092a3a3804900400980ca13dc8658045003e053404488732a3a4ee47008e3b0fda1ff4a4d80090dae0f1c75682b70fb11b5e27b806521960534044951d1c0238ec3fe800929364ee443982c105921f6227bc04517fe134c3448c0b237e0a3498d82c918cd0af608b856c822b472c6ff408b825a2062022c14d09ee16d42f681152772019476290ab057a0a3403082c1058a016c1e590cb035a100c2de808901161bdc439870d0fd61d0c3c1804503ea089c36b800905e24ec42bb849d04ea0d8c1238d7d16c62d646138b50848f2d945a98c2716b5011615e814d09ee4ee414685b500ca3b14855806100b61c343f587430f061bdc2f6811507d60b0416283cb035a100c2de80890186036c9938009048e0e6407d84a11afa0112386c14d09ee16d42f690cb1d8a4ee403286f710e60af414680610582016c2dd87f10d061ce400487d88def053427b93b91d8a397485544f7857a3b140d881af14921bdc60542bd811618dc612421396c634dc5a74115829a022c1098115057a3b1438690ab07921fac8df93b9181606bc37b84d7268613dc0f3942c8def05341e190ab09961ac4869806c857b0af43b08b93109e0a348df42bd88e619fc00f8213022a053404486cd06420af41c593b8857b4fa437b82bc8717007c04491bf0532302c2b78c67098e0fcc68b4213829a02243fb80bb042646fc9dc8c0b03620e2c2b7870d098e134c036829902fe319a386c0bb29a64d0a1c5c47329a6430a109c7f7029a084c2398ec529a64a7485542138fee02ec0a6821321561fbc19093e90e1a0af61c586bb05920af2109c1b10e0a31ca08acc850ada05340d893b9035a045494e84730ec23b1410980c2990b05340d885b5277215948a78c7381164fa4a35867f184931961ff88da98631d543a98866983f16a42d289fb0b8a225a60ec01500fe0bb46bc4c19a96e247a607d3e70e852f7e43e88a2979b0f7c9214bc19d322c9a5dcc365055a362c0084ba590ea219a4fac99b178631444fa8ded29ea267644f88668eb747943de41e18eb62d2a038cd891339000e0018070809b01340f04b7b809a2dea5cec04d21f92e3e001804d29ed2de60268ce0955f000c02690fa9557000c0268ec692c301340018960954f013400191e0954701340018ba4953f013400194e8912b013400188949537013400194b0952f000c0268ed89527013400191b4951f000c02694a8951701340018f72950f000c02694de8403000c026820088c3013400184609507013481d49bd800601344de4a7f800601345c74965809a000c4b24a7b8006013486440198006013400c499f800601344cf4a77800601348a84a73800601347a6432f809a000c197415b800601340ad4a6f809a4d92535c04d1ced299e001804d25ed298e0018f4294bf01347d34a5b80060134a224a57809a000c9344011800601340084a53800601349d94a03800601345014a4f80064382216c003009a10b24c2c04d000626124edc003009a276a526c04d00064f62525c04d0006343a20ac04d00061052523c003009a3cfa156c04d00060ab2521c00321b128e6001804d21d9285602691c893f7000c7d449ed800644324e0c003202526ce0018fac8ba301342e849a3809a000c7a249a1809a41124bfc003009a3cca440c00311010036001800c90ff000c43f4879800621e2479c04d00063da2472c003009a3db243ec00310f921d60018874917f000c0268b789147000c02688a2913f0134001889e9153000c02688a89133000c026889880f7000c026807a91070134441489b809a226a02cc04d00b1225e026889690f7013443d4867809a3452423c003009a3432404c04d17812016163912c8feb1c14656934c8f7b01340018aef160648ac5138ad91e9a2d423adcaf115b63d2c5ac4703a7b62062253cb4f16562d5c3348543094d17f62fe8b4e8da32db491b4657951a13d47f445fd96ae19a42538b568ac3462c8f3856a89df367c58544a796362b7c9948b0888b70fbc857910287ff4d8458d43afa6aa2d6a1d4c715094d0cf65b28b1b16ae2d3c58486691e610a963a48523266d079634286872131049ea7f857a809f03642258126807301340018929062a2e0477384191ea228c421085191e6601ec05780ad11fa24ec73183ab054a3d9201bd10f01ce0ea201ad10f2971000e0278a6f149e000c1d78a5f007200dc2c38a4322ae103c53b803514ce1e7c75c4003809e29bc00181e5006a0cf453343af800607940278a6f006a299c1d7833d9c562764447923914c5000e0018e2b13b20ffa001c04f14de293c1b88a47067a290c2c38a5f000629cc0f28039006e))) (q (q (ReplayFast.packedGroup 6 0x1bfe08d8ed306e63b44069839502360e3c1b181a10a9e4c8c0cb86130ba61fdc37f8f0713dd1bfe34786130a86174c19086ff13e2314449788191bca16842d18583056613940af8a0715662e7444b8d0d0eb712fc00146ff998a14b21b9c11b01a60e3c37f87d50236034c1c786ff1b4e046c069838f0dfe06842a79323032e184c2a1866906e61d6c79889ef1ae635fc4f8812d18a249d4215475b8236034c1c786ff1da50dce08d838f0342153c991819706e6406a37fc7110342153c99181970c26150c40a85d30fee018c0f0875b19b219a437f87910f1e25840138a131b2a283a4b0c6690ba6184c66c854313ea20fca6683e11bca279446e830d159e1ba44b049f58c26150c2e989f313e22374628892f061620646f292770b460acc1e5812f02be0f0c30f887b085e061c45f46ff8c26370441d83cb13e627c446e892f0616168c09783c30c3e4194217438f8dfe034c2a793d481a7046c2a780d31306065c1c781a108ca0dca069c38f023606842a789ef17fa27c44fa861301a64c8c132868329c527d677e81a0871f1fdc85b811b17da406a1b9c5d31a263374769411b8e2239c41b18e470342288c2a787f71602103c08d8aed02a644a41c7932316822b5c94881971ac20dcc3f28bc713ea2cfc7e491f1107927d62a7868f0dd238bc67188b128aa384c3c7847f13ea326a5e3cb0106e60c544f7811b25422bb21b9c54f0e22391c08d8aed02a64c8c0cb85431ac239c41c78ad71682018c55f81a11602103c3fb8373123e314449d8b8d0cce4b2208dc7111c8e0684580840f1ce20d8c511854f0fee0cb400c830d152e2f1c85b92910236325a0e6c17903990b4e6cf805180a229841698ac9242e0142169cb4718324f02028c7f700a203ae4388c8280a330649918e4f168e3c5c59680510a860b4c5a88b590cd22d9c07588dd13e6505441f40eb9bee1c4457b806301d537de1868b0a9bdf53d417088be9b9b37340e04c1998321c440754ddb9472219a285c50b05f5290e52186a29b9b226446b4c1988ca1c445858ae105a62d4472787f7102250541b1839115ee02fc90b8b58817f0c3460c8bb080771c2c01d80be85a71fdc3858c051c9e2c2ca0a80eb05a636c623c807380e645da169c7f7279a2bdc18690b715c2393c5b38b470e1639c41b18b2d000a2c744c182d31e2e32bc2a1947116b2199c64b4dad995a2fd263dcd1d18f6351a5c2c2eb170936360328423052643543a284f50c11362633f87fb259135b633f84530d69356e19191268e0b1c147bb4bb591ee22fa440c0c901a22e92195c767065508de4408236832717b437081472162064c5da4d559c161ff424786371d9134b615c8e589867180464f41578bfe39642f683f302ae30825fac47900e637ca548c5ff1cb217b41458fe887030e041018c3320f92a2e38a853d0961296e0928171018511a6024838d228240fc23449fd9136242a246c48d17e924fe1f0833b21360314351845f13f91f0637d879f00de4882111c68b0445065e727805082e70c841a5834927ce51cc03080ed02e6006c00e80d880a301448d28b3080a3190c0cb87c113de00143fb8051157a0cfe1c88cd280a3068419f8b330ffe014459d8417166a1f044f7819715aa287c95c88b11c5e0e14409d3110c2e18642eb85d913391f060d087ff00a22cec3e08aeb067e2ccc0cb8ad5143e2bfc9ad8a9a8f8306840698b210ffe014459d833f082e2cd43e08b37032e1fdc66983911de91f060cb8ad5067e2ccc3c28ce315fd034e3ff805103422cec2a7864323422bfc19f8b33032e2b5450f935b151e0db45758153166a19a4374893f1c5e338c54887850f1e2a2c59b8a5b07960f441f289f313e227bc44b896b1b16004c21588b31762476c53d810501a61f9c2b141978ffe01446ad819723421f040d08b3b16421fdc50f871310e2204c6aa8abd15d6033c6964d5b8fee37346ad8bed15d5356e0cb85bd143e47e42b58b3b018a21940d08d2d80322bfa0cbc7f71b9a2fb45758d9f0e2621944388b3b03422cc41f08d1313d622340cb8abd26b63b32690d18910790cfe7b782d310ca0682169c7f7143e34b459d82d315aa4d6c19f90d715d62bfc8828a971a4220f219fc705067e0b4c56a8d2d16762cd40318d5a867f3dbc4388d6d247235b46968abd05a62b5459d8b35067e356e6ad8aea9b03274c7c14d5b943e2bfc9ad822f152d0cfe59a87050fee2bfc9ad88111ab61fbc887833f2839356e1698ad5045e0e143fb8d5b1b16361c1af80f1198a15ec59b847f1901356e3fb89f3141a356a6b6cd6d15790b4e6968b3b0fee287c85b91c515d62bfc00c80c5205e0b4a6b6cb210b062cc26adccc5166d34b63ff805091d344ac76243f783020fdc1a54235914623a411a4d2b838641cc092437386e62ec268fca9f10cd1e8680b8e0b18061bec3d092da9a2f4c1c9f147798ef220d268ac27d04f22a9a687cb5916822b0c95c8ada9a1b2afc55b8ac3195e2af2631c39118c534164a6886698cf319c32041e38e1e078a67cc70f204e078e4df8c5903c533d60748ce7993e20ca670c0e71cb220a46534cb38c7a3602657c22f18150bee44f82fa8db701ac36d4cab86461a1c3f84ca7871a491a650c83305963962647d07301853236951940c990b11cc7624c738bfe1de423a93de984b2d1430786131ab6) (ReplayFast.packedGroup 6 0x27446378deb079a0df40478b9102b624d421b82d5155d056e1e6830f122a24a419a83a31836043c16d815a93a30f34187837d13e627c44fc891718f224a44468d1b066a200c1d18c1b0872222421b825302c60b3c0c48fec92130e744e8860f121218ac59849d193a206d41ce8b91166221a46204b918c9224224e8c7fb073a065c59c837d053a2cc4484860f0af203c463d8afe9213065c59c8b11079a0df448485871006160455e86e5164227444898c291df62cf440087a71d722cd43738db116652746187819716720cd4062902f166636e43738095166924260cb8b3916220f341be830f139e27344ec89151712223468d833517f22bfc2028e4b1a8e222421b8cd5049600b405280f70602242445e4877832e2ce450f88030dca025459a8ec1091621dc59e8aff12f72e3c48b8d8b22b6155400848778a8221a43158df110e331040e18014909f065c59c882710061b944278ad5009202541c68b3527ea1b9c599484f832e2ce4401888f0dd62ccc43b8b34904f065c59c881386e22bfa34bc4630d2e000c46d47d5966601945a94711864e3542377c79f13c5144e5108e51078d13be340941a8727159c2b5847501be01b20c9c7930bda064c7628e48871f3664685424d990a2efa11fc5cd12f507e63fc8b9081d71bbc27787f701d6144c11f8393160a0934581838f159e07e455b87f714262c0438888111caa0e544588e2f0faa3bd44f7480b8fee16f49ba856a8fab204c95c4513847e07e41c784ad80961fdc38589d108f212b41ca84871d42493a1c9c38f03f21fdc6cf86f91616105c6e141938bda064c413884e871f0e3c6cf8b0b01a62bf491c8d9f1616034c57e838f25e209321c7cd9f161607e43fb8c4715ca393c38b41f98e2208fc3fb81f9102108fe57e80d309dd07e63fb880b1b3e2c2c0fc8871047e16f45f593671b5908fe9b3856b0ace367c585823f204a32b423d9432847f01941c98391047e34340028afa83f3367c5858465159e2bfc3fb8a131022202c7238363072221c45868ae516024b9c2e187d513ca277c48b8c291222144c0fc8203160507e60fc81f71b3e2c2c5098f5f160e14b433d8fc117c61d2c0ac83e11e3237043c5838e8a270f846518c9d06761f9c18885a30b4237040ae8513071d2fae727881501a62bf43fb90b7159e2c0c5868cd306c60e4457287d507c2080c4f28ca31326245c185823f067603146d08beb03c136861018da12055383634192c891e723744794dab9b5615aa05fcd99163630cc72c82c11c1a02fa5e9d1d5274502fe584840523f62dac62b8b5715ea02fc3d387fb1fe22f4a390c72103a102fe3ec87070e2a2d3c05f8ade9c1b396416091fb1b3230cc5b58a011c72005470681b11bbd38e6584840315ea1e9c3ec87150e0e1bec56f8b4f017e2d5a6ccd1df23b920ae3fd94a51c72532222dd1f300ca36641f783211736440c415845b25fa0e349f34e2b80fe389e247947a9c3f2cac2a189c292f725e44f2897a980f301c4fd4e198466102c1ac4e09939a30a42078c6f27de380c9878e0591460c6445d80f69c070e1c375822f10062e2c8ab4b9989ee493245bc371061a273c48a833513b222344e68b891112383c7668897014a22da41ac371081e15a43228cce8ad327e44468fae83b7076c7018b5683b7092419691cb03b624544e78f9a83b709248e58b990e962d2c10183790b7a41f42b489cf16b2322c7028b270b022d0443788350796426c0ed4e0590660f2c84d833b20d61a8a2b4c37920fa273c48a8c8b040616f451583e10eb20ccc84d833b06220c4c35180c502d629ec22f8569164d380e5a591a51b3e2d045ac85c3032e01947a58b5a973316f45a5820306f209241968b99213a27947028915139e206c7cd8e029c0b080c1bc909b15623d84701cb571b3e2d625cccb4b07960f845ac8d9f16ae2ac45cc926e9c03087c8194dfd861a42126d3c70708f2150447684b10432012a6b0c5871681343600480e51d624ff48a3947500da410c06d4cdd81c613dc5f14bb78cc24bba2e3c4b70b8e1682114c9cd171230a44e78931045200e21c7cd1313be244441f841305c20f846f788a3118627ec2d1838f2892262e189813a8e2f06848d283e101a61c5c9918abb15fa3f1c4c54717902a46940d083e1065a263c25181a1102a1fdc38b898f1cf23b145db84032506397466c92e928ae183c91f874b24f604b266cc0150c8215e4759891d0ad615b4877861e894739e476287f729a23bb45db92f52506397400a9475060a0a4c66c87170fee46e4371826f0fb6127425191390ad93366917861f18ce4ddc2bc4bb79d5615ac2b692df09fe18240bb8bb69453175c5144c9b836e104ca0b4c979f960062641cafd1d6e31362078a96983353d483c889e97fb000c4ae4bc7814a0d6a4fac7f71899034e8d280d285e30c342078fc4848b090c12282f105e634c24b0c87f1169249633e92a08eb700ac01385628dff530c559450b9172184430a88bf01ee4212069ce4f01a50e3e053815d02750dce09e88c3117d05ce285864c82370e440b940d38236034c1c787110342153c99181970c260dcc3478ed106c61bfc031875b0a5a1d84492475b8c26150c2e989f313e2362c628892f103237942d085a3056613940af87d50c260f842078a0f159a2bc45d880970eb6225a3eacd1315c9)) (q (ReplayFast.packedGroup 6 0x1b946d88abc8eff273c6288d130a4a0f8459e8657166a1ac44c88b328d63065c59c86e71a6e314c11d46578e3220540cb8b390f3e195c599938125f23f5456a4657a4721492322ce7b1d8a0f0c1e0814905263cda292c197167205c47db8b3089df39b4225434d966619f47854323883e4282148d4730e8a050c758423b832e2ce4413880283e305c45988197190a2ce20abc60102ad05d69208aea8047008c345801f02e22cc40cb8b390b0e2af465988010f620a4499b40238046100c11d8b350d1605c45988b3d02ea0a540f88b3b0646273c4e68c51185220f4a0787830e861d2c32288188647209c0cb8b3910061b9437387b283e305d414a81f082eb10a4011c23b166a05c459881971672287c0118b330dce05d459d88271006273c4ea89cd18a22f0c6148323167a212c1a68b11243a29647f18894869b2cf4698878326b620f2191c7fb0f5229040118b3304762cd40ba8b3b167a0c8c7708aea8647065c59c86e7104e200c4e68c2902e22cc442589d51786273c6288a1f212602cc7548b11112a1864a07417582ea07c6345876315221e6a0bac175032e2ce411d8b3500462ccc3738277052a079c14581f11622396459e81971672056c575876310660f2c191836307120d340738abc864710240b88b31032e2ce440189cf139a24a461483a31df60c54919417590c21e4c8bc884f1621008e345802302ea2c440ad8aeb0646378a0bac0230f3234c2011c68b003e008c5888d31052a39ec3588175217a149432b806b08f6205c54a87bf0efe1002011cb3d09de2cec3b0884f15220854450847b004513be0cb8b39104e13bc4e788030dca4452277c827032e2ce411d8b350d1602cc57584ef100627345c48761198e2b544dc8afe89df08ec59a8197167236843738ad509de2cca3d9d17716651ea63d48e7b0d6206ac0ba801a8f531ea45888ee1109d1ea6588823b166a065c4138b390c1e1fec59e8aff062a106498783b115aa1b9c54b423b8f5208ec705452b9462292a11dc1710ffa1a2c00f87b30c8214ac98a82a504762e123d9c1af18051ea6345801f0f521ecc8e982a505223fc23d9c7b30f52280453a8baa8f671ea43fc868b003e34c45f7829524460a943a187b30f92501a0b3c19716722ccc59b81671dd1213e0ad8aea8f3b50e48984273825a37e20b8c17115fd071e2a0904a82e31e7457581971672071c2c28abd0a82213c4e78c5127f62cec0b88b3d17d621a495f8957162105c60e381971672161455e884f13b222344e68b8918520dc40b88643081e20f466787832a522cd49f78aaf011e066421e8e0322ae0be456a8227071a09ca422d1ff1b062774620479d908a1e7459d484582b62c440cb8b3906e2071c0b88a1f17d6103c5c7897b1b162cd44758d28902f44c423d86bb068e15ba3d2c8e104110d067628c2a838f2c840b881971672287c40b8b3515fe0dc44228b3b038e2cf49ad8341139e27344ec8c7918a230a444689651a4a20f45758b370f061e942de85f523162074478876707962c44190828d098a50ac3a286891a9d1e960b8884516761504274865d036a10e41e88b11299e3c321a0c1971672200c3738da116660d0456a41c782e2211459d81970a822ce44348cef17ae198c2de885d0f4e1e943cc80150346216ca7d81c7166635463738dfe90bb05c44348663036a16f442e8403034641fc82583d107c22c44575832101ce49448d987dc952f242459943939c220e4a43bc70f24f5205e0b88e0a8f83150443487c08f47080c49f44e99c220aaa080c9d9111a27345c489cf1252101408041718f462cec4138197167218ac59e952302e2183c40b86e515fe4d6c66789f313e227e44c98c7918a2223443b83e507c60f84575884f157a16145908da115aa13a4182874b0ca913a659081971672190c50f88190b7a26848138d5109d22ccc8e18b3490ef206c21b874b05f219563ec86550fb5040618a83d11c963c7c1d182270201205e413862b167a183c9ad83b08f474fec575879d82b6447c58843b1832e387459c41718a56378440b817115aa065c59c83870f06183c71186eb10ed05c63d187830c1e05c4588883b293227e444683b11676209c1e88fd3086e1d2c332c2f90a710ec60b88b1102b64fec57541718f3a1e8c57f860f0f064d6c42089f318f227c4628852b06ea05c2174c3e1152e0c347874171832e2ce441b8b350f6e0ba417792eb032e2ce43c186e71666447c29c8b3b0e9632b466d8b7f0b7a2bac332817107611e763ce95228f47212459e87830c1e065c59c883b13e631e441388030f462ccc373887786ea2cd23d1c197167221bc59d882710061944a9187a3166a1bac56a90271642161455e884f10ee2baa6f0c2f528b514964658524902f205c59e48099ea2433c079880885bb066c16e89849b87150438387d69b732ccc3738b349b43065c59c86eb0dda2cd491c8b329b331d5c43d4d519c16300c2b5862d1d651a56073869498b7316c1554d0d88d232162c38abc98f719a41ab88948083086c5cc804097d72cf45f1c86910552efe20688be9723378418b83588a530e34387852892131c3c88a415b832e2ce44848b3d073a52644e88deb079a0df477d8c6f06e6056c21c4373879a0c3c49b8935122e24a419a83a318360b6c0ca80a702ba0dca0adc1971672242459e839d2932) (ReplayFast.packedGroup 6 0x435404341a983520a341db87ef1d8a0ee4050806d094711ac53640a18a0602821dcc74116ea13249b843b7824634c40d4828d0726048c1db83c303520a340c1806d09fe15b40d487f702460a3472c83b71db64dd483143b783521fdc0918d311db60a340a180b900da51043fb81231a623b6c05c856a8353048c69887f703520bb43f794191d890bb676d814f079106a60918d310fee06a417683299db602e41e442ed85da1fbc76294ed0e910bb60d4812321aa0bb47588d3119761d0c89883f30fde1a2405c9062835315ac0d482ed8a0613d43a241a9824615ac86a806d098a048c03687ef1d5e15ac0c9d1a50c11048e0c983bb0fee0ee476d82ed029e02e40a181a902463ac43a28329075b135486684f50add0ca6941852317c1064e0c982ed8fee3bb20c9c32903261fdc1768edb0d120edc72e81230e92114c22b84cf0ace29b42b692010af63294a1486410ca2045c86042ed8652064c3fb8ec5264a0bb439f83c71b3e1ebc61e84d50a46335a176c2ed10ca0bb4251898685db128c3fb93251d8a4a0c3d787711cb20bb400a81ad190e037c3b786e1075a1d12176c2ed0c3e2e843a247afa5061fdc7628329032646943d78e5d19b11ebe76280db2226030c36d81ad080249b2251ce5d02450ca63fb83211db63bb49648e0726ea030c0d683290246128c14683ad1dc5128ea398745236244c2091c7af02450ca639f9473226213d4279856e83270194004842f03260bb4a3991310996461a0c9c7f71dda0024032842f02460ca42dc84d3264a444c34189f50fee3bb40c9806509450ca603287f71dda064c2f191bf20864c94194868300b63c9c2d58c890896128e2518b708803060c20047118d161c423dcd26f025a2cfc5a18b4115ae1ba440347b39d16206c1f08aec8f63034c16947a9861e04dc46e916a8f3706e420984388eff009c014833a8db327bc58d46cd83422d9235dc4bf096e2e92358c587012a2b2a356c9cd18521ab446d866916b64dcc62246ad93b222344e68c29139e24542a189fb0a92152c483887910fe22d43568b1f079a38b419a81bf037a0352356c613188a20ec9b9878f1bdd19161f8828d02e1149672c839286d73a9c76280db08962154061819f223507c6996942a832f0df43dc4171860e0b2a0adc87b22a5008e0ad8aeb03e22cec1f081971672008c0b88b3106d620d457f436b82e22cc40cb8b390b0e2af40ad8aeb03e22cec29283e106fa008c68990151b422b5404a8aff0c8a0dac59a4569907a15a46be464582b62bac0f88b3b07c2065c59c802302e22cc457f935b106a35f21d8c68b19ed08ee2758a5e815f02bc4bf41f182b62bac0f889cd1852008c11d8b351c16183c9ad883e8477065c59c81711662161c011815b15d607c44e68c2919da08ec56a8e0915fd08ee0cb8b3902e22cc401189cd185233b49f7884b113e240c4ec888d139e24540ad8aeb06fa092457f935b061a333c4448301199907c60cb8b3906fa05c459885810b0e200c5908abd1b422b5404a8cf91b71056e0cb8b3902e22cc4642815b16220c841968023106e065c59c81711662041457f81f107de149472986571b5e2ccc9f38ad5111e1b349a88061139a4a0c9308c2918ce33b47048b350ffa32ac7228578845302a45e341f1832e2ce40b88b311f6e065c59c81711662008c9ad8b3b15fe0dc4082815b16220c8450f80e722822dbc2de84ff2262297432b81f715aa368411d83b1202a273c4ea89cd0c320f8c628888b185238244c08b35149a1ff45148e0d166d056e0cb8b39102607c459d8197167205c4598815b15d6008c2c0858716422af4234914115aa3984599888f04522bfa21ac40913da10d4461887b0542417a01ccc6f062a00e4003897e88b710242b4905883e3008c20481711662209c04fc3d1201620fc2b48f06804714940118b33013e2bac0cb8b3902e22cc42c38abd01ce40ba0bace850d5a25d20b3c86108b5008e0cb8b3902e22cc47db819716721a3c04f8aeb02e205d459d88270046191456a907d0dda273c6458c5103e2039c35883cb07a22c441908167069e2cd40fb822120561b6c69c46b1813e2bac0f88197167205d459d88270c8a2b543768c612029195e07392788c8b027c3224167967a1fe40ba8b3b013e2bac34783211c1a024404581671f2634ea322caeb032e2ce40b88d0d1661008e59e81971672008c6d086e715aa2cd43438bda80471a3c0ba802327022cdc04f8aeb1676209c0cb8b39047637fc4e785bd19163ba422f86450add05d659e809f02e919160b88b31032e2ce40738c84813f027c59d8b3d02b6087c588438f90c20e3a1a6c793104a0d321bfc833069b32ec1468e58849b21645ec8ba6843f2184415409f967a195c2928b3700460f8440a81971672056c588837d065a1ac44e78c51122a2dfc3a5821f0f32093459a87f90d061bec04f80e11a6a0dfc36c8425091245d461e8644849b05c459881971672149459b86b1139e31447548a1f1a26175c59990931136242c1be8b7f0e962764446891519160f841a6824d0c9638b2354c31310f90936599819716720df43d1421f865a19f423c824d1e161aec662821f1b022144354434d832e2ce46d086e7069a2b52358c197167208ec372924b222a36e232bc52507c22cf40cb8b3902e22cc432b8b350d622ccc3bf823b0b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1849418c8b003a433435182910cce405c70b40eb87de394a069c77317e9021e18a90b31a8d01462a58a628077291c0db4009810e1be4723800913de00ec8d280050342367c02880d3001227bc01d87f701d62ba405982f115f903ae0d080091b3e263c02840878012367c028803b010e393c0d0815308ca03ac52289b125b21c5c6e44153a34a393c01d800924cd00ee3fb833f0075049e032802280772fb40a991a51b3e12b401d812682a7092c0a980228497094c00489ef0fee01946cf81a100a2334c096836301d6401c18a8c4318a237e20a9c7f7188e163c0a98d9f1c9e092a129c15329d6094c9918d9f024f014409380d328b9094e3fb8c4729d600244f780eb1caa078418a8d9f1c9e01440d090071886314476d880b11e1092e0049007234a068402889ef01d60c5472a80870046184c6878efd21ba1bfa0f0d10f0abe121c36b857a836f307c2e085a483531cac68a8728824f014406991a5001227bc9b194be810f021c8d2812715ae0e140828a23001227bc6cf805101a60f445918e4f034210240d48b4101d612b4948831513964b6459f8d8f05fe10e47aa878f036e1d5c53b41a9824e54440438105072a054e6cf8262824f0b4c8d2800901a62c8c3898e47131e0682043cd9f234a2afc093808716821cd400489ef0df2391c0024127a34a119455f4087a34a014435f8009010e028648f8430810f469455f800913de1fdc059833f15d902160f3897680c72ed41404017a8063202004c009010e03ac3fb801724de02846cf901f00a20684096808500c645fc93e8ad91696103c1b686e5045e336c41e8c2d102230142de89f315de0e4467e856b1b0e0d0c5be86d280c7021404380171b3e0144096901f0342028400480eb0fee054c0d48b5503c24ab43c6878b0642049c3728c0500c61ee45618d7f037e008c9749457053e0fac307951d199e410430f89f70bb2175c0978aad01ea229a093c0a1010e407c0d0800902a64eac07581a906da2d543c5878d255a367c00b81e101f20144042812d24de1fdc314891f126a27c462191db1b8a14b418c860f191203c41af8127132a279c40c85bd0ad6159c8a080e9231e247423a84e91cba0efc03641278d421a7c125843d02ca023c09341a98142021c80f81a10012054c9d58085002e367c028812d24de03ac3c2822f0dd24e84314836d123e27c41af8f812119054e0a98d9f00a202140438017025a002480f81a1014249bc075840f19c6514466d883d14aa282c2de89f313e2138c2b38c97132631444d3845f10360c7c39586a502da074c53741539b3e01440428087002e04b4004901f0342028493781e115b64ab466d883d0b7a27cc4f889f90ace45044c98629111a117c56186a5234a094c7ca87b88143054c0048017010a529c04391f900a204b493780eb0fee1194623901f13622bcc8c881a112a6028466d8a55004616f425990610b71054e8fc8051001211940d44085a34a1ec44c180231646005c04380eb1b3e407c02881a1025a35fa00bc153002e00240428d9f17da01440698ae90353407c38b40859da20d8c0a980171306008c004808701d60e5404291a500a246840698a1b16522c9c5698b23203e06845fd94251f8e528c65787551b8227c43f3831706320f9449786bb0b41054e00b94f30fee4f144c180eb0ffe4f346cf80512342034c50d8ad315d20c34539901f0d99005e3fb8017003e19fc239815318c64f143824153802e11cc2b68a6d0cfe1fd46cb40178fee02ec00b40a18012068404380eb0fee30b48c8942515d9005e00b935f205d005e0a98ec5010e3224061808301be036c7a9801708f21c2c6cf923101424ba4256877710ed028681386db0c1209a40508e0082a7054c05c902e82a71fdc05d400980121d2c0d4867b02a61fdc78d8473264906a60048087025a0b4a004c1a902a60024379826518961eec239834080130bb401187f70df220440d48265072a054c00492251d710bb61328d9f00a20bb440c89df18521be453081a901d6391c0d087bd081e35cc5118aed15362b5a176c58f1b3e014437c8a6104ca06a40758cfd0b86288c5768ad7061a080c1b38e470342103c54942bd861a298a132c08504c7105c02841a98e02054ca3e80871b3e36740d494e30206382c6018e790fde079413294bd26ee31dca1d856b0c3e194484b41538f620b4c0a981a98fee1be43cf8ef110ca16c4a33851d244220343ef852704c6181a0a9c8151306008c07581a114c22c8c8d08d7313e231440a98d1315d1021e8d2808683271a0c1498d350e622632043d01f010d049e23088be82472ba41b28397179a08a476680d50237460407b40879b3e014406980871306468407581a11f8e333c4f88c511a262ba440e83cb0fee249462380871306046c21540878352048c3fb8eed010e128c0a182ec810f021c3fb8eed0352048c093806d18ee064c15e82ed9d8a1cec99242bd8fee049c0368edb08de132424388e8832702e476d868909920ef2093c0870fee3bb4091828d024e159c2b583290fde3b14229931a824f1fdc0918087024e0fc4146806b032642ac3f78ec526362e4c5ea84570c1215ec2ba8f3d057a194440741938fee048c043812707e20a340358eed07660bb40c94127851a0f041e287ef1d8a4c6c5c98457024d021e0d481230e661b8c1e28eb100ce) (ReplayFast.packedGroup 6 0xa4c88383cb0e8a04bc40e84b3064a1692046c0090ff60204028824d07660e043cc806500460384046808914f2064c42f860f02020a4c65d87430e8a0f2c3f7868909661354883806b187a04bc05c8221075a49348d083630b4a25e44868c7913d20a6c40e8b6282031fec3cc819310be183c0708081049a0ecc1c080650202008a15ad1cb1f350a960048b63163a2d447b58ae0820300241668f5b054a3c942e18b6d05362c4c0808b00854b0a940048b1b15be4e340e842a5a3961b445b6829b022a285c5898b15162e2b4457d901513ae1d643ab822f07ca221c43d8d03184e145c21641ed8012129a0c9c00901c202340288799011229e43fd83b300ca108c95392e50d12433426a84f509e2489c42685790ace112c99f4153801217f2070c7fb0f323fc442f80e109160ad400a40e19fe237d2040c0510f3201943fc8081076234d45de921b0326442c544408180a203843cc86830e861fe4032808114fa0bac0f6806b22ea442c5cf40df98a20194011938318462c4c70d8aec81031a0c65f405180ca1d9c15280510ff202043e4873120ee29f4242405180120a9475881590e9609341d983810f32019401180df08aa01445a28b63169e2c6c5ab8f2504c219a44f289df13d6245c6c5888d03a2319456f854307f211a4595405180a22a944e78c510e064ada028c15900ca008c072805104c227944ef8c7902a62bec58a8a1d162d054e0048c79122e0f442308465148a2dac42988db1006054c7338b4b0d26426a230c46108cb00dc6f144618012019401185490a961f9c1e8854f020a2dac9b488030536054c5a58b0514c62bc20a9c6e500ca1b9c0a98cb31d4e12648108277266d0146004854f020a28dc58e8b5116b22c2c7ad86e70cd20c549758469139e2bdc48a867312760f34028445587020ecc126874b054a0ea6004806500460ea432393b71d3648542c38935163610ce6df8b0887530edc1d48d7523d209844f28c7904df200c121c6e71f45037e0048eb107661a2c344824301be035c99f424380121e643fd824310b2100c1d9824d054a1a2c34487650e960e04032802304de112c1db83a9267e29c422f8fa31aea1b9c8e18bcb25610ea60048b4516c62c6c8fa8ac684df1a2434587ef1d620ecc061817704de15ac17bc009267d09be75887ef0d121a2c3cc87fb0486216442b8ff105ce536c52d849d093e1f7a121c799054a1a2c344826f0ff6090c31e8a0110bd09be3fd90990c7e15e2121c0090d121a2c33382a51d621d2c126838100ca008c1218b63163a2d445ac86e716160c5497589cf191624ec8e1854308be2cb406f856c84871f343e787c9054a1d94758824d07660e043cc800900ca008c3a5826113d622344f2891713be1a2434587ef0cce05641218b45169e2c6c6328f2516120fe48458dbf01ba04bc8b18ac684c337e47458b128487002400a86890d16199c3fd874b048601fc42685791bea112c75983b71aea4cfc2b5856d0b7a117c24d8819022a279413789932885090e39b86890d161fec032885f05ee090c1d480df04c205dc2b543a980124554744933e84c31a2c12186890fde1d2c53880df018615ac22585710b7a016c1db8d75095e20646ff826113d61b9c89e888d17650a96758879900ca1fec5de882b0f921f3c3e68193196650a400a82a51a620a4c3f7868902860f22152c799177a1fec0329429002a217c14982f7054a1d24122845708a60ea20c9c683032510ae49d86731762152c43a90de882f0dc43738803139e322c8e186690d42276444689cd171224bc1868ab103fa081449d86731c32152c4fd8879118a241c44b83010b82161c2708d230a1604ec2d241938326497a1fcc009161215242a585430fce28cc3e18af516d637441b48a6303fa08140df83bf93f652d215dcff1109a3a52126c7631736218479d824d0ec6087c3cc806503060fe416082bb17a6465c3448d01238109363b18861043e1e645e8882f223242d412684f522f90ef625985a4834306848a043b7801247f42198b0887030e041d9c86929590e5606281248723161c5c643818cfa1d841c080091be64cfa1c0c67d0f321d843a083810e0e01941c884f10a3635b426a43918fb60b8c15b8309009212bc258848b21990e063b08b9686cf0c0443e890686bf00240328c5101661b644778f2510390d0e235845c868304b43d9433f80122d8c5ae8b4f0f864e7a19bd26f0536273c4d3872b15ba2d345588af2865301940118b2d23424152176c3130d750b4e22f8da28523035c06142698d12410c5d741b1836206b42dd8c6d018509968b28f050f4e0052131c00914662c6c5ae8139026a1aea0f5c0090ada0d2c1a7845503d6085c225839a84a70fac142947283432dbc27f8657150a2da489891a282a71b9c8178aee81a72c345b3911f15961b3451d837101a62d4c0a98af9061a092c4e78915134e065c0d080c501ca0e0419b8d43066a327c57181f707960f7c7ab883300463964322817116c209dc335893b0a9627ec35d88970e9e1cb2125cb490d9a200c95586e70d622d6a0d0c56d034211ac76241a18ada11ac5b38acb0ad6055c2b6845f0c02054c069911f0896030c601814916b64924982415381a62d4c88f86cd064245045b783ef0cae039c0ab85ed0bfe3964300845f227a3c4c95593e723763c540fb89cf26a2)) (q (ReplayFast.packedGroup 6 0x982399c6611ba5133638484cc8b8f150c2e34731804e220227dc4fb21f100ae0158a7a8e4300a4537471780d646ea389cfdf05d51c2e95586cc891b1bec24647058d023072381c68524510d961b2915a896b022425a47018cf6266237ac6f527211bfe34091f68df347a41304041871a01020fcc79f03f10c9e2ff8c7c82af0c9c0ab46f38d0235e2371c687294118ee33d863a8db741740d846d7a59a1b32368cfeb04c1198678986cc8c8b35d4080463f88da42022dbc5b7004516ee2dd80228c532fd4574460797ea11e46b145fd95ee0df413045c183b23c42148c44b052116c611889b28ae30f3498e4009801240da293c0090e4102fe00480be8a47002470f451f80122daa123c009048d14760048c2484270024109450b80123192271c00926b90ffe00483fe89c300245bd433d80120cf2267c00920dd00860048020895b00249e8439980120e62253c0091ae1128e0048eca894300249e341d18012074224fc009094112760049398890b00243e1446580124b12230c00925a911560048f5a886700249cd4423801236ba1d9c0091a110e6e004839a8723002456f438180122d12194c00914650bae0048b5c857700245844269801221ca130c00916c509360048b2a8363002457a419580122b1a0c9c00916ad04060048b4e81c32c5c6818b14812f08349a5405b801201445a28b6316561b342e992f116ae016c58d93d11e0e10241e888f10a321e44324861913ca277c4f5889f1b16249c446890307fe074421d90890745016e0048b2b168a4bc45ab8051267e2d8c02d802300121b3404b8d731611025e00486cd0c26150c1ce85d314661c644f989f118a224bc689881d1bda025c2d18af507960f8c93b8669025e0c846e5886711ba187c46080b10276061c217405b80122d145b18b2b0ba6014436680e10f8620744ef8c290202016c9cc948e8203183ca8e851f281e20fc149814f1d8a257a070c3210cc2038428f814f01b2458a070c6610642016c5db94751952038202dc19500b64bbc0c981011952100461c928480b71a2c1d88f0d052a0c9c2628147078e016c9014101a5de064c654840118723b14080419586422edc3308ca9032616ec26593f9226204020c9c14704d2053a080cc5f0c3e30e40d8801481c33b7c0a68bff0361023667682e1113d02062d085a7032a3f92032caf70b862bb2028c051049a0ecc3cc826102020aec080879900a209844158193011a020412683b3070232cc03291a106422ef43fd9429002a217c883860f025e03841948b5112f231e417542bb977a0ec465984e91b1a0052080c0090f32014413083b110560e740c9808d0492020412683b307020194011871916d60e4408089cf10061b9455282bb0dce0dac6ba42bb80120e041d9824d01021e64046824903260984415871900ca008c1ce83910202273c5b58aa510061b9402883b106d63e8a080c00916d601940118c51057604045a08cd115e10aee5728cd116010406032802318a21ecc48a88370e32040440e85c30b9e173467e8a2315da1d6487a830d009a225c4dd8422820331443fd8065004620dc38c83cb07c245c41f283e3141e399c3ab804d112e26ec211830b05760402211c6e7100627345c489d5178624ec70c89fb07f308c47408d030a2e1e521c8c00916d628dc5a38b5116b22c2c57b86e70cd20c3440189cf139a27646458915125e24ec3398b89111a471c2a58e19064a0f7c20b8a5f0b0e139427586a303fa27ec43c88c5120e142c18081b71a4604ea192c54b0a860c3472d81fd13f6241c71681bd037e298a130c00903260234040824d07660e0403280230e3209845228b6b064a28dc58e8b5116b22c2c74d8af7079a1b9c33488031cb6273c4e681fd125224ec5c489fb07463864834432580122dac192806500464e0c06f85c31846247c49a89e5122e0ea458b8b0515e23e8c6a38d95072234721d4c00916d64e0c80a8a450dce2c5424c8b031aea4cd46a3907f0723031407881b510a90c965a38b3f1682037c373904884c30e041d9824d010202340c9824900ca008c19282eb139e27344ec8c8b18a22e2444683ad0dce332c1d4826107221d645898647160201341e8831506e2242c21b8e1906010ea61d98381049a0204046819300ca008c19282eb139e322c62883ad0dce332c33489d9111a27345c48249163a2c2c74d831506e20d6449d8e190462150c4fd8b2d120e0fe41d494c5180254ba1c8c3b307020934040808d03260194011832505d6273c62885c311e229a41d98381049a0204046819300ca008c19282eb139e31442e188f107f20e4455c43f9811a0ecc23443ad96822d642e18fda85d70bac1afcb410b0e16045618469164d0bae37382eb25610c965a88b15167e2c0c67e88f106e22794a618c7915820bae2348aa48327002404682490ff6020412683b3070201940118b4516c62d3c79281930f862bd41af893500121f0c40e89e5122e2bd45ab866914662c245b5830d01de23740fe820507f227ec0de94b48327002403283b3049a0e045a7808d0102008c0c9800916c63c945a28b1b11e227ac44682eb08d210cc56342eb80122c6c47889df16ae19a4595854318c9064e3fd87990326183c080419380121e6412683b300a22d8c0328f2510560c8407087fb0203217c8b0942881c301940118ff10576) (ReplayFast.packedGroup 6 0x362c48b86d90cd6057c0ca824d0d9a4a0c0008cb107de0c848a18d2d2275000615d8613065206c428f947100022f344fd889682bf01e41c0832902b704140df8eff02b60aec1db8439087a057c8c68e9682631b343098411108227c44d3892f13e61b6417583290b7a17146588883112e06c446385c50cd604c42ca909505da2372098c0750e5e09ec4fd81b713162372003c2e70d1e1284126803b0db20e0403f86cd0c260bac3a8874f0cd60ca43a58131097a20ec4f989f1122e269c397819d0b7a17144198cb11106226c1e581b1116a23f414080070622074c199833906f603520cec6d905d612f42838613107627c449789a70b4a1cbc0978277064e0fcc26c83c70fde3b14243834282630b9c126803b0db20e0403f86cd0c261a3c25082eb0ea21d3c194874b05f6064c73e89f9111a0de41d08c9502b602644ac895d113e253c098858b0826067407a82ba874306f40dc899c86f30ca42de85c5106632c444d887b079606c448588bf082606e43cd843b06f20c0217dc68f094200ec36c838100fe1b3417587510e9e1d2c1d08599093a0e040de86cd0c2621044fb89f9110e193417d83810d9a184c0c38131033a03c43fe8579092a15ea2ccc74b0742184c194887b117e104c42089f7110e10b21d0c613065216f42e28833196221ec1e588bf082606e442083a11a950b9e34784a1049a00ec36c838100fe1b3430982eb0ea21d3c194874b0f161e3438e82e70b321c942d285bd0b8a20fc4198cb110f627e41e583a1117e22343cd47258702184c49794b28b331c74366878d0702184c19484131472219c2e281bd0b4a24bc4c489f102e50b9e175871d00fe1b343c680090f161a3c250824d00761b643a8874f093a04bc1c086cd0c2609343a5883f13e627c44fb89f9122e24bc443888d05ce32c472c8717074f3e4c3d042e78c260ca40d883a1179a0b9c43d8ecd079620cc2de842c874311940d842e78c2600045e6887b112e22fc4fd879b1f7e168201dc38100fe1b343e6807f0d9a10241ce83810c261a3c25082eb0ea21d3c33583290e9624a449787f700761c9440387bb0b7a166441983cb074d00ee03f86cd08120e04309832905d61d3c3a887f7134e24bc1ce868f094219ac3a5872f0ffe09f413f85bd0b8a00ec0db883310f6110409b83a1117e0b9c28390b509b631ca3fbc92f1252184c3c5878d0e3e1c743fb85c510f622fc09b85a90fce0eaa3ddc5a30f763e72403c7e70b3e0eaa3ffc72f0b4209fc2a4803a8fef1e2c3c6871d0b4a04dc09a899c8feb10ec13e83008f9f24bc4949053026a51a2173c6cd0db210243a8874f0cd60e0419481b1061e0b9c3e789290746306c38f85971f391f3e36686d90f9a0e0224ac4950c150b9e20482e70f9b27c47dc42e7861e24a449783a31836211c13f8549148d01fe34784a10e96218403f824d1a1602fc5ca407f824e1a3c25088610e96153c2a182f70ff620aca5287cd1bd22164a4a8ff100fe0b9c71387d90e2a054a3e6c861294a1fec3d38ff102311eee36c831b04c514e64978539097e168229cc92f1276415418d8a46885721a4a80406588562bb443480650f3e52aa215c0650f3e190c75c86da80cb014403242c186b208c4154842a80cb06c4578806515de1b9c0938af30a3e0b0457b812d100637fc4e785bd0b92322c574907519250b0609380650a3e218457981b115e22bbc3738a0f1006273c4ea89cd13b224a45e18b89111a0b043f3854315d20e3c6858ae707962b943de84051c9a392c11883a3086e27ec13c890706010b060d88af100ca2bbc373851f1006273c57989c310c20b044158ae685830e74522406595e201943dd82c10a721ddc57447bd8ce200b492b47778eee535c6d647779b4e23b43bb870c8a732bdc9c1805115e619c40938a450f610b063dd886915ce01445798671024e1dcc6b38e3315ca41341608ae90a864ca429c8acc8f7706c457685810db6181c57440658f7601943a587bc8f9324bc8c189c30f870c6435d80808f7b2f8c31447bba23e1dcc314406595e206c428f80650dd62b343dd8ae90b022f8c57647bb8c0e1acc47786da80cb06c457b81271bfe2f8c03247b98b92150c628892f22891ece04a8af08c532bb40d886db0b0218a23d8c543218a37921b6cb6d05760db41c8477d861e1df23d7c6fb012508f611e8e82838b07142f4865c87731a241dc42258dd20892000c311000102063f380808e071b5c7c54641a8f20402304c7fd0e05163e2c786088c17163c32046058b1e182a301c58f0c09006e2c7801a803b163c00e45b98b1e180a26cc58f09b113562c784d489b7163c26d41558b1e0552011c5b9004516ce2d980228b6b16d4011414f829e008a0a2c145004516ae2d580228bd717ac01145ef8bde008a2f9c5f3004516be2d780228283050401145ad8b5a008a0a3c147004505360a680228bdb17b401144c7898e008a2f8c5f1004518de31b80228c4f189c01146238c46008a310c621004517a62f480228bcf179c01145e58bca008a2f1c5e30045134626880228c6718cc01144d389a6008a265c4cb00451e662078bb8844b002c1124021871a0082000c00115050d565fb83548f2b442455140e181c21b620f0c03703c10dbe1b794c28ee335547bc474986da32ba39fc37b1eb91cee4378cb88e6f2a041264735a89a))) (q (q (ReplayFast.packedGroup 6 0x1fec15d83ff061a06c402082e71b1216e438383611056013c0d281170896356c340879c834b377c6c487fb024e21347f8863d09b6069414786f2834b3e6406c8f150186050c0368d5321a1013e897942f009e13bc03481a48a131b343a580010202044c00481930fca0c2c17585090fd60aec1ff849d061a28340d889f30082361c1c885711b261b9435b943528720854036814305211426366874b00020404089800903261f94175850909de183c41d89f31b0e15c47cc847f19020aec186822f036201041c845718226064c33f846d090e18fc35a83910dca364c15d44ef89de15e2284c00102021d2c38386810d6e0854283c00d0361130628f852906d9124e35d83f7918202021b0c7fb23524b22173c3ef1acd09ee02c948684a70004099c1010e962fd2090c6e50de2094a03fd02705ed01c625985b2800301c4000800d861a0aea000c74b05d61d3c3a8868f094201fc000800d00e212742a786d90d9a06c4658827b02660bdc51680c50e9632c42de87e70a9e1a3c1c0838d02420aec1c8831706320b9c00f8cfb06c227cc5068d7302b6064a1b0c96b1b0e158c34c892103261bec51e42e7818a0e0419480d9088221e417389f312d6361c2b1869905f6094a173c83d0f1a0762099c3630db206c41f7830b068a04cc042836102ee04bc2de86cd07020aec173806d0be2184c8928d7285cf1b3478a8217085e0b34173436182ee006c10883438be201b2173c2bb06320c5c0bb85bd0fce1a3c2a783810652088403586030b5a16bc0a78441000621e444b81d9037a27cc4fc896b111a10e453f85631cda121c22f87eb08b909ee00686d90d1e12843a58cb10b7a0fbc175807f000201c424e854f06160d241a583f702660214076827b00da17c400e801b01b10216a39861f010909ee15d8319062e0c2c1a580c506921f9c36683810652085c15c8211072250ac06c82cd088221e40ec89f312d6361c2b186990f5e094e490819283b333b463788be82670224042806080e301fc24e82bb0002076403f86cd026600240c9800d0db20bac34784a10ea21d3c1c0874b04a6185c42189f313e2362c6c389a704f601c41b0835919021ba4078836308fe0e441db851f009204ac658903f034a15da13dc6cd0702185c2a285470012064c1758329046226cc43e886711f217548548bdd0a1206f464a42538a8a151c335815f0ea20e0419482530c32210c4f889a704f608c443e895084f70e0430c884313e6362c0c3807106c20d6437480f101ea0d8c1c8819500923c8a129c15f0652285497185450e9e19ac6408d450d36120c4a3894b127a270445484c104f62f7445689ac83b301fc36681330326003400082eb0ea219ac46e89f3141a1b341c082eb032600247a786170c3219ac49d899b11ba26a40af840f082222fc45188f71292094c14081d90016120c6404253917e24f43358bdd1a4e002c2248aa119021ba411a415f8702184c2a18f4e82b71ff4658832119561fc42f985f10d0a01b40a7871704a652f41bc8fe082670bec000400d8d1e0004175807f0d9a12843a8874f0cd60e04194815f05ce183c30986190c2e124c0d88507081204cc48b8571068622fc13e88dd0cd6151c2a2800d00b2220c4aa88c71a4e04f40ad89ac801b15142a3866b07aa3ce41d181fd125a00344d589551a4d0d0e48b85d110f60d0c79c81fd138115c648b866b0f1a23747f785470ae104ce0d882eb065224ac4d48133074615fc1ea8dda82671ff40d8839d05d60ca413e827f117e21ec1ea8461025e04cc2da85bb09c217c4220945909ad141e0d883810d9a185c30c82eb0cd60024283457f87561cbc09784b30b7515c619488bf09c221ec0fe8f388a0f37ac20483cd13e627c446e8fef1252151c2b883a289271b341c086170c32184c0af82eb0cd60ca420484930326002450689f313e223747f78929134e151c283857184fa09fc27045078746349c1e78d0489271b3420483810c26185c30c860f0d1e1ff465582bb0a0e443c249857f01e215c43c19225107a03fc4f983b71b16351a2b8c49308820aec3fe866b1daa182437e822704820e441b6909f059a3a3c2a384e08a0f3f843fe87f10d0a32ac2259377297a16d427185f30be242d4467806c85cf000417d82e6892b03147d943798c6e18cc00a434381a225ac48b85630d3a3ce219cc2bb08320e742b88efc85f7153c176c7af05ed0b9e175874f0ea201fc000815f0d9a19ac1c083290326002415d92d3083227cc4f889f91f3a361c494888d05da0cb467182fb05ce27044d9890510ce0f3c0de87f507450b9e13f82e685f71a6c7408a4e85db0aec33592d313e63fbc48b84191f3a27e43a8874f065206c417689b30e62219c1ea800685db19ac13f81fd05cf08c4456419d8b0606520afc39d07fd056e48783aa807706ac0aa40018d1e1284126874b000217b401d80798ad604c403c8566826316cc85d802280f33eac6e393930b6900ee2f68833064e0fca003c1b10576147c72040018d1e128412682eb00fe1b343a8874f07020ca43a5861300760b9c0038079082221044f989f113ee27e46c5892f110e2234098815f02b60b3400a86cd0c261044420824d13f222344f989170db20bac3358195000232c41f783212286396415c806082bf0e043668613082221044f8892f13f222344fb888713e6) (ReplayFast.packedGroup 6 0x1f2222bc1f917c600021a5c0a70ac50b5e09083908413115c68c41f98696147c0d882bb0db21014153824d05d60b5c25082610d1e02cc49a89f108e6049c2a180b3123e1d5434783cd0576101419490e3044e07e40c981d10ce208c4a08877d12260344104836888e7098415d83290d9a0ab4506891705d10b5e000874b10de0b5c2f3882c85af1b641a581b1079a147c15d840507fe0a9c12682eb06521d2c2a184db05ae064c33885230a161ea43be88dd010e427c4cd8913018a034449580f1046608c40778461074607dc158812f0e3e11cc3a7869b0e62219c3658481113d11ce080870902661adc3f7867f01850b5e26d8249054e09342a186d9069606c41e6851f057610141ff800105d60ca435f923b0d9a139c79a941111ba427c4f88913125603bc1d182b105ae1d3c23944e78db20d2c0d883cd057610141ff82eb099e1c8c6b783a303ee356449544db854e09342a186d9069606c41e682bb080a0ffc1758391092a135c0c98d6f03ee03bc48989271cbe504226bc671265112561c8824d0a861b641e682bb0202133c8bd434b80020d2c9fd84a088e70e941d18137026a1c7c13e88671086186c44f434b85761b6420283ff054e093400082eb06521d2c2398fc103260d2c33883910e12331c9fd8cc902661af43f7867f04c2117c1e884d7024e21a443585c90a8623cc28588dd0c1e259c495885b10ae158c1d287f30929135e13083d105d6064c33884050d9a00245068d070f6227c42de89290c420e9409785b488e7086c1c886d9054e0934175834b05eb0bd48878c2a86970aec202819303a219c49948d8b0a8627cc0938a0d0d990bd637889c482eb1c240ba42098412238c53542ef9b8e16da153c0010e960a9c82684a0854f1ddc0004253906636d42b7407f8b060e02000c07f0d9a000400782530e960a9a15fcb6f08e6443c5b7914109fe163c97e8177042a0a42153c10117ea049c1c0824104c2170c284819484bf0d2c1a7821b0735090643087cb017e359a007c2eb0482064c338807f0d9a049c00081010e9609342a1825f04c221843e58d670306180c41582bb0db2395c99483910e12003a12fc25300fe1b34120825f03620bac03f86cd024e0904129800102021d541c0824d0a86064c3388329120224ec3d8890d123e0f2c1e883e50db230c419082a7110a0bda153c2bb049a16fc2a1832907220db411786251c32103444f8aa7293d097e093824d05d6064c33883e10f61090600081010cf601fc36687f90e9609043788fc103f21e7c35a8635092e0afc3ed825f29c90906000810100fe1b343a5863b0cf61fe43788fc103f21e7c35a8215048218d43069480827b19ec3788ce90d6901fe0008101027a01fc0afc11305ed04f603f824d106e094c000810107020bac3a581930012136c0af813d050a098413485d305de0c1417a82a685df0e04126883700120bac0c9810102be0a1413084d70e12174c1348ec3060e0a6417782f587960bd226bc1010ba620dc3408cc70877121417a42ef906e0bbc17ac49d1af90bbe242832128550a9e38487e11d861f6417a82ef078a0f040a387ef09fa1332142c67109521c2409981b90c1e0de473e830513e2269c13d82a70be617c4414806d04320a140b842a79066008c1f984b31ada13c43978ec50fb609dc17a83c884f716b40a788330cfe512c1f941b98e1204cc0dc8147029e19fc6b686b5099a13fc2d941b98e1216d42dd85f30be235b426b8f8700da146c0b0c307181904f6000825300fe136c0af80090326093417586d905760924338883702020e04194874b02c237ac40a89f313e227e47f788dd1252269c446813d07960f3415983cf106606c42f985f1043601b40b8827b04ee3f7209ec4190a8e0e8c1d2827d054e09fc4d9887d120626bc46283010ebe10ec02a81b90279057e175819302be093226dc0090326094c1bdc391106e0aec24e837a8953478c41785f107e50dee11782bb06da363a0b0c2610ba612b2099c6811c7d018e16c806281d719fc23986b480ff000403f8133032901fe2bf82610002040408280eb0362398403f40eb870220dc1bd80eb093a3b32075c57f04c2058436c8001020203ac1c081bf06521d2c25484db09ce39642f68613192a002433d86f10ffa50fc9f4437b85d60004080893318520dec506923903250dee41b849c82c30bac00081010afe09841bd8381037e094c3a58f7508120f3449a8933282e24a46148193074619ec55486f10e3e1ad4675884108e6135c28e40eb8002094c2bf80eb03620dec2768381037e098408083290e9612a40b0827b056232446b5416183620dec2de8381037e0bac41b8161106615c41f98aa903261274a0b457183621b647ba8409126a24a423040eb89da0984080838101d61b6420485710b1605840b68fb08b170ca42c582b304f5162e20483290ae209ec77782a7226d15fe00081010e9615fc2de858b020a01fa2c5c58b020115fe00081010e9615fc2c5cbf5032915fe000810104a61d2c2844571820a0eda284d02f1be6031474281b1090a0deca244253800204043a582530a0e40bc7428df289b70f2c1f0883304c112a61ee83df04f505d610d8cc702ea1af2147c4790ace44845368e61095201ac2c7425385ee0a3c129824c85cf039c6f181750ad90a3e185800102021d2c2a78509024e)) (q (ReplayFast.packedGroup 6 0xfd42f68e591ae6184c14f89f313e227e46c5888d087a4bc40c985ad07fe0cf460586731d2e1d242a5823106cd16b63b18a9122f220a472c83210062108c6d284e287eb0aec65888a110660ffc36c83cb1dde24d4499892918520e946b9812f0996008a0f5c1eb0b59095e12b8dde83d74fec1c085d50bda0aec6b989f3132639641fa8e7f099e000408081eb16de117c35281f7006e450a0f5c2bb070217542f68d7313f222344f889a71cb20fd4619840f1cfe04042d88195037e10f417c85fb0ffa300c3d081e11f2607aa2fdc3f505d600040c9800925a2338c13b8391042e32822eac5fb0b6245041c082bb081e0bac2ea8d73141a16d40c9891d1fc117ee15d840f0c1e20fc1c085b10bab27e44469141032a06fc21c83cb0ba320cc7cf8c9e8b8b51d48e045b798b601b22d8c3b716d20db22d6d2410d9916961fa8ca68b333be45bf8b668b1708a406a457f8c2a22fa205c40b177d15c670592450f6a47ba2b7c06d1cb215ac0bf88328a7f1e9c4308c330fb112568138479205e1c3c67c89090d6626fc37f85bd000245dc1308cad0cfe40cc43b935f00da15e429e8a8b0c1e099c9ab87db0f0621246de86cc84c7183c67741f983f2064c135877b0bf621bc131867b0de23392131c56f03f2064c2f385f704d61dec437853f049a150c1ff8719099e236c48988dd1352040415d86d900020ca419682630a3e3f9c24a8783244a061c0d444958ef621bc3ec8307092915be135877b10de464a131c6e50dfa3fdc1c841f98f0a19c42f385f7049a150c135829f0b7a1c6400083290ade237449589a90e524b4425f911f0db210240fc827f0c3a098a2b7c26b0ef621bc8c9826b0db20c3c29fc1b107ea20ba29cc88312f914d64168831059216cc2da8bd91e81147626885b284c71b6417580010e5609f43948329035212f413183cf1f4a138228dc66707661d0a284c7ef0d161a247fa44fd89961d1a1d5c9291f1e17342a58597112e21f413f83aa89e3172488844e7828e136c786814e89b7134c3448740883f107c3c882331a41131e059908689771fbc344814f078d12868ec8022890327ec814887c88e73aa42ec8db687771a0c3d583ba88a7114c3a044719e1a115c3f58689283d115e3a084c508a7132c0364119aa46046207ec69f0d4e19bc1578720807f1ff407e803f0af110ee024870f09610eee2688740876b19ec675430380da051c2da42ef89a2188c2d942d7899616ca165c783232d0ade3408e34854f053c2da41f98a86102442189f1125e171c29c41e780d6019c302411f8bca17a4036402f8e120b5a000c1f9000200bc88f84a0805f0aec08f851f0606049c24e82eb0d9a07e4153824d00021a3c017911f04c100be0d8830d06521d543a98485055a313400c89171fde00bc0688a66823f0c0c093849d05d61b340fc82a7049a0aec00083290e960c8421d84a104c2047c2de85e50bd244c4036821d1f820d3c1a48193001203141b18d7d056e0f943f38c310b62363a08fc74b000207e4181843b0942049c1308321093a0bac36682a7049a0aec194811f0c4230ac2da85b30326002450689f313e2361c6288ded186226cc0e78e81029e1b946b6411f8e9600040fc83030876128419081e7023e03141a78d5b043a0b2c04241e785d61d2c00081f9060610ec13087550942049c190849d0d9a0e74153824d05760ca41e591310a7e0bbc23b8d69224214140f381930012131ca048d7d029e0c5c2ee83c90b6a30c463888f5059a0a02177d1310a7e049c3668277076a079c279802283cf0bac6b485050326002425986712792283208fc74b000207e4181843b04c21284093849d05d61b34153824d05760ca40f385dd14d6115c13b82ef1ad2064c00486712812283400189f10882269c08f872f0966008a177c2eb024e115c190849d08a6047c30f8dcb250631c4177411f86420eec0a3814f029a1a0410a8d5b280a3a3414492af0692047c03685350c461972229c1270d9a0aec19484410cfe114c2288003198e008ca048b85029a064c3788e8288af0c84093849d0d9a0aec19483c100c20f1c9418705029e1104001940903261bc46b484512a41079e3a5800103f20c0c21d84a10642049c15b81e7078201841e392830e0a0b2e0a3814f00da131c29f84710a09079e15b874b000207e4181843b09420c8413b82cb1f8235a40f38085028e52340a742cb8606049c130849d05d61b34153824d05760ca422b42b78e9600040fc83030876098409384a10642127417586cd054e093415d8329056e08741658fc104ee115e0c980090ce250245068d7d062e0c644f989f107ca25ac4d38c310ac61cbc4a68875097640d221dc5e719610c0e0fc843b04c2447c00042b7856e0c0ca15443b8876115c36682a7049a1724175812d0a8607e41ce83290e9612741b6847300121c746b4845f090230c46f683e513ca41fc4b581630ac512063c68a39155618748914473893a1b342e487550a860aec194874b08e635f441e819307ca27cc4f88d69186225ac6c5892f2306117c460856304521aec86d443b88ae1b3409682a7049a150c15d82eb06521d2c21d80090e3618ec52b81b0887704b422b86cd054e09342e4874b090218ec21d448188ae0a9c12685c90a8607e41ce82eb032611ce366875505760ca424e8d7d107a0f944f88c311182) (ReplayFast.packedGroup 6 0x200c32280f105f21b94400857b0a7e218471b84970acd034e1e6830f122a24a4339893b1a360cd460d83a30a9604d40e9858710fe22d441140c380ba014403c803b148a029439d851f00ba0194093854f24de030c06980e5139e24545c180da81cb200c14d826f0dca21846858801287a1e9c1828c9f0fb1036e48a8197024e15242a5854f13b2223406d83cd1a3627fc19a80e183fa27ec43f8907116a38b40de8cb681b727644468915032e2bec58b86e7024e15244308d0b0796396c101832481a749bc3fd81271276236c49a89cf1226200c5c186e710c22c5c5aa8b052716095c1e68d1d0c1e192c47940c394462c4c5a18b011682191c1e686e71792396c40181fd139e27344ec892912763e3c5c4888d1836152c43a84911a3a04d44578107104500b60168236814b01743fc886118ae1e7c54c94951c5501e61c7805d80ba01e45a9803b29261b5c57c8b1f079a1cec12589cf122a0cd406286cd1a3607f40cb930b04922d2451d856b0bda1ab43d792ba80f3017439d803b0a9e030c1c080790a3e029203cc03b018606c402e86d9079a10242f6856b018a01e4307883f13e6245c00340798bda159c235856b00f20c9c2da812f258e02e436e81411b661a2c14582ca818700ec39d805d01a6036c070851f0a9e030c07289f313e227e448b8c79125222345c188030b0e046c1878409079a346c60d939d066a0e8c0e98139059e3ffc45788f510ea3e3c81e411b962a2ae483e86e715a2025458b40e580761cec02e80d301b63bf2070c51f15de2b9c37b800513e631e440186db0dce1eca061c51f26f22cfc5898aed01860f3477d89f313f2245c63c888d066a200c21c86e7021e2d043d78abe81b7147c30786131c164de459f8b1315da030c5a086e70cd2200c4e789291276167460d40d381a6183c2f6856b00ba43a44f9891718f200ec39d851f100603142f6856708d6017403c80e10b0e03946f38b15157241f437380db15a21b8c58b40e595de1b9c9788af081c32c4c57680c30881034e2f6856708d615ac02e8079064e00ec28f8e0b0b6a04bc9638a2101721b740a081a71a921a2c1458ce70aee291480387ed232e0f2c6da847f0f0607d411380e11ece37aa02ec05d0d9a1cec5a488150b0e034a02ec03b0e7601740808381064e0fcc072811b0c264bc43b181930ade20cc1468157035e27cc4f889f91b16223414f86690702184c0d883290a3e127415d830d00be51c470c94b707e208c41c886e513f60dac48386af032906be41f883b08061e0c1bf40e58e7601741c0803b099e0394309815113e627e448b8d8b111a184c175800103620ca428f849d05762f341868c4900be51c444480f10a96300c0c9800904621aec52a4151999e0aea072c03b0bda054202ec03b0e76147c19383f30a4a01744f98c791006161c37280e50ee21a0c0d740e580761cec28f88030dca0a6c072826f15810396072815706d506be3b88c031c161a1434387ef035e112c48e92b480bb0cf42928613064e0fcc01d8c451076100c3c185ad069a039402e45ad864e14b43d08c031d721a1448e92948a4b00ec39d851f167e14942d689f31b1631e440186e71682300c078920e8b5b183c39d83668a4b1cec19383f3067a382c27387930ec615bc146852528ea1efc3e2806122b23b12292c28d064e1db48e087eb0d12458426a44e7967e0fd65a086e707e90cf601d85ed02360546072856702a215aa072cc7d0ad60fcc0728ce6823717b43b18833033e0fca052c6130db210240d883cd1dfa0aec19e8f7d13e627c44fc8c491b161f3c44680a50b162fe408d444193a23bea1f8cf971f220e440fb817086cf333c580433d800e0aec69f891284871a242648740833f132c011817f89ce0534a3a41558712350202ec56b144205540bf83f100ba14920aac6e12046019c292415194421362061cb4908122c4a01dc33d007500f63fe8caa8077490401e803706ce039c1a785d10bda396430085ff042215b42e2846b0896030c01d81550aee067c5b9403d8ba2398472c862524820d9c2e89179104a2a4404184411cc217b42fb803d0b620e9c2d686450486401c40189cf139a322c6148b891996054462292ba86cf490401e85b1102a0d9c08280e7006e4fec32b91431cfe4f9c0fb86230bda3964108856d08be11ac318844b1806472c1fa863316a6034ca108b8b049518ce8e5926f188a4af493e4631880644ec8034623a2820d9e1b38e7f0c463964312c56d08d6443c1de462386ce15aa306c6e716a513660118fab0b690d9e68b8e7f19ea17b401e85b109b24d141d3836713e631e440185658486191226ccc330aca17b4074832700da0c840ab8da5191a108c0418715090e456429b84d9002a11744cb87eb0ae90d9e1b3933b1685182664f8cb08bf71f9c2d345c586423abc146871700c24a0c00e84d50b8905468038b49157e2c045898151168231bc18a88088bab109400e43bd869e08441de43f596923dfc0c68b00877b0d3c10b84e286cf184c93f433d864e42d20f5cedb26ea0d3a01ec1eb22f20aec01e924107021b3419e80e7228216f42f68e590c0220a46708d730c260e444f989f11b1624bc1b386d903a21a0c3cb9197057218c4211436786420a3438b9351025e0ef48e0433da482127436681eb007a0e043b18e7f05760ca42d88195037e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc5fc90a8807f00fc0d886cd057649cc0d4403f8d9a040401d82bb0352338c4f989f1072223744d3830b07fe4b441f7803f04ee0f1c0a380ed0c120ef41a1426b807600f4126804305f500f6021803b007a496a01fc32107de0e3493c920d0692038c2f8919e807b010c01d92b3008600ec01e803f0b020b14021803b007a00fc2c2888f0596139a01fcb2304d600fc57e42c5807a0b142c08043139a30a41b342c5939a30a4667803b15f900fe66789f318f2161c4478abb012a2b4a01ec043007a184c59f83f5007a184c021803b16462d0c30782c51602103c1b8883d13e631e401f42c58c262cfc30e861b0f1a22a4451894b16021afc5918a23058a161444782cb957e025456b42c58a8619ac4e789d71276000c23184bf08ce23320adcd25160500f60ad803d00761604135426f80f60e8448581a684d72c945938bfb0dce063457e403d82b609ac01e85810a3e00ec13789cd18524df441e403d807600f493589f318f2160494f826e84d7056c307803b107209ac2c0851f04de27345c488eb072d09ae01d803d0b022c3c57e837104d609be2c3880315761b94049426b939a2e244758f5082b7010c59f83f5008600ec0ad403f8b0a200c55f86e5007d056e59187af0cf100f601e815b07de327c0a390a684c717c416b41f9a23217cc2f890b51f8506a624e883c8273478c25485f318b104de9b98b1715e2292c41e82d52739046e48a945f127502761c3835280f31b9ca29405d961e2ba45fd840913a24f2a021c86f0086127402e876300f220b408d85e680f30aec9fd81b1061a147c38c803b049a040416581930cd2447c36c83cd069a150c46e87e9263e021c04e87a9125630d411984610746364409c80f7207a23ec45e405d80861b3443782eb03f2389402182eb0d9a133c02e800900861b340fc82bb093a00ec126886f27f606c4186834d0a86098c7ce405d8086133c36682eb00020aec24e803b049a0ca488f86d907fe01742a1893b11b61fa446e891f1226243c4d493fb0362147c1e68fe7183601e468881a9027203ce3c5897e808700ec07993fb064e0d3408d8043165e2d6c57c8b530a86447c58f8459026e2b8a08dd3fb0ec621bc88f867d182620b41378e57058a09aa021c327069a03cc9fd851f0ec61c64437803b223e401c522811b067a2c0c57e8b050cd2010a08dc51f1266273439b829b10061614192811b0cca4e7219ecc29171208249358c6f29ea4fbca318359114608c436486c70d8a301c1aa432781e60b2e3b187970d061d0c137c86f1e760f9c6eb420998522e24a7a852a81e700ec88f900704120d340798b2f161a2d8458f8b5b06e2150c18a84d70ce2236c3f48ae3213e021c489890f046204dc34793fb15f20f3468d80791a221df41d183d304f21e9445c413780762cbc43785850a821c5456586530092121c01084b108fa33ec19340f384120d3488f9007007603cc57e8b07160a150c3388a0d13e623749fd8a4481e70dac137877304120d3488f900710de190c01d93fb148a03cc40186e5026e150c1658d8f24d627cc48b88dd0cce1b0c35b87ad162d0b2e3c18dc2826f286c5948b0f164e2ba45fd92ff079a36cc5f88d8f13e6505c09a8137027208c424088d481e7401c4e789cd059603cc48a8c290cce1c2493586b7279e3e248c840f3a00e273c4e6833d18522e243f294f524d631bca31835914624f3c07c803903ba228c7b880f30cee21f21b5c209223e401c1b58b03160e2c143739453141a11fc4f98c7910064ac4329836c86d708241a6911f00764fec522851f24de401c19e8737100616142a18325023624ec46d9471079a247c4f889130c36187419a926b019225fa1a6c86f0bce188429a433da00e273c4e68c2925fe49ac2a18d3d279d082688f900710de00ec02e8209165e2c345b08b1f0a860d3419e8b52869b0dc43358087213e03c411386fb091e3f843168e82841321bc104833d8ee61bc433d8ddd1ad1082602e803b27f615f4522851f04120d3448a88030dca1ff419e85430b0a24ec3338ceb06d62b0424794e128250dae33586930e262c621a6ca450a3e1ff4621433d964a223c12dcad31c160dd405e4209939a30a4935825b1df9017643793fb0bce188402e832704124cca193ce570ef10c968b38aee8597273c4e68c2925fe20f42a193d723210b1616284a50e8e3cb426a426fa7f6147a12bcb290cd62c92129c14d0c4e16d2125c3711619090659382378b0a2b0a0fac0491491055e29d847702ad078e30d850f0b4106be3108574834f10f46ab843882af132c28240bd891e02f4a918e0a82831ff4706413186e2392a083c1450b69030e3218aae817f1dbc229405d8c42179c2d9403b80ba030c120805d00761da47e6403b8186017491c81930d9a00ec0d8873b00020bac0048671017e1b6418784091b6637ac52a89f3000a237425981e329aa167c09840c3818601743e58d670ee63964162870c81cb101406940db91ea219a061c05d0e7600ec3b980bf08f22fd4386825303c600144a140bf80ba1dcc01d8df317ea1c343f7902f064e33e44e98512814b0c443544079826e4a2202ec05d00f2218468580bf1b562e5203cc05d00a201742a7873b0076049c03280790a3e030c3fd80a524de2c541e6830f16962cfc513849916064c3c56c80d3123e24d44e78d47086e) (ReplayFast.packedGroup 6 0x40415d81b11ae6184c2df854313e251c4077c92f0cce0ecc63a85a080ff496c03f93ff25e2333c4f98c7901a701f439b407f8a3e1c643098b23167e2c045768543061a01fc978807c80ff103c4e789cd127619a4104402f800a003c021803b005e0e04366824d05761b6430985bf0a8635cc1f7832113e224bc2d1807f025e065463490230c3e31c421781ad0aee121c838402f808600ec66f80430076496c017800f000a010c01d814100be27cc05acc79154901f69758581167e1b9c5a0405f83d216041b3402f808600ec92d800f065a0014021803b0c26186c30e8a2316462cfc580854306e2103c0a08b410dce19a4401841f139e27344ec88bf1146322c009893b1712223447088bb0006118c99891c30d4603dc600914b22ad0016007802f0cfa1d8c02180d3007a00140d8851f0d9a0aec36c83cd016a1c2409990110d6a50e40fb821908da13346c881451226046c614807c800b00ec0078763005e034c01e804300be001438490110266086433e86b508da50e426681450236183c803925b1df62744314405f808600ec66f403d8e0e0fea017c05f020200ec12686cd001e1d8c38c849d057600bc0d8851f061a00f406986d9079a20fc19c89f313e227e413b89171252223428d80ef1eb2222473180132605034e00787630272003c3b1817f07e6408c0af80d318e20a4c25d92a681a70fcc1e2828d01a620ca01ec05f057600bc0d8830d0a3e1274080803b049a1b3402183810652003c30786170c32067401e81930cd2057c36c8527079a04f4495893713e60e8c21b8deb05b60a8454f90fe82bf1d8c0bf83f3023616ec14684d323d500f6978800e805f017c15d849d0d9a003c3b1802f007a1b640af836306da0edc0b885f1099620cc1e5819d107e12844f8419d8c1e098a0b8c1f90ec642d445085f300da0c1c2d2821718120d240b880d90fde4aa42698edd04d9057e02f86cd001e00f436c8101005e064c33483ff0576127401d824d00860ca417b815f107e3cc44f989f91b1622349b58f511c9a386411880f1072227041c68049120a04ac0da81a682bf017c02183810076093417b86cd001e00f436c8101005e064c33483ff0576127419487630c1e192430b861904c6157c09e90b5114224dc4f985f3087a37ac03682f90f06302426d84ef01b21fac2d28c0f069d04f66c588dd142a4daa09cc5f1033d046e13185b501a717cc036405f801e010c01d925b25e24ffc1b8840f01a6337c01f83150b022cfc5a086e725d6107c02f89cc81a700ec02193ff24b6103c007804300764bc492d811b0b022cfc5808b4101a61b9c6fd411b8086003c01e851f0ec605fc01d92f124b64cc417b8a1b16462c9457e8b270e6e2ba44e789cd13b20c34645891518522e244468e1906b62ec48e3811b10821e0c3c784db07623b14051829112fe11c43cd83790796187a08dc9d9111a183c30b8619017e226426e8587117a0fcc07b85bb2046134c05140d38ec620f441f87830c1e136c1d882a70be617c4036845707e60a3425d40bf8c2e1864137405f98522e2402ec421155d00fe5918afd164e1cdc2078371139e27344ec8c291712223458793cb1dce393420d8a590a3200e444f813c807b1d8c0bf83ef196251cc2f985f1119500be007876300861e5c34183bb175a136c3a184cb221e42d445085f30b5616bc05f845705160ae41438429069e005406c935f039a06ca007c043007600f402e800f05d6057c0c9867103a60174175803d008600ec0af81930ce20934366800905ee0aec01f84c113e627c448b802f03620c3408d837b079a04e436c402f80ba010c01d86cd007a057c004819305ee00bc02083ff06f500be01e805d05d60aec366803f13e6361c017803b049a010c1c081b9033900fe02e82bb0d9a00f40d48ccf0012183c01f405d80ba00f43b9804300760bdc92d92fb022609ac50d8b23164e4a4c57e81e900be13045e2840f13e22b4c069804115d109ae2c0854316023dfc5a0840f031a20f433886eb13e62b5c46e8041061a18a202fd25b05ee044c97d8a1b16462fec593929315fa07a430984c1031a1bac20789f313e227e456989171b16269c44680410c52017c1869471179a2224118854b180e1aec47c93d283d32c8c6b98afc80bb00ec021925b25f600f417b811303d2337c803805d0b022c045a08d25178a274456b804115d901765938afd00ba2f140208ad283d300f43b9804300760bdc08981e90b022c047bf8b41031a0a143758ad683d300f43b9804300760bdc0898bfb164e2bf40c682850dd62b4a0dcc773196217cc2f8806d043a3374516413d837e240c0d3403f8ee61bc46b48c2b0ffa0ed46e3803e827304e43b981b90e1204cc1bc827b027a20cc30f85f30be21fbc266413d879620a407784d91ef503063f78e6f1d8900fe6b781e90cf61dcc2d985bb0be617c406084cd027900f6021803b007a003c17584cf007e074e0218381007609342df85430d9a184c194849d057620fc798947113e227dc36c81b1125e269c0099183110e0fbc2e390550b4204bc25f84bd28e621e413b842d0f1a1caa01fc03d0d9a0bac08084cf008600ec007824d07020ca413581930012160c24e82bb035200fc67189f313e227e42a285470aa6264c6c589a7111a1a9496881d30546270443e8a4f117223e42328d2921c6)) (q (ReplayFast.packedGroup 6 0x4ffc334830d02360062008c51f0021030600282610d4a2ddc40d40118182004408081930cd20934068800503620984242811b066a5124489855111b5046e2ae8555218a344a068c0110a0d02b62ed8e1280b30fa42ee80d1289100f60ac82e507d23ac4310901502fe00f2008c00500222c940608b270dce2f045968ae90a82046c02c8b2f10d220ac95f8b0f0b7a48da02cc0050dce2cb450d86431006273c4ea89cd13b231448738bc318522234849835702aa1f9c0568059112a25cc39f858882ab1b9c40189cf12760c3457e411b86fa2ba2056c3e9202a05ac5e44011800a0304008812700a249bc0568b51025a48ac27840ad800a004402880ad025a049c2e48541018249bc2a1886900ca1614315882b19de198c0f38cff0236070c4db8265244e005208dc11b157102b600285410022049c434805100ca2d7c0aa862b105633bc3318b1d02fa0c3c2c28605015a2b2427f8ae100922a2a0aac0050bf904f62da807f828e3ac40bf4011800a01fc5a88b5301822d2c513813d0a82055437291cb0b0a2b0402486530962121c67d847d0a02057c48f8b03002205c62aa801882bf00145a88c510166034c77b8b15241600ea0aac00516a2289c1be880318f22e3c58141458c42150432e93e10b6901fe09e80c10a82055403f81450dca472c373804916b628ac0af84b1160a245c22f836906ca1a6c349855506610516060813d02aa01fc1be814516b619a451d8803139e322c62885591e8e424c6bd88671366059e49d830d161905161be80c11006273c4ea89cd18f2322c6288bc31852332c849814502bf2e3c582407f800a2d9c5ac80050cd21b9c51b837d020a200c4e789d5139a15645e18c2917120d5c0af893b0a8e270458594f900fd057e0028df682ab04f406093a501ca0554373823682ab055440189cf13aa273463c8c8b18a22f0c6148ccb2126161456181458cd20d5c8738a02827b00145778af901820c945788af7141e147c5728803083e273c4e68c5121ce30a45c49135027a05046f2916d056637b460c886682832b9428f854115f2190c31081c5299a3ac441e8aaf0f0610842388a44827b00146288c8b15ee0c947338aef025a022c09cc55b0d3d04ae00282bb0d9a0984194849d1535046e1eb9411104103de434879f00a21bec2a0806f0fbe1f5c31782c319fe196a077c6ed040614c44e78c8b18a224542ac90931af63f64a6088670056290a067c6210af103063d78255000a030412681b1032a033c36682610652006415d40c1818203bc9788005165a2c9412b812d1562096a077d2f120ce03043fe80e5025a1614247857d158a06bc186866b09e103960028d9a81af188470540d3800a2d440968b7e818344d457440ad8a86080c376866b1b0900fe2a4854b10f2239435d803f036d028e45189fb130900ee1bc803a80873e4c75d403d8b7a16d201dc51d0b6a053400a400fa97a15aa002c03d008600146b387cb0306003c093803b0c06087c72b407f917222fc07b8dfc808700140078065024e00ec01e8043065209341c085430b7e0bdc028821f05d6133c15d86d9148a10141e687af00fe23cc49a86491a390286344847f1f3101fe0c982bb061a148a021c00500a2003c01e851f000a0194093803b008649bc9ff807f0a86286c5918b270e6e087c4e780e519bd01fe002800f00ca00ec01e93ff061a010c937893b139e034a021c00f007a0014032812700764bec17b93ff012a010c2a18581167e2b5c335917b043e0f3466f4043807a00ec17b800500fe087c66f403d800a218c88f862b1089003e0028051001e001401d8043290a0bdc12680a3032601041c882bb024e150c17584d7007a1b62021c00f000a049c01d80a1008607b49fd82f700920e3443091f3207e02b430140a18076021e3d780b6807f18442bf400f800a014400281270076021ca4282f727fe0104051803f19be101418a80c10a86160400780a081832c9c9878ad2807f00ec0029485007d028e02082f4810f0014093803b27f60bdc9ff8371014649bc0218cdf080a0c5406085430b02021c98f80f1044e4a4438a838d00922184138812902560d1c5c340c180760bdc0028b27261e218456991f317a20e34024903f00da02b627f8a8a80874fec02140a380760dc4002812725f60bdc0218cdf00fe150c2c08b3f0cd64c7c1138e2680ff02541b88b2515a6223c4e68b8920da351a021c03b007f0bdc01ec0050076059a007cb4316022d045898315138500160028043007600f428f800f06520e04366824d057606c430985bf1ae6150c1868583189251c44f88c0b03ba24bc2d09055089a02b40c8887f005f22f407b400f808600ec92d803d0a3e003c017867d000a1d8c021803b05ee4cc49ff862902261c1ca1c840f061a404435a81f708da00fc2c08b41261e2b5c09984cd01ae07d40bd817d1ff500fe186840f14362c8c0f48b27181627cc4f889f90ce63adc1188917111a04cc65a8bcd0146258406a403d807e003c017839d007900fe007802f0cfa1d8c021803b05ee337c3839195018232c40f8832b0d6a39a414a846d02ee0a42017c005001e1d8c021803b00fe00bc01f83810d9a093408082bb0c2616fc7dc85431e6203bc4f8403fa5e6496c01f807d86e24ffa01fc39d0e324ffc9788315007e01f419e89cc80ff01fc1c086cd049a) (ReplayFast.packedGroup 6 0x66c451898516160c347408062807b03dc02b80472396004414d89cf1916314448a803d0f462b8a01ec05701ee02a4023829b139e314484991cb1916332c4ec888d139a30a44ea8bc3016600440d781db15a200f41f0905718f5076e628891519161e8a0d7cadb03b6344a07bc0a900ae011c8e58e6701ee2bc20bfc803139a30a460c886707ca4bb207bcaf9100627545e189cd18520d5c9fb8acd139e322c54e8b89141e1c6457294cd01f64e5c667915f028218744de40a980ae011c32180110a9e03dc054415593f6241a086c5e3028903de096926f23960a6c55889cf14160cbc56e40a9825a011c8e58af915e22bcc566915d1006309c7118337139e2734116822b191631444d38c292386272440d8be9107a0e7c1004057800a011c5ac866916ce4b845708af72396190c008854f05361cd44e789d5139a2764645891511162f0c614888d00ae001438c8b5915c24b8481584eb0cd20d5c6e7874b15ee190c2a780a9163a03dca7a85e30c4205fc2da40f7915226d43ae83dd05fe35ac51a80d5021a0972054c005146e05547da8a5e80af00145ac8c8b205613ac3348b6706ae373c9658b5f1c4620f462e819b01522612023c05700a2001402b8127008e2d4407b8b3f0b8604b46ff86e5035d07961878c3a833b00140f24047808e15c402b40f781ee015a023c05703f2011c376879f033a2b5a023c1f9008e015c40189cf18a2049c028834083f31f0402b404780ae15c402341e5939e07366fb893a808f001402b806525c21b440238b0b07be396a0aac3d51235011e00286d100ca0144a3792e115c241f44e78c8b0d462d7c39a87510e9e28dc09380110a9e225c4a28b0b061a3e3c023406393f624ea02bc05700c62d24358800500ae018c5a48a3b16a62d9c0aa80110a9e2b8c330820320fa273c6458c5121263aa47ec8897128a0734732406380c6035a0dbcb01081e0ab202bc063013606da029c005146e2c7499e830f079a27446f58efb18de0dcc9ce905708720b5454f89030602014c02b8889208e10d20dbc00502aa1afc0db8a2716a207945bf89e513d6245c4468b0303db103c17441e5800a2d440f281cd84d207320f2c00516a20776096874b01dd06de002801100c6055406b8269036e073408e87a10f5e382c4ef86670c1e30a45588d2f06cd07363a5812d0d061e5c37d81b98e8629943ec82e3061106de03180d7029505ce2f7803a829700143d786f881df1a0c3cb87430df6150406887db0296403a04dc6fd0f42382c2478c0303ca08f41bc406381de018c0dc80938d622d22031c0ef02aa0044049817310061b9403192f10ee202543718e0b180604740e983e1025a1fbc0f2860f123a27ac17c83051e3250ec44688fe80c706e4077405580aa27944c98917039901565bf89df185253d41f089e5122e1dfc4f5888d13ce26ac335819111a2240c0db8e2d00aa12dc0e08be90e5a043c3c6878b0136350c18080632201074e00292f10ee2382c60181e5297a15ac2b692250c1613fc29b858f21721f6a0dcc0bd002105ce04989cf18a2004408ed2f10f42300c04594bd209d024e00280ef0dfa004405e80930df102f637e854128161b8c48c80bc801f1e840078c0281df00140aa80ef16a22d4c08e8b7f13ca31e440186e502e606be049864482e700145a88b7f18a205ca06ac05303fe0bfc502833b087e0c4c0e088d301a905ce2be815f8ffa0bc208ec00502be2d42077c15501de19840028b6715c641f44e78c8b25164bc45b040ef82aa00442a780ef02e604743768a0b035e190c1f08b7f13ca277c4f58993122e31e4614888d29ea06e44688903039a38b40db80550382043c00c857c839b0a7c1028a352316426c0628d390d4906e60c892f1086506de481896d10ce38b40dd8588832353d40c841af95ae50943c1819d8b0e3ae45594173800a03bc39a92f128dd03be0af800502aa00442a78a370da22b849708803054a273c4e689d713b20e746458915125e30a4443888d29ea05cc0d7819d015206f40bd861301dd06be0029415180105ce02a84eb09da1394351913f0fc619bc33690db0b4e2314053887c8153001440189cd185253d44ec888d139e24bc48a8c8b146e05cc0ce83df21ea359419986a3015205740b187e7062217ec21c85a3088a104430d8bde833b0014a7a8a3714be219c0c8ca3927da2aaa0b9c005146e05ec0b941838df62f3a0bdc16b02da0cea0b9c5390bc105560aa817301ae2bb42c38095156905ce002815515ca2be45778a0f15ee05cc0bd89f313e2362c62889a7063e01346fc88fd25e220640028af70b9e283c2e688971afe2bb4579901d03061e0c05e41838e561ca485484bf0006431a0bdcae506ee2be20b9c00515ee057e978812c82ab1ebc07d40ef85c205ca068c5410df61f5a008c0050022034413081b1049a016c00084cf01de049c00684f081df00140688011070209840d8824d0ba6344c4ef8c2900b61b340778009035103be068801105f60932068c51f000a00440688b2315d22c9459682f701de2cbc09380510f5e170c0968d51164d03be0028b2d1646286c1768b270dce200c4e789d5139a31445e18c2921263aa44258ced112903460089287000a004480c82f70b022d1c1f080d11692049c3d785c916821b9c80a40d1800a16045118b4705ee03bc56b80951682))) (q (q (ReplayFast.packedGroup 6 0x373c09580be811b1d5c3ac874b19da212c879883b011a0e8445f878310ce031c23989eb0a5e223461b40c7a12649dc754887a808f06c40e686d9008e1d343c280c683a7074c04d42a5a5e200020f3c0b3123e131c3628930801f16f40074005800a079a151c005057d0a86002858e85270014302428b800a16e202dc00500b50a1600283ac84f7001437c4271800a0cfa137c0050801088e002822284270014109426d800a5052135c005095909a6002870284cb0014a374263800a30f2130c00519790976002849e84b700149654257800a4b5a11ec00508a908ee002933c846f0014368422d800a14ca115c0052159087e00290b883ff001451b41f9800a2d7a0edc00504d1073600282608393001457b41bd800a2b220d7c0051659067e0028b58833b00145a3419b800a2d9a0cbc0050f0105ae0028b5082c70014570415d800a2c72065ce7d1c2a27c48548e86818f19a418780b307ae131c4e3899b13e236a41ab8d451b9e29640fe8234808f001433481b104c20ca436c830f01660f5c4cd89f106ae373c52c88a300f622fc45988fd008e031c40d84a31b5227944ef903d11ba249c986815d1045031e1eb830f0eb202bc75485d913be5124651892702ba4caa023c00504c206c436c83d70652011c057881b094636a44f280c7040a264c3ca40af8eb23662023c3d7061e17640659448807b0014023803d15de2d440578051245604b48b88b7f21e2279406289171b1631e4199880303ee1b943fd8163187e23bc0788b151a8e2c0a0b1c005024e01445778b51025a2dfc4f28011196631e415a8d8b122e2d2c59f86450b862004753830507520e64a148ec5255208e41e483c1039207d2069c00516a23a2c59f40af800a00f45a89171015e190c5a9804716962bbc513816322fe49bc5a6812d01a6279c4ef89eb135630a4446872927de39f482b85111146261425f859b014a236a0b1c005007a2d445a9804716962bbc5138163139e27c44018b03081e3134362883c82d3267c087922c82c7001438c803d15de2d445138c51122a344c5bf84ed160619041b4816b05622e720aac8031c4637fc4e78591277902be002803d16a245c45778b3f16a602bc0028b3f16a227c458184f9081e402a057c00516a231446898835160500f600280470022153c01e80af024e01940aa8b59168228ac2e1805124de022c09689e513d635845588917111a2c141868e310a9615241f081970c720da415e816303fa0efa0aac005015e014433486e700ca049c01e80470022153c40189cf13aa27646458915178622346658169168e2d7c0ce8c150fce066c1ef81bd0f7a0ccc21f820303fa0554180419b800a049c37388030cd201440ce87e7139e322c5af8c1513b222344ea8bc3134e24bc48a89cd03362c2c20b874f112e27ec0fe82311d021c7c455419b8dce0f3468d87bd03fa00fc4fd87870e9e225a0b4cc51025a3a2c1978b42815f001401e8047015e2d645a08af116b60f840b489f1160a4ab48058cce82d300145ac83e118a2344c41a8b04815f001401e80470022153c3738803139e322c6288ccb015e2d9c57c8b4901663aa402b8d130b322c7c2de85c300fe008c2da84d31d8a0de400289cf16ce02cc58f83e105262c341e48403116d02be00286e71006273461489d51786273c6288c8b0cd202bc57b8aed027a33b40b3c57318f502be0028167168e1b9c40189cd185233b42c386e71006273461489d5178619a41ab8b89139e05a43f3817b081e20f40578e0e82f700145854169800a07320b3c1670dce200c4e7891507d2405403b820302f5059e3738803139e31443348c8b027a273461489d5178631e463d841312c9023e7528233048d015e3ab85d71bfd01562f58765033d00f614e8057007a190c02380110a9e015437386691006273c6458c51122a332c09e808f15f22dfc689875702ce268474e8b0c82cf1b9c40189cf18a22dfc3ab8669191604f448a82e5112e24fc0fe89fb02cd023e12480778dce200c4e68c2913aa2f0c6e789cf21ce19a46458c51027a27644468077011e104c8af89fd034d01de373866906ae373c63d807b07ca242c94d901480ab015c023801115e22d6c03b89350a8201542f186210cba06d4956922c80ab011c02b8b5b00ee24d457883e113e2415c48f803d0492004402a8719160a4ab4186852a80ab0f84321854f025a2d5402a8b7e80ef011c5788a2b0c8600442a78c5121262dfc689875700ee26840b58019160901de0238af118a22dfc48a801100ee1a6c1b48b0480ef31448498a2b16fe1d5c1728883118e01344dd889710f624541f090f51a6e02cc4978c8b100624fc4e689d918f207f4614888d12ca27ec82b841112762ab418980a50c36200c71189cd00ee30a409d8def097216a209ec75910360abc35040f78dce200c4e68c2913aa2f0c4e780a907b64bb2054cc51243a1b9c334835721ce22544d18a1080c71e0c5f44057800a011c5ac86690dce2d9c57b803d0492190c008880313aa27345e18c291b9e015c00287190dce200c4e68c2913aa2f0c4e7891519162bdc03180a90bc6188409e80528153001433486e706ae373c57b8a3729ea228c4fd81cc80c7001433486e7146e0c440fe8d43032e0ccc5f986a302d208ea02bc00516b22d9c40189cd185227545e18357139e28dc9658e23107a) (ReplayFast.packedGroup 6 0x1c3478017164e067c51592ad160a0ab400c89170aba07b40198d12802f07f40b88017035e096c0fc802d0c42001c2a08707011a161404e81bd02c60714024826d02f630bc186806d03be363a046c9cd185234940bd4017800e00b40b8805303fa08043108541002e200c2c286eb07c202345628785036e103c55b408d87c21c1c2a08621038a03843c281b7081e023456740e1945e0384583408d8ca6012421d848b090e30bc6e3806d0b7608640a6814f002a1a0425a4017805a05c402981fd04020e7432189cf18a235ec4ec888d139a30a44ea8bc3134e245463c852d07c22dfc9f790570efe2abc4c2808d1072144428a867119e630c400b872e84032fec59483e10c4215049be81b7836e35f20fec053005a001c0f3c76100fe19f431085b50b7616f42f285e9023e134c22b828d1d8a1e0c0f883c90796100c6be84cd018d014e0b8802d000e014c5ad819b0d9a2be458f80b3123e273c2a08707070602745718621009207145868c2f00da392c0efc219060e089ca3f405382e200b432180530362064c12680590db102fe288898480b3073405989f1126a0f5c187832900b2294c2048deb20ae10e463787911b99014e05f8052828330045068b9c80a707240298249018d02fe01685410c4205c49c180bf15d22bc45738409028245745799387036f505c0bcc5bd29b10506573802d02f22b34375809d246e27342de8c291712051420d814082f3001c33e85410c42161455a843b038a11dc26640bfa70600b40b8864302f206dc05f8803040602cc0f3893513e22d5456d937305fa077a05fc9cf13aa27346288915017e02cc4f08bc3185235ec5c18b1715a22c649f786eb16f106de0bc9383005a05c43218007036e02cc4f8927f016627c448f830f200e07f45828c6f146253e44c241b78c422c3c0db85850fd619fc340941f157105e69c1871902f2200c1008203016624d44f881e720ae04da0f3c1e7040b1bac5674203962e0274568420182e2001c33e8719270600b43108643036e02cc48f893513e2401c0fe8b0529f204da0fec0b313e224d420d81dfa0ae2aba0dbc541161e1614a1c8ab9038a13320bcc9cf18f224540598b83171e2bea0b8c02d0eee001a0afccad02f245ca016c02d05da001c91c802c818f09b412e402d805a031c0e681518d9a0e0412685d300b604ae0008009093a336a063c02d24b600b40638b4115da288c0ce8b23160203860b88798818f00b42c08ae9035e286c59383e115fa103c62688350ad21b1480a40bf835e02cc58740738b0206ba016c007005a073419481b10d9a064c24a83910576011e1178c4c805b001c016804715f2066c5ad8ae30dd60f844c89014808f00b40238b4115da06745118ad7013a31e40db4047805a001c02388030dca161c23c8073156602745614047939a30a47c28046811b2bcc9d08964808f11e4383902f00e6469c53690510af2183c296403d8bde01b2016c1db000e1c2423c9027137e32b443b903300da2a2c1339356802340bc81380c50b7a5122003c011053a001a008c02d007a001c0d881cd0022121419481cd02021b3402386d9057602fc0008b7f18a2057a016c03d032600b436681b10202073419482bb061a12746268a930d8a1a6c780883c805b00f40e684850d9a001c32181b102020ca4008854f008e1b6404686bf05761274095830d189a00641568a931326362c0fe8229017e000417584cf0d3e0cbc52b8935088e00b205fc329039a006406286830f2e131490840ab8d121352046c03d0326073408081b1090a001c00886cd039a0ca415d849d02560c3420f8c4d00321e64549823101560814046854913f621d44838301220224d4628881b05ca1d5c433408d8bc6325a023c30f0166102449a89f1107e440441e8a9320ae2a7c16a8203040a43fa003c03d0702073400381270b8606c408083290022153c0288001099e00340458e3113d6152c2a4888d090a43c46518203040a0382003c00703b600f40e684850d9a04040088047011a27c462882a510350236008803d02021b340ed8007017e011e0e68485070206c4194854f03261ba402389f313e227e448b8c51111a424c93b8ea91036031c441869b120a22d4199833b1c5a0c4c6ec4047870233b40c9884b0dd219a437281cd090a06c42a78047011a2dfc4f2899302a20bac00494a3141a2f9c5f28411128222fc35288f7040a07f4140415183620e0402386d907220544307861300aa01fc2da85bb0bde134c758806d1d8a42ac183840303be1f62046c0470db2073419480010d360234307861300fe16d42de800d1945001e0ed803d039a12141c08007042627c4100421398a2084c97882ea840300f41c081db000e02fe3668d7702a1011e67681cd06520c3c0598deb08123bec48f89350a3233544cf82bb045225fa003c03d039a121436681b1020200442a78193008e0e74003800105d600241388b7f1b524a345f38be513ca277c0fe8d871852373c1008e7c800f073424281b10652153c05f89f313e227e448b8d8b18a2223484992771d52220c45a82bb093a001c766858a817f1b340e6884b19da02fc7b08b7f1b5227944f582051b0e22346e7889f12060c0424e9100817f1b340e683290eb21d5c046860f0c26015403f85b50b7616f42f784d31a2601b476289e513d642ac6c3888d0806)) (q (ReplayFast.packedGroup 6 0x31444d38c2910321ca42c88e7c800b005c0168007003200145ad819b15f20f840cd85410e0e1ddc59785c9202a16143758acb01aa2b8a002c0190052005c01680070a821c1c3bb8027048203540024027805a001c3bb87070a82006400b8027018e06bc06a80e4804f00b400387770e0e150400c8029002e009c059800501f502ce57480d52269009e01680070eee0064014801707c2009c00280bf0b924054029c585019100163bb87070a8218b404481c301fe0b7c32e8577000a09bc02980610936274c54a86b90d020a62013c7770e0e150406a802701660f8455d8a1b15fa313420786c517e220f2013c3e1100640542e4802681ab18b40e180ff00921974002805280b31d2c6ff4053985e313c092401980322d6c0cd8af907c2005c01680070eee2cbc2e48ef7202a2794375891715c601645b08b0d04d219c4186811a803300a41ce8017005a001c3bb8019141e07245788ae90b92150c0298acd0dd6027480a8dff139e27341f183e512d224bc61493ef20f253d4038c17f117e13ac27288c321b6158a029c02d000e1ddc00c8ae915e201648c88af3226a19c400b802d000e1ddc57485430392172450785410ca610ec57294cd08fe117c69294091afa24e466d89f306320c5c1f18a6b10fa1aec2274019805a001c3bb80170032090403880c7005a001c3bb80bf00a6161440180c98dd62aca05fca1b190501c63bb807101ca06ba038c0710167150c2c28a070f322ada038c0590eee2aec59483e115fa103c5f88d2480b31c1c2a0867d0ec20504a3a920b0e821f6c00a852104ce12ba013ca1b139e27344ec8c51185222341728d1316fe4fbc60c85bd0b9a1d2c6188867165235ac90581b52a46197200cc02d000e1ddc00b8019004e28ac0cf8b2715b617245478b04804f001c01680170032031c003802d002e006408287770c86009c2a1805310061bac5058799159d014e2e489cf18a2344a013ca1b15a60f84375809d202a273c4e689d90b9a2454614888d27de53d406a817e803304143bb87070a82190c124865308fe122c00a82cd00a6009c5aa8a2b033e2c9c9568b050b920f84156830d003241fc6be8d8b0192062c0794027804e06bc136817b03f2150c506830d0ce23cba013c0590b9201c40138d95142501c62a18ef701c21e644f289df0ce2361c46e8c2919020c4483c94f50469016650d8afd0b121e64626896d0a961524118887480a71d849054029805a190c003802903621b340c980530db100a60148017005a001c02c8b5b03362be458f9493270602cc4e7809d15c61ddc59783830b92070c07f8049072a512202cc071039201641e6830f0476067c0ff8029002e00b40038777035e150c2c280bf037a18b421b8439038603fc0b486eb02c6012421481251d2206ca038c059002e00b49c180710812001c2a087070eee2ba42e48de5270e27ac3c1915d111a1d84504843680e301640148187002e00b49c18643000e1ddc08c8071016627c449a830f27062c9c9b981370b921ec46f5872723ad01c605989f1061e106c83c889912e216242e48de5289227944f480270299016600b802d00e22b9a014c0290db2001c01681b103261b3432180538eee01641264029805a001c3bb80530b7a005c0148b5b03362be458f9493165e0f5c64e87b103ee19c40a08b60805300b400387770e0e014c00b802903fe07240cf815d035e0c3c2a1823b079a02fc21c84370b0a06d417c81bd02d21bac0b186530092122c2438c2f002a0a4c0c081f50472083ca3f41698a860c3c4018bc9139e27340648f350ce630a433a887913d900a601680070eee014c2de801700522bc45738ae90a864e0c9c29015270e27943608a4511b900a600387770c8601c418780b307ae375464e944913e227944ef89e903ee00a4493814124fe187408c861b029a2c9c5aa93730f624e1c39381e4829b02cc4f8841b029a228a08cc1050b0a04620a6c94f11760f5c18783d30b1222743d8867509010506383850c811b3144614888d028237e2029c02d000e1ddc2a08017011a2be40e48ae715d24e0c2e484091e0e014c83f4119816624d41878a1b157610240b4408d800e00b43bb8017011a2d6c0cd8b1f29262cbc9c180b30b921ec491b891f0d864dac586408d800e00b400b8071011a0c3c3bb87070a82067c11d81af079a150c05f939d08720be40da865d0c1e3d3c0fc876128ea195205fc937126631e446e8c2910061b046f5408d805a005c0389383016627c47e885410cba06d40598935200e10e2038c0070eee057458b8a17161e150c3cc8afa80a7183ca6c4017805a035c00b81cd090a064c36681b100a600b432180070c42079c1758001001219c45bf803313ce24d44f889ab20ae20f441d8729082202fa019cc51134e206439485bd00e1005e0298171002e2d6c5978af9005a001c3108033123e273c4018585013a1b945658ae30a8207143298049161a32b42458c2f00da0c1c10c87db0732089c1798c9921c604640a68403045500ce310819b15f2314468985bd0b6a01fc5b0891515f22c34134830d0aae270a00bc01703922bc40b88ae900a600b4003862103ce457457980331006161404e86e5156a2b342a081c50ca6012421d94cd195a122c2438c2f1b8e06dc762806d0b760f2c10c814d191a0052019c9cd1852533441e401782e2) (ReplayFast.packedGroup 6 0x2c545138b25011a1b948e58581167e0014592858501862b02003c0ff200e005c0038b5b165e2c7c58686690dce0f4418a87b11006273c4e689d922be322c628892900262e24446813d1a6e0e8c1d285c11e51001e00280ff200e005c079800714562c1459380a30dca472c9bf854100ba042c061c0210ca5017632183d10c42030c4ef89331fb600e60bc8438800f03fc0799007002e1b9c40189cf13aa27346458c51178630a45c48ccb243a4fdc01c800701460172079d007162e285c57d86e701e6200c4588e03139e27544e6915f178630a48758c7a81ff005c0cf815d033605ac07f81af02f619a43738643062a200c4e789cd1276150c061c419062a30a45c480c31dcd03de58b8b0508320c546148b89075e030e5188c6f0185017657e87d3062a0172061c421130902364019237139e27344ec915f0bb60232051c3d1100648dc4e789cd13b2457c2ed8c511852223490e8efb1bd6415c68f8436811f1d2c09694750fb9005e00b808f033e05740cd816302f608ec18a930e811f005c8e58803139a2e24a1080172396200c4e78c8b199627345c48c2913aa2f0c4948c51011e401c77e80c3014600e45828fdb07a2164c73140c3800a49ac3c18efd0c1e472c9a485e32282159c22f80c302320b5c2b084e90abe088c108842281872c5c5688b1515f62ae49fb8e0301ea030a051d1cb139e322c66589cd185227545e18b1715a22c5487393f7153a05fa00bc08f002e067c0cd816b0cd21b9c0ae81ff0c86200c4e789d5139a2f0c6148b8908360d5c0bd83151dce24c4210893b0462028a054c005042e08348c585b6802f0014047811b01524d2407b86e503ae150414f9159221e177c80380170c1a2d6a00bc10b16962c0c00b89e513be362c61489310d8a49aa00bca2711e237e42e785cd002e04b2085c3d10dce2c1456183150246247c49a8f51021610e2091c3d118a224a44788df9074a1a4498940f781ca046c0548803139e27344ec8c8b18a224a45c4888d199603dc5ad8b0d16a60c543348673027a401c9b582c104620f4447886ab01bd03de40189cf1916332c4e68b891852314408d80a900722d2c582831508320f4469b82088073019407b90791606499418a8419126200e433988088237092407940a98152023a08cc12d24de4a3c34f9281170102a600285e322820512047c0ff01520a6c8e589cd185204640478afb163e35cc5894119a3960a6c4e78c8b199627345c489d51786314408c811b16b62c345a487d515c61ccc334831500ae3f8c54e8d93176221ec28b84148237472c14d89cf1916332c4e68b89185227545e1811b16962b644dc8b028237314490e811b16822c141d780571fc6296418a8a310c2e267208dcc51243a001c56b89b9160104668e5829b139e322c66589cd185227545e18b1715f62c7c5688b13162a2a74751816681ff067c0ae819b02d606740bd823b0dce200c4e789cd18522e2441e8a590b0e00e2054c24901e602a400284691aea1b9c5ad83d116822b0c22d9310815300141e89007100648dc4e789cd13b2457c2de8c8b18a230a44468ccb1bf210dc21c8c0109da21ec4f684a6811f200c4e68c29011e2d4c59f8b0308323112047c803139e322c66589cd171230a44ea8bc318a202a41ec83db01fe2d6c5868b490cd20c5402b8893011e24ec44b889b13f626ec1fc40ff81ee2d0430983ae81f717ac63e40a9900640544e789d5139a170c2e78bc318522d045118b4901522cfa079cb17142e2c7c03b8b1481cb0cb400240e18ba60e0206fc5cd0b9e219c52388f5050503562f2876b02ad0326310811f05ae0c0a032c41d1421009e74588190b922c8a008c00d051a047a006c25305de0052002c51f0009001e6288fe314b231ea002c007001a19ec8b48004801b0014003812700ca0044028800d00020bac0c98671039a12143d890f120620932008c005002221a43158027016715040e38c11034646da013c005002221a4415862b136e360c4384011800e0014377802704f6009c00882f6814b170c5914011804e001409380070022012c023c707205e11e48138181096214f41504011804e001c00287fb00ca0144093902f204e26fc1f08a21195a0a84008887704c6011a013c0050ff6019402880b3014a05ec0fc819f02c60c34375822f013a27544e68bc31712009c96740a5816600140328051024e029497d93ff061a0f849bf80c78ce21ec45918ad30b861bac80a40b3800e02cc05dc19d0c0e01ca059c00500ca001c0598b0516820c341f0858100222c9a059c00500ca014405292fb0ce24ffc059800500ca0c3409383e10f622c8c2e18d132892328c4f280c503ee362c05d40bf995a3ad403640bb80920014032830d0ff6001c0f780bb1fe20c141cc822706ba03c42bd90d1090e3b1452d40b3a7fe0c34093938301be337c3d8891f126a4d8c5918bf90b86048ca2440a58c0e001a023c30b1c5202ec88e402d835e00a62c0819c804f305c1ae40178e322e72002c005005a005c3168e0a802f21b40034005802e00b40038005039a06c43668485004e19f40c98329039a00a412685430f320aea014c329039a0aec0238c97072217d42fc84cc804f064c19481cd05d60004004867116fe279c4ef89ab18524b443c3872929ea39f450682d9097e164445180a51349006633889cf139a)))) (q (q (q (ReplayFast.packedGroup 6 0x143298715004100a600285df06a2039c8a08b6f0fda443c90884510aea0c1c653860f0c5a1944327808f005104761b8817a81e7001c03e8005000e0edc2348b6c81bf0e1c56940d787122b02068c38702c5031e38381b8813f0684002406f8b0a06ba014c3cb247d001e003806f0cf645a4014406f80de0574003802902f60c5402882650f3e05ac04f893b139e41f47ea8162813f00143cf81270a8606bc75c8fd5018e405a014c00700521bc433d806f033605743fe848f13c61b7c3c182271bd627cc6c5822c805301bc0cd815d000e027c06881af0a8600a4978857d04ca382c3078f3081a301bc003814b017b001437d85412816443c1d380bd0f5e040c271409f800e035c04f8007013700143d087af0136031a061ca51074502962e785cd10ce030c06f40938b920292037c0070df6024c2a080f300a21e7c43486ef00de03443ef862f08560b0c21381a319fe197a079c005000e03cc05b87af000d0466002867b286903de002854100820e340249461096214040cb4015800a150437d838d0092194c7e7848d0912005406c8d2a81e700140498541000e1bec91c940b221e03cc07b8119043e0474025839b030611d44028196823b001408e82c70592450a08ec00523161a540364119800e024c07980f7247204b437d900701d6012c2478cf081d700142a086fb2816443c91c81070fb61e0c91281c3023a04642de80ea8233001400b865d0422183c08c9142823b00140e1918b0d2a1974036860f0356061408cc3cb103648fc4f28b5318f21c2a083c00501ce150437d940b221e494490840f7800a4d2475880ee81e7001c05e8092802b489446f801481d737fc66d86608127001c0498087810e0012049c0050126001c8b487af0ae2031e1cd87008127024c04fc2ed000d024e002800724721ff470583a7023a1ebc0f081030c1e277c2718c291dfa024a032c1350b960f3c51240378252200a003c007013e031a003c065033e03ac0b186eb018e001c02881f90ce20574093817b04c24ca44918543178600dc0d740eb818e001c01c80050082031c00380d5800a0e3443485410e2a194c0248df109621144a30862f17ae547a063c0c700ca08f2063c06504f60194002808d833a11a40394065811a019404fc039000d023606a8065800a001c032808d018e1b94020809e818f0234032800700a20014003812705464dfc02086eb15a22b7456783d1062a031a046c08d000e00e404680d580ca1c1c08d82f68167494c002408d800a019400387070082023404fc7770a8221a4093862b257e310427d817d0525023600280650082001400381271006273c6288285139a2e2415184310b0228fc66f40398c5621a40594037800a00dc2a080e710d245044009211007246cc9134065800e014414e8005000e049c03291cb011a1b9c1af408d800a2cfc2c0864508d22c92032c12d100637fc4e785c318a209cc589405d9682170c6ff40398c56239c8b24019a0ea4a3a003c0050032001c01c81af047a161402081bc807300640038065047900660028039000e00645ad8b1f07a22c348038315261e2b8c6618b610ce21ec4597835115960dbc3bb8b48803300e4003900700322c5c582809f07a20c543bb8b270b9237943d8938713be249c10487271dc900668038039000e006406a83d1011a0174401810713be24cc6f28df911e2286c57e8b2925fe30042e7831513e20eaca04408d800a0f4434787191986023404e8acf15a60c546f2833d13bd0356003801901e6092408c4019800a401c01c800700323e1402e88030dca041c4ef8df911e21d2c2de80eb056e0aaa00cc00701aa0064032c7090235017620489cf139a276402e8c51185222346fc88f120f22834032841b180213b45d140198072285c9e78b1904062b444ea80190dd62f0c3aa875324b205fa046c40907a2273c4ec805d18a222346f28df911e2286c04640f38072285c587820315a217242a189cf139a31e437590151bfe25a461483e307ca41e4a7a93ef02fe226411f84eb118e0d2c09d40d59f0a001a01cc005000e03cc01c8b5b163e2cbc5869007062a4c3c57185850a522b2a051c4070da900e601c8b1707a2401c09b86430c4203dc4ef89331fb610e42de81b5229900e680381370c8603cc31080d501461bac08389df1266401c003854102320f4401c88f0823300145878ad10b0a14a455c410798522e249358a0d0d8a4f3c0988b0681ab001409b8621200e03cc003867d0ec2330c08389f31b1631e408c88030dca1bac2c2832b0a82035455981c500d9041e310864324d63bf463787830f22136c3a18741130a132c2688187002a47b4143811f020e01b2051c0070d1e200c4ea89cd178630a493f80a30ce23514506835705b9028e99c8b19145e028a09bc0f324b603cc04f81410dd604dc800414181e6200c4e68b89026e10c42c08118826f0014003852905ed027e58b9373013e2d02079c00701e604a6372811a824b036409441238dd62c1208dc2590009046659387d312c5042e3838477287214f454a8667095611fc55088d90d9d03fe00290270a060a3a079c00700b3001423c9027205e03ec39c85bd00b1030e18e88748147200c91b89cf139a276402e8c51185222346fc8a0d011b30042768b9c80bb10248af401789d20012003c01701fe401c0038b4b16a6) (ReplayFast.packedGroup 6 0x27480a8dff139e27541f2874b125e2f0c0478b6113864a5c618871d07ed01c60028707008219ec08c86f5287244c403680e31ab6050c038879712dd01c6002867b287244c4383811900fa25ba01cc005007200bc00a85410c860034020800716da181c082839d0f5e017c2a185c900e201e404689f313e227e44b58d8b18a224bc446875b22da37b4600874b011e025437591db16aa31ac61888831182235c053843d049e1f0c86340a78382063c0c49054812b24bc003839d15b62b744e1918318620c64249408f800a1c1c02083210cfa0cac122807d28723c24a1b947500da04fc148408d800a00340208007007201e4038802f0c0e017c2e480150a82190c5b68707020a0e74a7a8c6f107a1e0c03e93ab01f21bac5aa81910f1a234445f88c3011a27ac4468dc5012a023c4ef409582b205946568a08811f24445c481c1154e10f4040824f218d0236a7a916d0eaa2a1a03ec0050ec219f450c832b291501e60918ace808b03942e48543000e0e744e789cd18f225a4628892f18521d6c8b68de51bda53d4159804480e3103c10292ac80bf2b4c3758b2680730014006804116da200c4e68b89185200bc303868f020a1ebc01c8ad315fa2c9ca7a840f06462ec483c8e051c0500e60728803139a30a44e7892f18a225a463c8105000e0e742a185c90eb645b46f282b329ea37b401c804598de2a1c5ce823f09d613942b190db014e353201cc803139e31446f689cd185253d48b68de50566150c2e489690eb624bc003839d08224ab483c8070805f0054003800d000a15043838621038a07bc3f59439286a01b200ac00d0c0e496c0028015001a0104303802f15a61bac3d78b26805f001400a800d0082160456b86eb0f5e2d02016cad70dd62d0200ac005001a181c00380150126076c0208b6d0e0e200c80a8dff139e2734159874b12d2314461481e90a8616043ad93ff06ce53d4207861b150e20f497d87831f9206e200ac00503b6010419080150ec219f407d807f1e12031c06c8c8f28e900560028321002a19fc34084f7029e458a00ac0050e0e50e4a1a913100da051c0718d5b12dd00360068039035e05ac00a80d102c641f44e68c29139e066c11b8105005a09b40bd8c6f008a53d43d7819f27de19a47018899002600ba022c0d102c641f44e68c29107e183c41e87830a8227545e181c50f5e00140bd8163000e0c840cf82571c0603ec758807f09b603c4838402d801a00b401cc00501ce00340b5801501a2058c83e89cd185227545e1819b046e001c01c826d107a20fc3c1860f017a48449a48257098a3c343f584ee8073001c01c800d02d60054068816320fa2734614819b033a09b46224025800a178c8a0400d808a0054003839d001a2db402f802514762d4c330870b165e273c4ea85430b9231444978bc3217e37fc6f681dd0eae02bc5ad87331106251c33488c7229224ec2248080804b1ebc5b6810523960a6c02b89cf13aa273408a8c8b11162f0c6148b89025a332c38c802515b22d2c581920729ea0c8c83c840f218e38148ab402596da4054159810529ea0f940578c7b11224ab456d8a4b004a3f5c41e405f800a0054006804501ce017c00280e7002a2db40228541000e0c8437d81072816019c8c585f52366297407787db0fc2084409692250cb21944075814920e6100c0d94067a282001202fc00516da001c190829b139e31442b585bd231617e42fa808b07d60a341e0942b00c20f1c9419353003a135202bd1cb0b92173450d8ad3164a037c5938011916238bc0bf400d800e00e4022801516da003451d8b530cc22b8c3858b2f161a273c4ea8c8b18a22f0c6f687af0c422d6c399822f0cd22a7423f82471e8e15dc28b887b01e2102c701400d800e00e43d7800516da001c19091cb0536273c6458c51001a207404583cb00fe187c0089472801b001419085bd00ae01fc0064057a4fa04b493781391de5011600a8007008a2d4c38589cf18a2496c02b8038808b005402280670f5e024c5b691cb0536045480a89cf13aa27341598c8b178630a466581e900be4a1c2c0861d16820f9463d40678f5e2db4003829b139e314402bc00501ce15ac5b785bd08ea022c89882a114ba019c0bb90230441011600a800700720bb48e58b6d0536273c6458ccb13b222344e68b89185227545e193ff081e333c8af8c6f008a03542c08dc5167e46ac5a0915703322252022d1cb0536273c6458ccb13aa2f0c6288ad3164a2c8c59388b100ae4e545264039800a039c8a0856d0bde17ac235806d14ba08440a78716802b00140038321008a177c01c816b071a012438a85411d7e194c00a9461096201b422881f907fa1404546900d02490116002808d00730014003832101fe0014234925b000a11a4124803900fa16045118b3f012a023a00ac19b002a194c136819f08fe01e2011c005064200c403f811f001b008c00684cb008903fe2ef802081f7001403f829520461a2c898876509f903562c082ed00fa288c59f808f80ee2d0201cc00508d2092450d8b2515fa0dc403b8095164d00a601c82f6800f001c1db800716da00140148351000e023c03e4029800e2db4002800700520354234807c81ef03fc07d40298052001a00ac0050dfa3afc00a8eb101ed03ce76b80048053401c125800701e62db41db811d0052023e1db8b6d0043)) (q (ReplayFast.packedGroup 6 0x15c40189cd18521614022c00d15862b146928ab68077153c4e78c510d1e003400380b3007237941e5815701da0f0c2c28403008a015a01cc7610cfa28640a6807f002a00e401d83790b7613d4073403d807a200c4e68c29001e0034003807700aa0164025839b00fa23b4023407d80d601f40714077965e4df497f405980b2003a02ac0710e12059c1c58cad01aa03ba01ec80313aa2f0c006800f029a012c33e8761000e0e6c7c28b27165e1c1c0858f09026e039c01a806c802b032405380b300fe082c064400f801e00340de806f002a02f401e4015801e0054006800700aa1fec477827a80ab003c0cd825b031a05ea01ec00f0021005600380b31752003c028800d037a067c1c48803139a30a400a8163001a06f41c4819b02d605ec1368ccf045e380c307937b1a05005600880070062462c028819b04da046441e8eb10f060ec400b4011801a09ea007c011001a02dc00a812d002200341db800f1bfd0056003801101662ea2008c011024e0054006800700a204b478e8115007a2f8c049403d802201440968015001a001c78e829b139e314440d83cb1916049c93780b301d607dc04286a1123a30fc0694011802200f402a401180aa0044937812d002a003478e80c701ad0156008812d002a015400682f7028a16f478e811480af00349d34055802249bc0968015001a3c74086800d018e1912008c01100aa00f600a800d1e3a015c80a811505660a6c4e78c8b1996273461489d517860f9402e8073007a4e9a039c00d0481017600690a280af015c9524055800e01fc02a80c9014e0a340834055801a004417b4043801a0bda01ed4f518f5004600380150166004408c8eb1048a00f42de856b002e1a2c388829514320254a154011800e006400a800d1e3a0a6c4e78c8b199600f42e185cd16822cfc56b8011169100f600a800d07363c7400380b3022a40543a583cb02b24cb4a1593e701d50066059805500fe039c30f810700760a3401e4015802a0064011c00d0051006600a8249001a0edc95889cf1916332c00c800d0b0a2b2c5608077158500660068abb165e2c940398b26802b008c124804300a2003400383b70166378c33387fb024e4ac46ff89cf139a16f42e185cd0b9e322c62889a71712006440d88ef1996017459f8b4307c61a843c380148087008c006804324de023406b83b7018d035e937800d16a62d3494080d702a9031e6ff88030b7a273c1698566811b49bc011854f0492003495883b7139e27346ff8c8b1852332c0468b4b0faa056c5a6408d98a2206c0b68c8b0d4204f473580f9110615340ea893a8087008c124800d000e010c95883b7139e27346ff8c8b18a230a42e685cf103602345a58b5320f253d49f78296811b37fc2e785cd0b7a41d40724023825a01440114073871201da011c02300d300341db40239006273c6458ccb139a30a409680070062008c3a58069160a2d6c2078d73107a2d043c1918b07620ee40a44069800e04b440189d5178600c43a58249001a02cc0468b53159619a4063806901fa40541e5858700e62d2207ec0690b86075c5a440c7801a2b2c03680d524222eea046c9d9111a2734614812d0e3201dc581840f1ae6457c6008b3f173a04649df4073a42202a40638007016602340ae87eb03e20a54041846f0992090c6ae845c804704b4003800d0166008c018805500fe039c03683c301aa17bc0e54043816600c402a807f01ce01b430f8172805f1a5c451401590f603e42058b90801b001c0068be30029009e0a380ee802b009c0ce800701660054006816500e5009e003800d17c600540898007002a00340598165005e009c02f858100590016021800481cb039407e4085810a00120b3c17500090596173800482bb07ac00241598a1200120abc25f0009053e1518004812f025c002414d998600120a5c469000905261558004828f33740024143994e00120a0c4e3000900d601a8004827f177c002413985a2001209bc32b000904c67428004824b1c040024123a592001206ec0dd0009020e0418004823b443c0024119a692001208bd34d000902de05b8004820f51cc00240ffa69e001207dd00d000903e6072872081e346cc002403180620012077ca5d000903ae211800481d32dbc00240e7a2620012071d1330009037e07288c881b3372c00240d581d20012068c0e70009031e1a480048177039410340b5869e0012059c3210009029e1f58004813b0fb40024095868e0012046c345000901f610e800480f30854002407184360012027c20d000901061c68004804f00140068127000e005419082e7012600bc5b68dff202a1d2c1e58005000e0c8400a802f001a01441b0812705ce0a2c6c4882b0ff61c1c02781a5022e356c2254015800e00345f18015033a04740b580270f5e067a013c6e71006273c6458073000a001c19080e7013e15ac2b6816308be13fca3b902a802b1ebc0068051025a049c00a800501ce001c190809f0ad62db42de8114802b04b401380b513c900363d78005000e0c84006802f002a058c0cf86eb0082066c2a0809d13aa2f0c12b8761011d010600a80bb001900e600281db064219f403f8a19018e07c41bc873d0b7500be002838d04362e640594015800a0034003839d0082181c5b680150a8200bc038803914762b8c5978b0d16b608bc2a185c90dd6) (ReplayFast.packedGroup 6 0x25ac46e8c51125e004c4468317009a37b482a890b0056220c2b188c7021e04ec03a81a6802f462c08c85671d6201b42798a8d002d0066003802d0023001c006800f0042065408086cd03260e040df8023072222c471783850022170c30982bb093a1d246b9907f0fce27c44fb83e5125e221c26f85a0802300340038021032a008c1c8838502021b340c98e2f11621ba41c0801b073a0064003800d001e064c08086690d9a0bac00080090022104c64d861919b605b406585d701b50046003800d0d9a002400082eb032604043348025011600444f289e70c2e264c4d588bf19261ca449e9034804b003400785d90bae226c43d88fd117e185c0654023800e00340078021032a0e040df81010d9a092401185c30c260aec1db849d1ae635fc83f89f713f21d643ab83e5110e223443d8eff087a24144ad87d08047001c1248021032a0e040df801b0326040433483b7093a008c00cc01900b5008e003800d001e1b340c982eb00020024a0b8a0d19b605b41f189f113f2175c44d89a7111a242c395843d059e069a010c0070036064c08086cd0046190c01083910dd238bc012824d00660aec1178ce30f0600243c780070cd2041401b861d1146253c2c64037801a1724667904113e627c43a58d870f720ec436787eb014100ce0038023005b006c0c981010cd21b3424e8014804b001c1c880b302021b340c9802501a2019c90885f50576029c07880ef19c64f9c3c18009197607c43a2928301550086011801b016604fc0104015800e00340c98621002a0bac0008009141a00cc4f84023801a001c00d80b302021b341c080230b86184c008805b01a2019c074809f09fe039c150938901dd008e003801b02021b340c98023072200dc02d802c806f001c1c88193003200b615d800919c5008e003800d0702006c05986cd093a027c126805b0ba600040048cda8037001c0068023072200b40ca838502021b340c98e2f0036190c36c840907a20aec0e88153123e362c6288929126e27cc4788e630146165c557402d800e008c00d86430db204043668105001a001c0c983911c5e10241e882bb06da0744671891f1b161e3c49489370eea398a011c007005a1b6400e8193020209240118195006e006c0038541028a1c542de811f04d61d9c1838d5e806f00340078007049a1b3436c840907a219a43d885c90a86379418e831b04d63c1c4f289eb0f1e1e4430e896b111a019445188bf09c2238c05784630182158c05d8111055100b6003800d0046093400d86d907a2064c080866907fe1ec431085410e2a194c02484b108a20ff467d85b28047001c01686d9003a006c01187190326046475883b7006d00ee0dd907e806f001c007800d07fe0aec36686d908120f442a0871503ae0a7c18387db0f0609ac9358d8f13e208c44948673014900b600386d9003a006c086802381a204fc0339211023a15b45ea81428037001c007800d0db20074366840907a2064c08086690702016c00d83910dd222c47178023032a094495c81bf070a24dc49a907f132631447358a4c8047001c36c8007001a0e4403381d10b7a4e3200ec007001a1b3400080091fa5006e00386cd070204040a58007001a003c0ca86d908120aec1ff83b71b7e46749888937126613b43ac85d91b1630a443d8e1903b10046003800d0d9a0bac0048dba801f001c194400d839a001e003800d016e003c0068007073604943d0400f801e00f4003400f800e15c4003800d016e001c05e8007001e1b9400681d302060c1c0084007801e001c0cf86eb0046058a003c023008a008c007800d000e00ec78e812700361b94059801d0eee055c01680370796170c62a4023800e00ec00d8055004500ee00d800f001a001c01d81bd033e1bac0b1805500dd00ee01d8043008b003c02f800d00a601ca021c05900360534038803b001e1b9400380b3009602d409c80c508be018402185430ac6015c2c2896718520112021c0610036010c0a6803b001e1b945978bfb26fa336c3a5813300b9018600d8007016601c402580b50086003c37285bd00ba1a0409984b52a46057a02ec01b00e2003c372804b027211b42a08007016602d40a680dd26be32b405f9199060e32343db8c0c80b3006c01d8043000e0534038800f0dca00340598541009602d4076861f01b20164941811f0f6e058202cc00d0289012e00786e5000e029c04e80be808700ec02140478cfe3c2201dc01b0252003a00ec0d5026232b408b401b8036003c02e86e700e5006e00791cb0dca003400380b300360074434854118fe38dc073862f2096198c21293e10785006e00791cb0dca001c00e8541023245640eb80a900d603bc04180070512029c00680b3184250ac030891d012e006c3f580ce803b003c00685648023003c372800701660e4c00880e700da05dc536861f01b211ac21781ad01e5004623a853d0ada4564041400f801a00440de806f000e00ec0078055003a039c053800f11da03da008c00d002200a401d8007001e015400e800d076e011a00ec007001e0044006839b00fa049c059815701d6035403c801d010a175405c401d824e02cc1e083c3053202e4044801c808f003c00383cb01ce405423d920880770144008c00d007606f4037800f0eee004401dc069007500f600680fe8077003400780ff007a153c401800f0076))) (q (q (ReplayFast.packedGroup 5 0x170c40c89e713561e1c4f28d8713260404008839106da1ba4710822f1f76324c0fb81fb259e117c075844301d20f2c0ca800b037e152c83f840d09c10046003800d0006049c02882eb00020e0400480b3013e0edc15d85c3103227946c5819300161f9c70c85490a9606543fd89e713560404659871528520044307859b00c6217a008c00d001e001c6599429037e02cc6f18001024e064c17585c31032279c4d5878713d2221c4ef8eff0a5e456434681cf03e621e427083c9081603d409788a4801700340038381024e00240c985c31032279c4d5878713ca19c446e800d000e06543fd80b30576049c2e1881913ce26ac65994290022183c6ef885f123a1e0c00583c88023003400785c3103227a44438f8d1dfe12dc25f8bfd01310026003800d001e0aec0c985c31032279c4d5878713be244449386710db20ffc28583d1080a422c1d1813504f209fc13e803e8007001c0068011001209342e486cd0256000c0098761029a19f400a87070a8250e40238137011e039c036839b00690056003800d02a20026006800700061b34008801500020024a128777070100567c280028023003400380030d9a064c009803905d6000400486710022093424e8cdb002a0382008c0070d9a000c009803900120bac02a839103520aec4f98d870021004e00386d9003a003400386cd0db210241e88003032619f43b0814d07220aec1b683ff03a208bc6c7891f0f0624a406140118242046a005c2770e55000e003800d001e006c1ce8193020219a43668021032a006400183910dd222c47178385002209342a185c9015a004c005840f045e008c43d8867117e306407a92348017003c00686690dd2150c2e48013015a0e1471788b1002e008c43d8867112e22fc460894d183218744f989f111ba31444979055010202c406f800b1a66130a00bc00f001a22c4334841313b622fc45189e513d621ec4a48d8711ba0f940dd80cd02de02c411280de802741e43c789f313e2361c49781e30d95004600381010d9a064c00183910022008400d80b302320aec671878300123c3400b814101061a242624003800e003400780190022008400d8193020219a436680030576127400982eb000200245068cdb14aa27cc4f885cf0b2a2374628918306320c7c35d40138062005a001c007001a09240ca839d020219a4366824d0a86172415d83b7093a004c30e861b0006107c3c8823319b620f434c89f312d6362c0844003801a003c2e480230a86228c03d88bf121602bc278916d000627944f5846312d622342b1810f034d008e00683e50075004e006800f0b92150c667904113e627c44fc87590eae) (ReplayFast.packedGroup 3 0x1fec00581270702170c0288001029e065415d800f0db2048c098902e801f00349c7881e8017001c006800f00220aec00180510002064c080838100160934093854305d6170c40c89e713561e1c4f28d871326277c0098615002a0e443748e211f7600bc6494015800e000c028800103260e04005824d0e2a049c17582bb0026183c004882b0ff6010402484ef003e013c660827501f61f1c5de8f2280270034007867109e20c6418b85430b8620644f389ab0f0e27a444389df122227946c38f8d0b8e12fc43c8947085a120c3c482330da500460018029001700340038003024e014417580010702002405982bb0326)) (q (ReplayFast.packedGroup 2 0x954006800700060aec0048001024e06541c0836f0db202cc0028571028100260048007001a1b34000838105760a946bf809a801302f400040038f5e0006001829d0006003c01480070006049c02882eb00020e040078009057609343fd800b0326004c383860f09de1a0403c9439004d003e003800d0006) (ReplayFast.packedGroup 0 0xc04380008007000491c80010012000c00f8687023a0242001c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455912 : (runProg 6 (evenMask 217) (s2455912,get4 s2455912 0) p2455912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h91 h96 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455912 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u44 Z3072 44),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3900,Z858,Z858⟩,(R Z1533 u96 96),Z2374⟩,⟨⟨(R u71 Z303 71),Z3325,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1758,(R u121 Z2523 121)⟩,⟨⟨(R u107 Z513 107),Z3534,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1186 u56 56),(R Z4069 u91 91),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R u70 Z677 70),Z3752,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u44 Z2235 44),Z2804⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3183 u58 58) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1553,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1837 100),(R Z2563 u58 58)⟩,⟨⟨Z567,Z3575,Z567,Z567⟩,⟨(R u121 Z1249 121),Z4114,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2706⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,(R Z2297 u61 61),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3942,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,Z2432⟩,⟨⟨(R u65 Z411 65),Z3441,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4025,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2595⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,⟨Z1306,Z4141,Z1306,Z1306⟩,(R u120 (R u100 Z2054 100) 120),(R Z2747 u125 125)⟩,⟨⟨Z761,Z3833,Z761,Z761⟩,(R Z1476 u125 125),Z2331,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3292 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z3964,Z980,Z980⟩,Z1699,Z2485⟩,⟨⟨Z457,Z3489,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),Z2645⟩,⟨⟨(R u6 Z642 6),Z3697,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4161,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2135,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1494 32),Z2355,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3904,Z868,Z868⟩,(R u32 Z1538 32),Z2379⟩,⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,(R Z3986 u91 91),Z1035,Z1035⟩,(R u100 Z1775 100),(R u121 Z2531 121)⟩,⟨⟨(R u44 Z531 44),Z3548,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1210 u96 96),(R Z4074 u91 91),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1962 7),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z688 7),Z3759,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1394 32),(R u44 (R (R Z2245 u36 36) u43 43) 44),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3200,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3926,Z900,Z900⟩,(R (R Z1582 u91 91) u96 96),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1847 100) u108 108),Z2570⟩,⟨⟨(R Z577 u108 108),Z3591,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1261 121),Z4118,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R Z2302 u61 61),Z2843⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3245,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z3946,Z951,Z951⟩,(R u1 Z1653 1),(R u44 Z2442 44)⟩,⟨⟨Z431,Z3458,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4030,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,Z2613⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨(R Z1317 u122 122),Z4146,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨(R Z789 u96 96),Z3841,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1480 u125 125),Z2335,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3298 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3968,Z991,Z991⟩,(R u100 Z1720 100),(R u57 Z2490 57)⟩,⟨⟨Z466,Z3501,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R (R Z2165 u105 105) u108 108),Z2784⟩,⟨⟨(R u65 Z826 65),Z3878,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2359,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3102 u108 108) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3908,Z876,Z876⟩,(R u32 Z1543 32),Z2384⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1784,Z2542⟩,⟨⟨(R u44 Z543 44),Z3557,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),Z4081,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2278,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3930,Z913,Z913⟩,(R Z1586 u91 91),Z2418⟩,⟨⟨(R u1 Z385 1),Z3413,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u100 Z1851 100) u108 108),Z2583⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,Z2013,Z2729⟩,⟨⟨(R u71 Z732 71),Z3811,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2317,Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3255,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,(R Z3950 u91 91),Z962,Z962⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R Z2619 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u44 Z2118 44),Z2760⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2340,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3307 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3974,Z1001,Z1001⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z661 70),Z3729,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1382 32),(R u107 Z2214 107),Z2788⟩,⟨⟨(R u65 Z835 65),Z3882,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2363,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3912,Z884,Z884⟩,Z1547,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1828 100),Z2553⟩,⟨⟨Z559,Z3568,Z559,Z559⟩,⟨(R u57 Z1232 57),Z4085,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u7 Z704 7),Z3784,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1424 u91 91) u96 96),Z2285,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3936,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),Z2422⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,(R Z2591 u122 122)⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u120 Z2045 120),Z2738⟩,⟨⟨(R u32 Z749 32),Z3823,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1466,(R (R Z2327 u105 105) u125 125),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3259 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3958,Z975,Z975⟩,(R u65 Z1682 65),Z2477⟩,⟨⟨Z450,Z3477,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4041,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),Z2641⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4156,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2126,Z2771⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2345,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3978,Z1013,Z1013⟩,(R u100 Z1733 100),(R u57 Z2506 57)⟩,⟨⟨(R Z499 u43 43),Z3521,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨Z1163,Z4062,Z1163,Z1163⟩,(R u70 Z1944 70),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1386 32),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R u120 Z2793 120)⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,(R Z1528 u96 96),Z2368,(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3901,Z860,Z860⟩,Z1534,Z2376⟩,⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1768 u36 36) u43 43),(R u121 Z2525 121)⟩,⟨⟨(R Z521 u91 91),Z3545,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1193 120),(R Z4070 u91 91),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1951 70),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u44 Z2236 44),Z2806⟩⟩,⟨⟨⟨Z35,(R (R Z3184 u58 58) u64 64),Z35,Z35⟩,⟨Z895,Z3923,Z895,Z895⟩,Z1575,Z2410⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1838 100),(R Z2565 u58 58)⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4115,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2707⟩,⟨⟨(R u71 Z720 71),Z3793,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R Z2299 u61 61),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3943,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨(R Z417 u105 105),Z3443,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z4026,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),Z2598⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R u57 Z2070 57),(R Z2748 u125 125)⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,(R Z1477 u125 125),Z2332,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3293,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3965,Z982,Z982⟩,Z1701,(R Z2486 u108 108)⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),Z2646⟩,⟨⟨(R u6 Z644 6),Z3701,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R Z2142 u58 58),(R u120 Z2781 120)⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,(R u32 Z1496 32),Z2356,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3099 u108 108) u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3905,Z872,Z872⟩,(R u32 Z1539 32),Z2380⟩,⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,(R u107 (R u100 Z1777 100) 107),(R u121 Z2532 121)⟩,⟨⟨(R u44 Z534 44),Z3550,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,(R Z4075 u91 91),Z1216,Z1216⟩,(R u7 Z1967 7),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z691 7),Z3762,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u44 (R (R Z2247 u36 36) u43 43) 44),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3204,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3927,Z902,Z902⟩,(R (R Z1583 u91 91) u96 96),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z377 1),Z3408,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1848 100),Z2573⟩,⟨⟨(R Z578 u108 108),Z3593,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1263 u91 91),Z4120,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),Z2304,Z2844⟩⟩,⟨⟨⟨Z188,Z3246,Z188,Z188⟩,⟨Z952,Z3947,Z952,Z952⟩,(R u1 Z1655 1),(R u44 Z2448 44)⟩,⟨⟨Z433,Z3460,Z433,Z433⟩,⟨Z1105,Z4031,Z1105,Z1105⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨Z619,Z3651,Z619,Z619⟩,⟨(R Z1318 u122 122),Z4147,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2083 57),Z2753⟩,⟨⟨(R Z790 u96 96),Z3854,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1481,Z2336,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3301 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3969,Z992,Z992⟩,(R u100 Z1721 100),(R u57 Z2493 57)⟩,⟨⟨Z468,Z3505,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2785⟩,⟨⟨(R u65 Z828 65),Z3879,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2360,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3104 u108 108) u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z3909 u91 91),Z878,Z878⟩,(R u32 Z1544 32),Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3997,Z1045,Z1045⟩,(R u107 Z1786 107),Z2545⟩,⟨⟨Z548,Z3563,Z548,Z548⟩,⟨(R u57 Z1226 57),Z4082,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z700 7),Z3778,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2280,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3933,Z916,Z916⟩,(R u32 Z1589 32),(R u107 Z2419 107)⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2586⟩,⟨⟨Z586,Z3614,Z586,Z586⟩,⟨(R Z1291 u58 58),Z4133,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z2034 u36 36) u56 56),Z2730⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,Z1460,(R (R Z2323 u105 105) u125 125),Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3256,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3951,Z964,Z964⟩,(R u65 Z1673 65),Z2465⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R Z2620 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3668,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4152,Z1333,Z1333⟩,(R u44 Z2119 44),Z2761⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2341,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3313 u96 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3975,Z1002,Z1002⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨Z477,Z3515,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u70 Z664 70),Z3732,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u107 Z2216 107),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z837 65),Z3883,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2365,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3917,Z886,Z886⟩,Z1549,Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4001,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1829 100),Z2554⟩,⟨⟨Z561,Z3570,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4087,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),Z2701⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1426 u91 91) u96 96),Z2287,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3937,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2424⟩,⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1864,(R Z2592 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z2048 100),Z2739⟩,⟨⟨(R u32 Z751 32),Z3824,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1468,(R (R Z2328 u105 105) u125 125),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3260 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3961,Z976,Z976⟩,(R u65 Z1685 65),(R Z2482 u108 108)⟩,⟨⟨Z451,Z3483,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4042,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1904 u69 69),Z2642⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4157,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2128 44),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2346,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z3979,Z1017,Z1017⟩,Z1736,(R u121 Z2516 121)⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,⟨Z1164,(R Z4063 u91 91),Z1164,Z1164⟩,(R u70 Z1946 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1387 32),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u120 Z2794 120)⟩,⟨⟨Z849,Z3895,Z849,Z849⟩,(R Z1529 u96 96),Z2369,(R u121 (R u107 Z3037 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3083,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3902,Z863,Z863⟩,(R u32 Z1535 32),Z2377⟩,⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,(R (R Z1771 u36 36) u43 43),(R u121 Z2528 121)⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨(R u120 Z1196 120),(R Z4071 u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1952,(R u120 Z2684 120)⟩,⟨⟨Z682,Z3757,Z682,Z682⟩,(R u32 Z1392 32),(R u44 Z2239 44),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3198,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3924,Z896,Z896⟩,Z1576,Z2411⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4006,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨(R Z575 u108 108),Z3579,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1252 121),Z4116,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2710⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R Z2300 u61 61),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z141,Z3243,Z141,Z141⟩,⟨(R Z949 u91 91),Z3944,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),(R u44 Z2436 44)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2601⟩,⟨⟨Z613,Z3635,Z613,Z613⟩,⟨Z1309,Z4144,Z1309,Z1309⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨Z778,Z3837,Z778,Z778⟩,(R Z1478 u125 125),Z2333,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3295 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3966,Z985,Z985⟩,Z1710,(R Z2487 u108 108)⟩,⟨⟨Z460,Z3495,Z460,Z460⟩,⟨(R u71 Z1142 71),(R Z4048 u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨(R u6 Z647 6),Z3703,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1376 32),Z4166,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2161,(R u120 Z2782 120)⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1497 32),Z2357,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3100 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3906,Z873,Z873⟩,(R u32 Z1540 32),Z2381⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,(R u100 Z1778 100),Z2537⟩,⟨⟨Z538,Z3553,Z538,Z538⟩,⟨(R u57 Z1220 57),(R Z4076 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),Z2688⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R u44 (R (R Z2248 u36 36) u43 43) 44),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3928,Z905,Z905⟩,(R Z1584 u96 96),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z379 1),Z3410,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R u100 Z1849 100) u108 108),Z2577⟩,⟨⟨(R Z579 u108 108),Z3594,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1269,Z4121,Z1269,Z1269⟩,Z2005,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3809,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,Z2306,Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3247,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3948,Z953,Z953⟩,(R u1 Z1659 1),(R Z2459 u64 64)⟩,⟨⟨Z434,Z3465,Z434,Z434⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2086 u43 43),Z2758⟩,⟨⟨(R Z791 u96 96),Z3858,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1482 32),Z2337,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3302,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3970,Z999,Z999⟩,(R u100 Z1722 100),(R u57 Z2496 57)⟩,⟨⟨Z469,Z3509,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),Z2662⟩,⟨⟨(R u6 Z653 6),Z3725,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1380 32),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2786⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2361,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,(R Z3910 u91 91),Z880,Z880⟩,Z1545,Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,(R u107 Z1789 107),Z2548⟩,⟨⟨Z554,Z3564,Z554,Z554⟩,⟨(R u57 Z1229 57),Z4083,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z701 7),Z3780,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1422 u91 91) u96 96),Z2281,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3934,Z919,Z919⟩,(R u32 Z1601 32),(R u107 Z2420 107)⟩,⟨⟨Z391,Z3417,Z391,Z391⟩,⟨Z1079,Z4016,Z1079,Z1079⟩,Z1854,(R Z2588 u122 122)⟩,⟨⟨Z590,Z3615,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4134,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u120 Z2040 120),Z2732⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,Z1462,(R (R Z2325 u105 105) u125 125),Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3257,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3952,Z972,Z972⟩,(R u65 Z1676 65),Z2469⟩,⟨⟨Z443,Z3471,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2632⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1336,Z4153,Z1336,Z1336⟩,(R u44 Z2121 44),Z2762⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,Z2342,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3976,Z1003,Z1003⟩,(R u100 Z1730 100),(R u57 Z2503 57)⟩,⟨⟨Z480,Z3517,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4060,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R (R u107 (R Z2217 u105 105) 107) u108 108),(R u120 Z2791 120)⟩,⟨⟨Z840,Z3884,Z840,Z840⟩,Z1525,Z2366,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3918,Z889,Z889⟩,Z1550,Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4002,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1832 100),Z2560⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4088,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2703⟩,⟨⟨Z709,Z3787,Z709,Z709⟩,Z1428,Z2289,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3938,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),(R u107 Z2425 107)⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4023,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3625,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4139,Z1296,Z1296⟩,(R u120 (R u100 Z2049 100) 120),Z2742⟩,⟨⟨(R u32 Z755 32),Z3825,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1471,Z2329,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3261 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3962,Z977,Z977⟩,(R Z1687 u105 105),(R Z2483 u108 108)⟩,⟨⟨Z453,Z3486,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4043,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2643⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4159,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u44 Z2130 44),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1492 32),Z2348,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1744,(R u121 Z2519 121)⟩,⟨⟨(R u107 Z504 107),Z3524,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u32 Z1168 32),(R Z4066 u91 91),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1947 70),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z674 70),Z3746,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1388 32),(R (R u107 Z2221 107) u108 108),Z2796⟩,⟨⟨Z854,Z3897,Z854,Z854⟩,(R Z1530 u96 96),Z2371,(R u121 (R u107 Z3039 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3085,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3903,Z866,Z866⟩,(R u32 Z1537 32),Z2378⟩,⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z3985 u91 91),Z1034,Z1034⟩,(R u107 (R u100 Z1774 100) 107),(R u121 Z2529 121)⟩,⟨⟨Z528,Z3547,Z528,Z528⟩,⟨(R u120 Z1202 120),(R Z4072 u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1958,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z686,Z3758,Z686,Z686⟩,(R u32 Z1393 32),(R u44 Z2242 44),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3199,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3925,Z898,Z898⟩,(R (R Z1581 u91 91) u96 96),Z2412⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4009,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u100 Z1846 100) u108 108),(R Z2567 u58 58)⟩,⟨⟨(R Z576 u108 108),Z3589,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1260 121),Z4117,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),Z2713⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),(R Z2301 u61 61),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3244,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z950 u91 91),Z3945,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1649 1),Z2439⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4029,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2607⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,⟨Z1312,Z4145,Z1312,Z1312⟩,(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R Z786 u96 96),Z3840,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1479 u125 125),Z2334,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3967,Z989,Z989⟩,(R Z1715 u36 36),Z2488⟩,⟨⟨Z463,Z3498,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4167,Z1377,Z1377⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2358,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3101 u108 108) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3907,Z875,Z875⟩,(R u32 Z1541 32),Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3993,Z1041,Z1041⟩,(R u107 (R u100 Z1780 100) 107),Z2541⟩,⟨⟨(R u44 Z540 44),Z3555,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z695 7),Z3775,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2276,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3929,Z907,Z907⟩,(R (R Z1585 u91 91) u96 96),Z2416⟩,⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R u100 Z1850 100) u108 108),Z2579⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨Z1274,Z4122,Z1274,Z1274⟩,Z2011,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3810,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2311,Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3254,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,(R Z3949 u91 91),Z958,Z958⟩,Z1661,Z2463⟩,⟨⟨Z437,Z3467,Z437,Z437⟩,⟨(R u7 Z1113 7),(R Z4033 u91 91),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R Z2618 u59 59)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2117,Z2759⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,(R u32 Z1484 32),Z2339,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3304 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3973,Z1000,Z1000⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨Z472,Z3510,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1926,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z656,Z3727,Z656,Z656⟩,(R u32 Z1381 32),(R (R Z2168 u105 105) u122 122),Z2787⟩,⟨⟨(R u65 Z832 65),Z3881,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2362,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3911,Z882,Z882⟩,Z1546,Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1826 100),Z2551⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,⟨(R u57 Z1231 57),Z4084,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z703 7),Z3783,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1423 u91 91) u96 96),Z2283,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3935,Z921,Z921⟩,(R (R u32 Z1609 32) u64 64),(R u107 Z2421 107)⟩,⟨⟨(R u65 Z396 65),Z3418,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z4017 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,(R Z2589 u122 122)⟩,⟨⟨Z596,Z3616,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4135,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u120 (R u100 Z2043 100) 120),Z2733⟩,⟨⟨(R u32 Z745 32),Z3820,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1465,(R Z2326 u125 125),Z2858⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3258 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3957,Z973,Z973⟩,(R u65 Z1679 65),Z2471⟩,⟨⟨Z448,Z3472,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2638⟩,⟨⟨(R Z631 u69 69),Z3677,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1343,Z4155,Z1343,Z1343⟩,Z2124,Z2770⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2343,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,(R u100 Z1731 100),(R u57 Z2505 57)⟩,⟨⟨(R Z496 u43 43),Z3519,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4061,Z1158,Z1158⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u120 Z2792 120)⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,Z1526,Z2367,(R u121 (R u107 Z3028 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3182 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1552,(R Z2404 u43 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,(R u100 Z1835 100),(R Z2562 u58 58)⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨Z1237,Z4089,Z1237,Z1237⟩,(R u71 Z1994 71),Z2704⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2294,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3940,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R u107 Z2427 107)⟩,⟨⟨(R u65 Z408 65),Z3437,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,Z2594⟩,⟨⟨Z609,Z3629,Z609,Z609⟩,⟨Z1297,Z4140,Z1297,Z1297⟩,(R u120 Z2051 120),Z2745⟩,⟨⟨(R u32 Z758 32),Z3830,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1475,Z2330,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3263 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3963,Z978,Z978⟩,Z1693,(R Z2484 u108 108)⟩,⟨⟨Z454,Z3488,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),Z2644⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),Z4160,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u44 Z2132 44),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1493 32),Z2351,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3323,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,Z1746,(R u121 Z2522 121)⟩,⟨⟨(R u107 Z507 107),Z3525,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u32 Z1174 32),(R Z4068 u91 91),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1949 70),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z676 70),Z3749,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u107 (R Z2222 u105 105) 107),Z2797⟩,⟨⟨Z856,Z3898,Z856,Z856⟩,(R Z1531 u96 96),Z2372,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455912 ok2455912)
