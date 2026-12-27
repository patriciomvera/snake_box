import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2453779 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 123159664394326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200686117039) (lf 120960977551514)) (node (node (lf 253959) (lf 1105925) (lf 253959) (lf 253959)) (lf 102816082665643) (lf 1026932878448541828) (lf 9371950412022486253726)) (node (node (lf 118208171532435) (lf 15301927012) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 5167996997) (lf 66527500509225)) (node (node (lf 14832345237) (lf 119858042454056) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 47834326425623) (lf 2072757))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 128657893703776) (lf 30239724216359) (lf 30239724216359)) (lf 35738222010401) (lf 8389369885)) (node (node (lf 270353) (lf 12483338298) (lf 270353) (lf 270353)) (lf 401453) (lf 127007486189767) (lf 123709890896033)) (node (node (lf 88520954929289) (lf 1474705) (lf 88520954929289) (lf 88520954929289)) (lf 101717107859607) (lf 5436465227) (lf 7181459531)) (node (node (lf 12819112095) (lf 15436513382) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 5973401673) (lf 8523595838))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 10403094675) (lf 15704563818) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 3837319128084159954952) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 15302008932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 53331750412361) (lf 1925327)) (node (node (lf 53330676293661) (lf 139650191573046) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 53332287234073) (lf 141303956119745))) (node (node (node (lf 630813) (lf 3244369) (lf 630813) (lf 630813)) (lf 97318121824421) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 1474695) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 1663051) (lf 57181517430822)) (node (node (lf 6241361947) (lf 109961363914776) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 6107619411) (lf 1908945)) (node (node (lf 8265006124671490523280) (lf 125357211287616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956063) (lf 1117015867454455960) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 136353804124246) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 68725987057755)) (node (node (lf 1302673) (lf 1187845) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 56629748359235) (lf 436900847076180048)) (node (node (lf 7895918115861830975622) (lf 15704580202) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 663629) (lf 15638257865)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 423386749323591702) (lf 16712016089))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 292768064666468384) (lf 123709890977949)) (node (node (lf 1319057) (lf 13422862408) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 88520954912905) (lf 12483436602) (lf 88520954912905) (lf 88520954912905)) (lf 101167352037526) (lf 6375989323) (lf 15772237994)) (node (node (lf 14966579355) (lf 17047126142) (lf 14966579355) (lf 14966579355)) (lf 11658630518499585654812) (lf 66526963769431) (lf 17249067261))) (node (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 1597507) (lf 69825498701855)) (node (node (lf 1677893651) (lf 16912523388) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 128107668906183) (lf 7047258149)) (node (node (lf 120407060603027) (lf 15704662122) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 114912858317001) (lf 1892527)) (node (node (lf 87046201075363972919820304) (lf 119859250413626) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9298023808194401632412) (lf 136904298930391) (lf 3187075))) (node (node (node (lf 1417361) (lf 3277151) (lf 1417361) (lf 1417361)) (lf 128105521160357) (lf 6778560579) (lf 140202833862863)) (node (node (lf 47832446984211) (lf 12483354682) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 58829979607107) (lf 15503777959)) (node (node (lf 4093878293) (lf 125354526933016) (lf 4093878293) (lf 4093878293)) (lf 9150418326558640242840) (lf 6107586579) (lf 17248886993)) (node (node (lf 3422855203) (lf 138551351017536) (lf 3422855203) (lf 3422855203)) (lf 69823216705583) (lf 423388948615282762) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 6241869853)) (node (node (lf 1433735) (lf 10201636888) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 56630687883331) (lf 436899747296051232)) (node (node (lf 3246879176145877778452) (lf 16912539772) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 30239992635415) (lf 14027432139) (lf 16712016101)) (node (node (lf 4228112411) (lf 12215287862) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 122609976533143) (lf 8389369917))) (node (node (node (lf 1105927) (lf 3195187) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (lf 846773498580123812) (lf 8486466157489772093574) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 13422960712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 1712335) (lf 8389484621)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 66526426882073) (lf 17249067233))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 22542605918217) (lf 6644342851) (lf 69825364451407)) (node (node (lf 86321931657363) (lf 1187847) (lf 86321931657363) (lf 86321931657363)) (lf 1564847) (lf 128106595131529) (lf 15638241445)) (node (node (lf 120409073901723) (lf 16912621692) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 14027432137) (lf 15772475599)) (node (node (lf 106113677893785) (lf 128655343566906) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 136903762043033) (lf 3260675))) (node (node (node (lf 1679493) (lf 3178861) (lf 1679493) (lf 1679493)) (lf 8560118005452542083208) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 120410416455883) (lf 57731273498697)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 34638710399019) (lf 6241689621) (lf 811091)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (lf 96111964126363120197550110) (lf 423388398255423514) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 138553095848026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371806279240076607646) (lf 6510321693)) (node (node (lf 1695919) (lf 1474693) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 252231819058266134) (lf 14832771277) (lf 16712016073)) (node (node (lf 6375858207) (lf 14362771542) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 999917878962077846) (lf 140754468700348))) (node (node (node (lf 581639) (lf 3211577) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 1812127763) (lf 15301910628) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 3837319128084159971396) (lf 6913024067)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 14966972615) (lf 1639368545190641708)) (node (node (lf 53328528793625) (lf 126456051843126) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 8120901705) (lf 17249050817))) (node (node (node (lf 630801) (lf 3244363) (lf 630801) (lf 630801)) (lf 3837174995301750325284) (lf 3615931174303144902723) (lf 105784551419033653416149022)) (node (node (lf 810733704834072708) (lf 10201653272) (lf 810733704834072708) (lf 810733704834072708)) (lf 11215841098488869093392) (lf 8560226109437932765320) (lf 56631493189671)) (node (node (lf 981886983952629915) (lf 12080840728) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703145) (lf 712787) (lf 17114652879)) (node (node (lf 7084274890716363292816) (lf 109964048269376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356211759) (lf 136903761928345) (lf 3178761))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831894059) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 14630838362) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 129207314800843) (lf 57731273269289)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 50583038361620) (lf 2072825)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 122610245001371) (lf 3195157))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 125358687682646) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 647175) (lf 1089543) (lf 647175) (lf 647175)) (lf 129204361732267) (lf 1026932878649892996) (lf 1843297)) (node (node (lf 118209782145171) (lf 15435874311) (lf 118209782145171) (lf 118209782145171)) (lf 12685058197) (lf 630859) (lf 15638257893)) (node (node (lf 14832607389) (lf 123156577386536) (lf 14832607389) (lf 14832607389)) (lf 279256166205571098) (lf 52232641372183) (lf 1876149))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 35738221944865) (lf 105181121531399715726917660)) (node (node (lf 401425) (lf 12885426181) (lf 401425) (lf 401425)) (lf 368677) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 101715631349911) (lf 12214255633) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 5436465223) (lf 7181262891)) (node (node (lf 14966595743) (lf 15704948842) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 8120901719) (lf 8523595838))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 139654620758136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 69825498701911)) (node (node (lf 10403111059) (lf 16643981317) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 119310502125765) (lf 6778806341)) (node (node (lf 10404368998033204142098) (lf 15435874321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 53331750395977) (lf 1925295)) (node (node (lf 53330676293657) (lf 105565599039546) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 66526963769369) (lf 17248821441))) (node (node (node (lf 630829) (lf 3342673) (lf 630829) (lf 630829)) (lf 101716168335525) (lf 1613893) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 12214255623) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 58829979623499) (lf 56631426072614)) (node (node (lf 2214830101) (lf 117657945423896) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 5839151171) (lf 1908913)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (lf 34638576148527) (lf 1794139) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 53332555816989)) (node (node (lf 1433745) (lf 1089553) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 56630151028807) (lf 436900847076180000)) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 6241755205) (lf 15638257833)) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 396364601467912214) (lf 16711884985))) (node (node (node (lf 1220741) (lf 3211569) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 128658162139236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 292768064398032928) (lf 139103053766861)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 12885426193) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 6375989319) (lf 8389484645)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (lf 11658900736126696652828) (lf 53332287348761) (lf 141304359002337))) (node (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 4765294659) (lf 52232909938767)) (node (node (lf 1946329107) (lf 17046683653) (lf 1946329107) (lf 1946329107)) (lf 1433771) (lf 128106595147913) (lf 6778560549)) (node (node (lf 120409073885339) (lf 16643981329) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 14027448521) (lf 2089167)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 123709622509721) (lf 3195139))) (node (node (node (lf 1679505) (lf 3293535) (lf 1679505) (lf 1679505)) (lf 101716705222793) (lf 5167980613) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 12885426183) (lf 47832447049751) (lf 47832447049751)) (lf 12953460909) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 6241361941) (lf 126454038577176) (lf 6241361941) (lf 6241361941)) (lf 9150449853405299277976) (lf 6241804357) (lf 17248886961)) (node (node (lf 2886000675) (lf 139650862661696) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 423388948615282714) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 126458467762266) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084410014100092207262) (lf 68725718605853)) (node (node (lf 1695879) (lf 11274616837) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 3246879172297385738248) (lf 17046683655) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 34638307581975) (lf 13758980293) (lf 15638241481)) (node (node (lf 6375596059) (lf 12483723322) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 122060287959238) (lf 8389361724))) (node (node (node (lf 73735) (lf 3227955) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 1135028616763637916)) (node (node (lf 1812111379) (lf 15033171973) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 14362001425) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 13893198023) (lf 8389484589)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 6510288969) (lf 17249067201))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663433) (lf 5033746499) (lf 69825364451359)) (node (node (lf 99516071190675) (lf 1105937) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 17046683665) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 15101206733) (lf 15772475567)) (node (node (lf 123705863938201) (lf 136351925076026) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244527) (lf 136904298930377) (lf 3293443))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 8560118009301034123400) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 14362001415) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 10537361557) (lf 139648178307096) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 50583441129540) (lf 811059)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 122610379350219) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 139652607492186) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 12214255621) (lf 927837191354318982) (lf 927837191354318982)) (lf 3020251173) (lf 118210990497987) (lf 123710025179297)) (node (node (lf 84122774184073) (lf 11274616849) (lf 84122774184073) (lf 84122774184073)) (lf 279253966913847318) (lf 14832738501) (lf 15638012073)) (node (node (lf 3468267126628559306774) (lf 14631207002) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738222026797) (lf 122060220711062) (lf 2089087))) (node (node (node (lf 1122439) (lf 3178813) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 136355146301546) (lf 127005875314855) (lf 127005875314855)) (lf 106115288670369) (lf 53332690034767)) (node (node (lf 3422740499) (lf 15435874309) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 3246987285079943315464) (lf 6913024035)) (node (node (lf 50031738724379) (lf 15033171985) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 1695943) (lf 1639378441197944876)) (node (node (lf 53330676293663) (lf 128655075131446) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 5973286937) (lf 141304224555201))) (node (node (node (lf 237573) (lf 3342667) (lf 237573) (lf 237573)) (lf 3837174991453258285064) (lf 13356277955) (lf 123710025195735)) (node (node (lf 810733705035423876) (lf 11274616839) (lf 810733705035423876) (lf 810733705035423876)) (lf 11215908654132681342992) (lf 8560262138234951729288) (lf 57181517660230)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 745555) (lf 17114652847)) (node (node (lf 8264866511433774596240) (lf 117660629778496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211743) (lf 1117015867454570696) (lf 3211529))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 58827831861283) (lf 918844288368394372) (lf 8265145767599913156766)) (node (node (lf 118208171548823) (lf 15033171975) (lf 118208171548823) (lf 118208171548823)) (lf 11289668611578869858322) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 12684894365) (lf 105564391079976) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 50583441014804) (lf 2040037)) (node (node (lf 55528088969251) (lf 138551887888456) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 122060556427466) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 1810525)) (node (node (lf 647199) (lf 1106053) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 1630279) (lf 53332690051153)) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 5436448837) (lf 128108608659657)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 270248416591036442) (lf 423386749323591750) (lf 138555109966004))) (node (node (node (lf 303109) (lf 3260715) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 138553498501216) (lf 56628540153895) (lf 56628540153895)) (lf 292768064666533936) (lf 123709890977997)) (node (node (lf 663569) (lf 12885991488) (lf 663569) (lf 663569)) (lf 499757) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 119307817394327) (lf 12215001142) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 6376005711) (lf 58830449360938)) (node (node (lf 10671579287) (lf 16644472952) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 5973401625) (lf 17114587327))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 84672462880915) (lf 16644087928) (lf 84672462880915) (lf 84672462880915)) (lf 1450159) (lf 128106595147973) (lf 6778806309)) (node (node (lf 10404369013426366930962) (lf 15436226662) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11511056563710617518104) (lf 12396576851988690042896) (lf 2089191)) (node (node (lf 87045020344130017658339344) (lf 109963645616186) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 66526426767385) (lf 9482770506747171569856))) (node (node (node (lf 9887797121271134814212) (lf 3195229) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521160359) (lf 4899512387) (lf 140202833862871)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 12953460911) (lf 50033081278531) (lf 15638257831)) (node (node (lf 4093911069) (lf 119856968712216) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 5839151123) (lf 2105553)) (node (node (lf 2617548835) (lf 128655746220096) (lf 2617548835) (lf 2617548835)) (lf 34638576148511) (lf 52233044189259) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 139652339056726) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 6241869901)) (node (node (lf 1695889) (lf 1187973) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 56630687899719) (lf 436900847076114464)) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 630853) (lf 136904835915977)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 423386749323493398) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 3309873) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 136354743648356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 292766964886405152) (lf 139103053766813)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 6789122479188201341064) (lf 12886089792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465886920854) (lf 14027448523) (lf 7181475917)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 66526426882121) (lf 141304359002305))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 5033730115) (lf 69825364451415)) (node (node (lf 1946361877) (lf 17046741118) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 128107132035269) (lf 468429893160960036)) (node (node (lf 102815008776339) (lf 16644186232) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 15101206735) (lf 2089135)) (node (node (lf 123705863954585) (lf 125356808634426) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 136903762043081) (lf 3219847))) (node (node (node (lf 1286277) (lf 3318163) (lf 1286277) (lf 1286277)) (lf 6789194545579406164104) (lf 6778593349) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 12886007872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460905) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 6241624093) (lf 128653061865496) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 6241804309) (lf 15638077617)) (node (node (lf 3422871587) (lf 117661166649416) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 423388948615217178) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 128657491050586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751483038) (lf 6510321741)) (node (node (lf 1433759) (lf 11275378728) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 141302345490653)) (node (node (lf 3246879176145877778440) (lf 17046757502) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 279253966913945638) (lf 14832738507) (lf 15638241449)) (node (node (lf 4228112407) (lf 12886376512) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 122060287959190) (lf 17249050845))) (node (node (node (lf 188423) (lf 3309875) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 136354877866086) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171377) (lf 1135030266232406172)) (node (node (lf 3422724115) (lf 15033475168) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 1646665) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 14362484822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 14966972619) (lf 8389435469)) (node (node (lf 35736342749213) (lf 123157516910646) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665325) (lf 8120967257) (lf 141304358772929))) (node (node (node (lf 237585) (lf 3162443) (lf 237585) (lf 237585)) (lf 31338833174537) (lf 5570617411) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 1187975) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 17046839422) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 15101206729) (lf 17114685647)) (node (node (lf 123708011454621) (lf 138550948364346) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 123709622395033) (lf 3326211))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 8560118009301034107016) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 100615582834835) (lf 14362402902) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 12684861595) (lf 12080971816) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 50583441129492) (lf 679987)) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 122610379350171) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3227943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 125359358771296) (lf 30239321546787) (lf 30239321546787)) (lf 35738356260897) (lf 68725987057693)) (node (node (lf 1187857) (lf 12214902838) (lf 1187857) (lf 1187857)) (lf 368683) (lf 127007083520195) (lf 141302345474265)) (node (node (lf 101715094462613) (lf 11275477032) (lf 101715094462613) (lf 101715094462613)) (lf 279253416822489110) (lf 990906280989769924) (lf 9150634525732254580904)) (node (node (lf 10805829787) (lf 15033860192) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 1777753) (lf 1040478))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 138554169589866) (lf 100617059360931) (lf 100617059360931)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 3422773267) (lf 15436128358) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 3837319124235667931144) (lf 7181459523)) (node (node (lf 50031738740763) (lf 15033573472) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 1827023) (lf 1925351)) (node (node (lf 35736342732825) (lf 136351656640566) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 8120901657) (lf 17249018081))) (node (node (node (lf 630789) (lf 3178833) (lf 630789) (lf 630789)) (lf 3837174995301750325256) (lf 13624713411) (lf 123710025195727)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 8560262142083443769480) (lf 57181517660198)) (node (node (lf 1946378261) (lf 102264782405656) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 680003) (lf 1144042963649282222)) (node (node (lf 8265006124671624773776) (lf 119859653066816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 1117015867454570648) (lf 3227913))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (lf 10994520702001000833058) (lf 8412634141899923931268) (lf 9371954918371161129118)) (node (node (lf 118209782161559) (lf 15033491552) (lf 118209782161559) (lf 118209782161559)) (lf 12685090997) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 14832378013) (lf 109962437656616) (lf 14832378013) (lf 14832378013)) (lf 2287666513556575436826) (lf 1761367) (lf 2039989)) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 999920078253801626) (lf 3277077))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 128657222615126) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 6510321755)) (node (node (lf 9961593105864873607174) (lf 139269) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 47833655337027) (lf 53332690051105)) (node (node (lf 6715326495144419672198) (lf 15704342535) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 6241787981) (lf 128108608659625)) (node (node (lf 2214846491) (lf 126455112319016) (lf 2214846491) (lf 2214846491)) (lf 279255615845777434) (lf 3468384250458863616022) (lf 2039929))) (node (node (node (lf 565253) (lf 3309867) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (lf 292768064666533920) (lf 139103322218715)) (node (node (lf 1187977) (lf 13422362629) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 119309428007063) (lf 12482723857) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168982) (lf 5302214727) (lf 15772246187)) (node (node (lf 12819095707) (lf 16912908412) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 53332287348809) (lf 140754602934462))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707362447494) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 1220629) (lf 16912449541) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 119311039013063) (lf 7047258181)) (node (node (lf 120407194837147) (lf 15704342545) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 12396644407632502292496) (lf 1892559)) (node (node (lf 87046200935750735069642768) (lf 117660227125306) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7084401006900703232156) (lf 123709622509769) (lf 3162371))) (node (node (node (lf 1286289) (lf 3342685) (lf 1286289) (lf 1286289)) (lf 128104984289445) (lf 5167947843) (lf 123710025162911)) (node (node (lf 30238650327059) (lf 12482723847) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 58829979639883) (lf 128108608413863)) (node (node (lf 6241394717) (lf 123155503644696) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433594008) (lf 6107586627) (lf 1712305)) (node (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (lf 69823216705591) (lf 51133398278171) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 123159932829786) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 8389369947)) (node (node (lf 1302663) (lf 10200743941) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 56630151012419) (lf 436900846807679008)) (node (node (lf 18143619768341) (lf 16912449543) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 761933) (lf 128108608430249)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 122610110881943) (lf 2072701))) (node (node (node (lf 1613957) (lf 3162419) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 138553766936676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 13422362641) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 14966989007) (lf 7181475885)) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 48934106505241) (lf 141304358969537))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31338833174565) (lf 5570601027) (lf 52232909938719)) (node (node (lf 10182728842672787832836) (lf 139271) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1433767) (lf 128107668906181) (lf 15638241477)) (node (node (lf 120407194820755) (lf 16912449553) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 123709085556937) (lf 17114685671)) (node (node (lf 123708011454623) (lf 126456320278586) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 119311441666201) (lf 3227907))) (node (node (node (lf 1417349) (lf 3342687) (lf 1417349) (lf 1417349)) (lf 8560118009301034123428) (lf 6778626117) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 13422362631) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 12175328519692063703115) (lf 66527500755045)) (node (node (lf 3394471143134332141588) (lf 136349643374616) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638710399027) (lf 5570600981) (lf 140753059315888)) (node (node (lf 6644097059) (lf 119860189937736) (lf 6644097059) (lf 6644097059)) (lf 69823216672799) (lf 414381199000682522) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 136354072559706) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371810785588483047582) (lf 8389402717)) (node (node (lf 1695903) (lf 1474565) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 98531217785703672605851654) (lf 123710025212065)) (node (node (lf 3246879176145877762056) (lf 10200743953) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 279253966913945622) (lf 14027432133) (lf 128108474212521)) (node (node (lf 6375596055) (lf 13423247432) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 118761685827734) (lf 16980353213))) (node (node (node (lf 319495) (lf 3178809) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 138553901154406) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 1826911)) (node (node (lf 5570207763) (lf 15301640197) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 44535120453641) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 14630469649) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 1695947) (lf 8389435437)) (node (node (lf 35736342749209) (lf 125356540198966) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 6510288921) (lf 17249050849))) (node (node (node (lf 368657) (lf 3195211) (lf 368657) (lf 368657)) (lf 2066251531580122365960) (lf 5570650179) (lf 69825364418591)) (node (node (lf 702645114753925252) (lf 10200743943) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605737) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 981871590655615122) (lf 92369177608216) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 8265082710607389065360) (lf 17114685615)) (node (node (lf 123708011454617) (lf 139650460008506) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 136904298930329) (lf 3350935))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 1400875) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 14630469639) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 48384015106068) (lf 6577340466)) (node (node (lf 93469629776035) (lf 128656283091016) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 121510733373595) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 126458870415456) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 8389369933)) (node (node (lf 139273) (lf 12482723845) (lf 139273) (lf 139273)) (lf 3288703013) (lf 118211393167559) (lf 123709890961569)) (node (node (lf 119307280507029) (lf 1474577) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 1695823) (lf 1925227)) (node (node (lf 10805829783) (lf 15302295652) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 6510288983) (lf 1040446))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 139653681234026) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 10134659219) (lf 15704342533) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 3837319128084159971336) (lf 7181459491)) (node (node (lf 50031738707987) (lf 15301640209) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 1712209) (lf 2089195)) (node (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 66526963769417) (lf 17249018049))) (node (node (node (lf 368669) (lf 3211601) (lf 368669) (lf 368669)) (lf 3837174995301750308872) (lf 13624729795) (lf 140202833862875)) (node (node (lf 30238247673875) (lf 1474567) (lf 30238247673875) (lf 30238247673875)) (lf 11879702701) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 4093878299) (lf 105563317338136) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 679955) (lf 2105577)) (node (node (lf 8265006124671624741008) (lf 123158187999296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956079) (lf 1117012018962432152) (lf 3178765))) (node (node (node (lf 647185) (lf 57349) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 1026930679425286276) (lf 9371954918370892693662)) (node (node (lf 100615985488019) (lf 15301640199) (lf 100615985488019) (lf 100615985488019)) (lf 12416622757) (lf 1679437) (lf 57731139051561)) (node (node (lf 12684861589) (lf 117659019165736) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 52232641470535) (lf 2072805)) (node (node (lf 10773096719422698307588) (lf 119861129461846) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200686117047) (lf 122060556427418) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p2453779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e1e2b48776970b118c26b4b838d5e2a32349c69312412e0607e835102691a4e3c0869296fb03f409a469580ce223407e810301ad1a4e349806b00ce18d432d86328d2718dc302808d01122df44aa867f0d021a4c31385f50d2a254449687a10f260f3c1eb839916ff0e444944b7d80d6019c5a386350cbe18ca5b9c55916811a5634a893516ee25345b986370c0a2df448c85a30ab202ac0548b6d124a24841a3844707320f043c9895096fb168c05480a716f91a5649a8b77129a168c5b986370c0a02a4053808d011201ac0338695127a19fc31a87ad125a2dec48c8b7d825e031c5b34b7b83861a2a5bcc3ad08312dde3be892096e718dc5b9892096eb1e0c4a04b7381ba24d43be894d16e3168c5b7c5590b112db6072858896d711b42b94b698ab215ca5b3c5590ae92d9611f86ea96c713f43014b618c861e725afc2f1062d2d7624686de96b70d1c2234b598ac61f1a5abc3d1062d2d5617c877696a7089436f4b518aba157c5384b4f8aba2d364688889013a03240668a7094f30bc43bb47cb90fa1f2a3e6c7cd08d229e25a5c1c10fdb1fb40434b498e4a140c2754b3f967e2d1e3c08920968b1d144a247df8fbe01925a1c0ad01561dba59cc3990f251f2659c89488f8f1f243e34b41891a161259fc94912a21cac59ec94116771e0c4904b398e56250242ac87b10a92cde22e851309012cd62a9876e96670d3c55fc23b04e50f161e28abe96630d3c1924b2f894e2cbc2cd87490e8e041404d4b2f8036129c375874904852cb628d84809657011408b44c78b2a131c2cd4b29833e06ac2214a778c5a29da593c3ff0f4d2c8e1b181d702692c7e2ea86aa9637198c3514b1985da10fa58ac8ab15ff2b9c5704aed858a1dba573c5a315a92ade1028ab5846209c254dc233065120fe331849f0b311ffe1f38af88d332bfc45f44bb87ba1e8212bc08707e21fc443b883e80bb123436d4001962a000202dc6270f31000654d88c304ae226c02e88a301ba225c1a3832900020d0c449823b11762ad455b400184ae226c02e88a301ba225c56283ff11960f3c573805b110e008c010800110fe1e8408b8197163603c40e487ff10f6203a02ec05d1536230c1a088ab15ce037401380230042045c0d981c3116615ec5768a9d0c0a171c45788a70cb62c7a02eca9b11860d04573802300420174465811703861ec4459405d9536230c1a0825711562b9c06e805d110e009c0118021000221fc08b8189038603c445987ff0f92217457685c70d32229c2cd84850976151c54cc5250f39095e06e8ae71536230c44b8b1904ae232c54c833b1156008c010811703662b3459188b2964b0d6456c4b238cca009c01180211645095e44b8b1904ad2b061ac8ac084af00840118a9b11860cec57380dd164a228c08b81b30f3e009401083cf06260f9c44f83ad08861104169835904ad2c9619d88ab004e008c01081170366070c4598b1711961994591caed0b8e15ec4538605163f166c35484850a7e12ea58cc89716322a644518ae7163e232c3da8acd11652c86170843c959b009c0118acc963f228c58f87c311652c7e01080231536230c19d8ae7022e2c6c3ce4b1d86b20bb421e4b1b804e008c343857a96332a6c57388c30676008c0108117038622cc58b87b111952c5e1ee879e8feb21bc3ebc0870fae1fd258acae715a92c4e0a986029623116c2564b0f8c6e166a586c63715712b9e54d8ae69617128c2cb4b0987fe2b12583c6af0eed2c1635786da96071234580c6af0dbd2bfe39588b695fb0fcc1934afb88120e4257cc6430f412bde11d8abc95eb0b3404d4af38c8e1e72578c6370f392bbe2e3859495db2a744578aeb8cb61652574c5550e361dba573c5bd11852b9619d811695c32b8444b4ae385e20c52403c87b100d2b863be88c295bf06bc20b4add8cca1e9a404c87d10112b6e32687a095b30bb4222425784ae224a56ac02700462b5256bc6b70db92b562ac857695a70e7c3c94ad18cda13e43014acf87660e42566c6170af52b2e11d832895930fe45354ac78c7a1e82562c347064d2b0e338859a956b1bbc55a4ac185da111a55fc3c300f12af61a48328957722dc55988ba957312142cd4ab795662ad63c188b695671abc01380250d992ac6337859a955f18243c94aad89161b6a555c6b715292aa61e7832c903b21e440e4aa789261b6a552c4a30dd5214643c885095471adc3bb4aa18ac2192c2498584953f121436d4a9d804e008c2ad857695371df444b4a998f02231a412c80d10ee209254bc46d0d992a562ad877695270ad413e4a918a760b4404d4a8f8d621c92546c2250db92a2e29b85fa95130a041c94a8781d603a452f4a8582ee0e42541c1530bfd2a06072831694ff089418a4a7d881a0e4253dc7a5072129e63e5800894ef18ac03c4a758a6e1ca23f6c7ed0fc301943e687e08f8f1f1c0044a7389f61ca2538c00900ca1f1c43d87de94df1fac43d885c94db19cc2fd4a6b875a0e42534c3e70f3d299e251859294cb11b44f84a6389ee11823cac7950f4d29861c685fe94bf089c1148a5d8012021c3e5887d0fd9296e3f6808694b303f42cb4a5784761baa52ac7811339294e4d6833f12ed29465288a010b7e27b2528c5a90b5a27c2527c991149b0cd44ca4a4b940616a450e4a47948e29262da85a31401291e504859f1445) (ReplayFast.packedGroup 6 0x222c421403b805200ea018c883006120d600f8834910b00b460540538052014a027c029009d014601480508093027c0244047813e011a025c09f009501260198048808f00cc023404b8066012a04dc8850135005600a809a8027004c04d40118022026a00ec8f5003923a6476801c91cb239400e48e19222007246ec8fd00392366486801c91ab245400e48d392120072440c8f1003921f6470801c90f7236400e4879920a007243bc901003921b646e801c90d723a400e486591f2007242bc8d50039210e469801c8123024400e408f811e0072020c041003900fe01f801c807700ec00e40318062007241ac8810039024e049801c807b00f400e406590860192004c8430011021e43680868fa721b43e9483390da21aa3f2c8770fc91f5643b87d48fa321dc3e847f190f21fc23e7c8790f9d206643c8818900721e440147fb90f21fea3eec8790fb90bee43e82fa906321f4432482f90fa215a411c87d1045205e43e88168ff321f43fc47f390f61fca410c87b10410bee41882fa8fe720bc17d47f190660bea3f4c83505f5021e3f980868fcb1fc404340658fd201923f1c7e300c91f563f2806480131f5400447d38fa600223e8c7d100111f3e3e7800897d316b45f44b2f802a2cba52fc03714bd2ef600a8bbc97af1abc5eb4c4d8d6e1b8a5efc04117bd2f561a88bd481df00d407742db81460b6a16cc0a305b1071605081c4839302840e441c78142071a100c025040107fe01281fe81e300d4078422d806e08b2115c037045508be01b822e892b00e424a44978072125a238c02708e101260108048808f00840234547814a151a2a2c0a50a89012e010804a819f008c0674c0b8552302a588c04116212cb60178b2c8967010425944ab808212aa257c041095d12c602084b0895b0104256447f805e11fa029c03b00a5155e056855681af00ac06b40d980560362177c0ab05dd076605481d883bf02a40ef404f8076013a0f0c0a903c1014601d805095270a6454941db8152076a548c0411521041e01e8106821300f40844247807e091a121c03f0485042e01e810a88f700bc23d40db8056036a0eec0a903b9092601f8248848b00fc1224481805e120223ec02f08f9120e0178482843300b410c4215805a085210bc02d042d084e016821297f702a45fd4c0d805630325e1c51317852cde0178b36989716c45b64c49830618d403b83cc988f013409a4c4589f217ea621c6a90d46075c2ef4c41891a306261fc5310edd30f61e7879e9877013426e4c398946166a61bc2cb071d30d60268136986714f429d859a9863083c13a4c2f82a20e42616c171088130ae23a8460985306741c84c2783520e42612c5530d51308e144838e8fd71fac0434bf9891a2fe2610c66b0f4d307e2468b8c983b0fbc60dc6490f411f9e032886d0fcd306632685610b09305e0d184448f971f2c0044c158c0a17ea587c485161e1e72609c6af0db61ddc22a8494909321e44244c11851e0e3a607c399071d211e43e8846981b03040b980d8981707cc10c4c09809a04b2603c1f5071d301611386bb0db9300e2a8876e94df29bc0434c018c7a1e725ffc291071d2ff62e386370b252fee0ce817103b52fe636d87710b152fde2aa876e97eb0eb421e484d90f621325f9c23b06492fc617883e707012fbe534879f17db0f5c4d64beb847e0cb25f4c48d0b192f9e30e879302ca1a2a5f2c3ef17c7195c3d04be181ca16bc2c54bdf880e2a42318c62f0c6201e25eec6070c7a2dea1e3c07500ee0f1a5edc1af08292f662cf8b6897af1bbc36f4bd587fa2f4e07c832697a327441cf89e4979f0bc41e8831495eb00fc57a45b38b66156c5b54bcd88221e9a5e5c90d01352f260d5859a978f1abc3588a328fd721ec3f54bc388ba13f25d9c6390b092e864a28b4712a22ecc4a040ed810e03b43f8887710092e6e204832c971718145694b75815a029c242848d17352d3e148872880d701ac5bb894c80d724d45a38b8b00d61a4c2ce859501fa16f448c406b92a22e845c5806700d618d43028793054a1a4c44688d50d3a16542c9810301fa24644908b75094e128c3c1801d126225040f1846d0e6a15cc5a7857a96eb12144a28bc30dde2dd25e1c9450db61abc5ba4ba1978625544a88ba10d2602b405580a90116019c44688d5011a01ac30287930f920e643b789450eba1bb43cf83cf088624b45698b7f125224842fb8153071e0a443c1801d128218d435786ab0db6171c242848308c12e2e5e1895512a218144928bc7015602a43c983990f3e0f3c1ee8b8a8f9302b4055876f0e7a1c0c3e44bc7924a2f0c4aa806700d618d43e18b1712592f1635b8a8c97871cfc59f4bc181ba166a5dfc46d09712ef600c84a7020e166a5ddc46d0af52ee61b1843c976f030c1c84bb583861a425d9c72b0e7a25225d8c7b112a92ebe022825a96ff0f3c1eb8b7e975b16e42b94bab87ae1e7a189c3130dc12a1e18b8a8706291fbe3f78086975312342c54ba781ba04b25d0cb4717412e9635f8776974703945b74ba180ce01ac3194b9f8e261dba5cec7ad164d2d8e00c815316c52e6e26b8930973315845b64b978e7e25225cac7450e7e251435b894897271c2438989450d5e25025a9c6af16a52e463c983cf073210f25c7c3cf0f412e3635b86da9717110c4964b89883a1a2a5bdc5c316f5)) (q (ReplayFast.packedGroup 6 0x268468c861719e230e2693c9210e12349a694c92112ea1bb438086f7132e2684693c4a3165e2d942cd810310f9349619e8d23838610aa690c3cf07ce323c4c84d1f8b9e325a68dc9a906a6346c68ecbab1329346e3dc89a69a331aec10f86dc9a2f1174289847c9a2b156c2b94487890e343a689c1c102d61a2a688c2b704b9343e2b185849a1b1cdc3ef4d0b8e6a33ca684c5610eed341e2ac85849a0b333c42784949a0334042fd460b8c1604ec2f54d03808a12f2680c1a90c0133fe0e287e5102533f634785070d1533ee11e832499f30894571437b814a0284348435386f60d4c4d44cf787420a741bf4cf587d60fa452d4cf38e6e1f82643c2f1190d31a63d083e907d61e4c34487cd074214243f6435386a6266c2ad899d0c7a185c3d08c690f2533c61d0879299df14442ab46e79242004400a801310f90d4e4ce897519de26943cf83d7132a0f9c4c8835307d20fac1e78617123e237c44b879307320e841d1844103661b9c2db8cf10fc2296c323868a99e31cd43bd899e8dcf0f5c4ca83e71322185c49089590dce2664321859f0d1533be4ce86170b6a1e4c3e683a107461e7c2da8617123e237c44b83eb07d2296c3f084670e6214344d185730ee2157c39e89a10dee33b664886dc99d713b442d8065119e0022674c18f0172050a673c1990c82296a672c6af0de61b32671c01310d9186e00988d48a87186c2a14ce1816215942c44cdf8fc2296c32387cd1532186c63d868e8043008c01080010225337607e81328e1b1764386878c996719543ce47cd8c8e32ca1d5c7eb0f9a296a1bdc37b1352269c1d587791349336e35889a299af033408b43ab933a25d41d5879e99ab16d43f58a5b0c2a333c2ba857308de11a43ef80cb0f9532fe1128990997b11b425e43ab8b6a269c48f88df112e0f3c1f583e707d20f5c4c889950efe267c65e895915e60d0c1d581fb03fa30e62da87eb14b618546098ccf0ae9304e06680c90f9b1f7c23387ca8757269c1eb89950efe267c37e83e713220fa41f583cf0b6a178c1d58cbd12b233543ce83e907ce0fac2da891f11be225c31b86470c86296c3eb899910a632fc2ba85770f9a1a1c23682f90222265c60980dd1872268265fc7ef1006296c40487750abe03c408881bf196a050c65f4cd58dfa247c46f8897019215bc3e68af314b51f3666987770d9a0bdc3e64cd38d6a1acc3e54cbd86a2334c19343ab8dfa0f5c4ca83e713220fa41f583cf0b6a269c48f88df112e0e641b78cd512b232f41d58cd70aea3366302879899af1dc436682a50ad61a2c3448165153232d21d5c0cd019215bc3bb86b50d661f1c41d82a5075532f62da86470c861fac52d87ef1076200c15283ab0c2a05940b48cbd0ae933561a8843f05a6096410d832b19a7037407e8cc7133133465b3850b0aed333e2ae855f0f951b9e1b285d10f1a2f5407e85950b2e0c9c194866d0dce0fec0098244999b15645064ccb93d60f444e04cc981fa2c2a663c64316dd3316661823f0b3619b46564b0b8b9e2c2a661c23f095232b2660c46d0aed32fe14e8384997b157c0788110997704e42ff46ff88da1bfc2b98771152d32e62288776996f1e642ff839902720e0265ac7eb14b61f7c30a846f0af5119e2ae84670ae532ce54c8688904b050c412827e99631ac45034caf8346110a656c015002200fa655c04504b932a62818724994f011426045218a6a2f0a1bdc9a9133a225c46f891f134e266c3bc89a506f61dfc4cf437b8b6a181c2ad863d0bd61e8409e83e906f6148230ac6190c2a1f822b7c7710ade1b32652c55d0abe1f1a651c6ff152d32862b487ce993f0f5c3d04c9d8e76019443a4c9b9286240c3f64c998e0227ca64bc0fd0b29325635e8c938ace1dda648c223043e29722a1c5430d11323e1a88c8d81fa0c9a117c25f04ba07941174c8b8a7e1a22644c7210bd1321e1f38316895714ec2554c8587d60fa43f64c8387ae2be2640c6b10eed04fe09f8a7098ff1fec3f14c7d814a0284347493992720054008801310c931c6638814098f707143ea881298f3185463bc46f0ae531d64cd8639133131ce3578a1298e3202452d45218c0e1ddc2ba85eb0bd21acc35a86890166148452e4c6f8ab61622636c995067e25d2635c97506722642634c3730bd5319e6338c69141e19345004c698c7a190c4ff4c67944e283431c8a1a98cb14bc29c84dc98c721dc39588b08b1b03942c64c6198c225dc1a1895a98c30cec19c895698bf11743004c5d93761cac4db4c5b8686011412f4c5994621bf44c74c578346076a62ac2cb059e07da629c72b14753146020803d0b2d2b3e5f68ace989f0f5c1f389ac97db1e8448a8bec981706a40aa4b53947e1cac5184acf938612ec4d5491587ce1e82488ca31131e28e45a989c080a7029c029490d943a170c4b4490982060c9a482c8d90b520072480c07502a923f6357822511f31ddc36f85818b020c62478c1f311e123d60e1833d085923c6154821291db0bc41e8833114fd23a62d08b7291cb1bbc559401d915a0072470c8a511d1237644e88e49193232447048d9916a237246ac8c511b1234e46688d49163230446948819152220243ec89910f921ee448887a90f322f443c4877917221da436c89510d921ae450886a90cb22c4432488d87e62b3a04dc88d0135215e44688569087) (q (ReplayFast.packedGroup 6 0x36fc45c86ed0e6a0d94184888b001e003400f800b0f261cdc36286cb0c421f7c38d87f310da368c2bb4e279b7e22e437683990e6a0db41b283091116220c007800d003e002c23686c50f26188439b87df0fe615dc6d18ca5112a079438586dd10f11fce2b68777016a07a43f94e258fb2011a711c4890979366e1b28409064a1e9c1678d9a9c43185c5ec4e1f81ba044270ec3e10fd9386e3d487a69c33158431c858888530034005800f0852371a70bc61716d110a621488b5065e3696015800f001a002c0168da49c2b0c1c43e4e138ab21dda6d2c8990f020c1c4648d5987322272214c787065e36fc45c8029001e0034005802d1ab221e437786af085223842ed887b06862254176826d04361b72214cdbf11721abc377832f005600b419f8341113222544488307073210a438d88a90db6365e1b2800f001a002c242848d003a03f42e58596885336fc45c86af06ca00bc014800f001a002c016827504e20b4c171821b0dbe1214214832701fa03e4456809b091a15346d2442986ca00ac01483cf0646365c2144d59865e0d94014802d1ab2229419f88950e1608ec1384d5986ca35641fd83fd0e8e026a6acc7c306ca1e1c197802b0052003c006800b005a0c9c1928bf3048221b41a1889911221e041838d811a7e35644648399013617546c9854d0c6e1e4c3028c429c2315642c545db86ca00a469f8d590baa176a707c4f90f261814706c53d0bf5382e0c5818d0f4138262048e078ebe1e9a702c3511c0703f457e4e0181fa172c5754dff859a09126fec35103ae10f26fdc24506592e9e192832d01fa0daa2edc8a9005600a445685df0bb6156424681d7174e162a6fcc2f50abe1dda6fbc5230a8d37d634885250a8937ce2328a709bdf1e04464489d8c2e1e4a1b2c89d06ca22946f78b17119937be005800d001e37ba6f8c4690ae537be44c87810f06232439f8c629b3719a46cd4ded8efa22626f5c60f0f2537a62ad860f0ae9379e14783969bcb14ac36d4de3891a2d0425c86370a7e1a8a6f0c65b15d6166c2e38485197a22a26efc7cb1abd372631c8c4a977716ec5dd4365801a002c0078dc71b922274015800f001a002c0168899075a0c1c3c18359117221b437e8365170621e21b2c36500de003439e874905290d961b288cd113237241d68ddd987a0e3a6edc3991bb318143c94dd787de0c5c6eac1970f41374e05981409ba305442ff4dcf805e00a42aa85c709bd373631e87a10bd60f3c09c83909b971ee458c4905920a23226acc02b005235626e4c365119a2284534889c9b8f23143be887c9b8b11342754dbb801e003400589058f0221f23d7c0eb0b110d9644e8d91080636ec3d78899001e0034005836511aa100c45a8dc5120a1ecc3d381a914d6228417887810f06232430b8d9f1171371620186791b8120f63ea883d0751370e0a886031b0b1c9c1cb47af8f6a30821b2c403001e003400587af0f4e18dc3358679035a068c45a88ad1b0a00ac0148365025936ee6c88dbb080637063d987a69b77003c006800b0cea19e46dd4dbf801e0034005878310f936f61d9838e9b7721942b088ac9b730eb41c74d9381ba03f46c94db787d6306a6dac5a316cd36ce02288a89b6336bc213816702c62d9a6d7c16d02d22d9a6d6c5cf0b2936ae11b83fb065536a61f6879e9b4f0f7418a4da589b222026d1c7711116220c00f861f0c4215ac366873703f62d426d0c8b911831cac4604d9f8eee1b0c2b94d9d8a8a06fc3484d95805200b46ca4d9b8cd6026a6ccc63716e1365e0d9812c9b2b0bb413a4d9396e222b26c8c74d0e96026a6c7c5ff10c92056652881503fd363637587490485362e35986b50f8d36262ac85a516d9361e237846914e1361643d859f1745360e0d285fe9b0300ac01481cb01f204b26bfc1a7082507860f081d90d3606843d34d7d844a1ae418c80e90f9d35ee37c86de9af31c6426f4d778922124c52e4d758aaa13726b9c45b096516362d586410b1935c61c882ab072d0ae615c81eb04f935be1d381bd085935b618b8d5d07b61faa6b5c1a303b135a6204838e9acf24f4009801111b135962ff86030306145403c4d6380721f846af4d61834a041a6afc52b0332296a6aec317057a0c626adc013002a00f26acc1d7026d2c6e2a68b1a9aaf17142d78a089aab029404f84c1125d354e328879c9aa319345014d4f8aa61ab26a6c2eb0885352e2ad85ea85371714653405b8f6e016a13fc1e7053609fa6a4c4970b15351e4038ce89a8b03bc18b4d43898a116c23e47f58fea19626a0c6670cc632b269ec0a9015a01ac35446939a7a02a405686930d5934fe0eb85cb170134f605480ad0d5534ee01c80350b1534e63ec80489a6f01944314d358fca296c43486590ab61f84699c46b1a6318342b94d2f8b96325a696c813039134ae54c852b097d346e2868b6886a7171c53340b786a6267468d80b70f7e2654694c61715a5349e64f89949a431b6c3b8858499e318743e2c3a30f2502de68d878f13520d4c3e2879f0836269448f88df112e26744ba83eb07ce0fa44c8879d0c6e191c3218cf50fd61fbc4cc8817105220746948d2112b20d0c2e18cf1132e01146938c5b045e097468c80b70d5e0a8c10040b7808a1b6c24284890b36324406e82f9022602dc3bb4d2785420b6a678c9751a52247c46f88971a4e) (ReplayFast.packedGroup 6 0x34005886d19ca11a437986af04a621ec6cd802d0f0e0dac36e806d115a36fc45c83c9001e0034005886d0de61abc553888b1106007c64880c91bd237ba1e4c0e30791228609e83d503350f263278b6e84a7003c006800b005a094c1b2424d801e0034005802d06ca0934129c34b10f909366df88b90bc61a0c007800d001621b437986af10f61b740b7806d115a36fc45c800f001a002c43686f30d5e2a9c6cd88a50852088c10f824d16de0f240db8199022a094c21543c98446087c12685591b7e22e44458883003e296c6bb883101922d9c2bb811108de06f46798622849b222c441801f079105be6df88b9001e0034005886d0de62c1204dcdbf117215642bb84690de61abc4458883003e044c07180e119d901c6379848d08da340a036cdbf1172003c006800b06ca05bc03888b51c0221ec43686f300da2bac6f085c71b6501b601683651b3605bc03888b50cb6093436b831f00d901c645088cd15e20d946df88b9001e0034005886d0de61abc0168071063e2a7c2cd4071914223341b28dbf1172003c006800b10da1bcc6cd88a50d5e1b5c214888b1106007c0388099048a0cb406e80fd10f6373c0e1878111921b7436d879f0f3a04541118d5f04a635bc68540718dae364c45088cd06ca36fc45c800f001a002c43686f31b36229435784291116220c00f809b056601c443d8dcf03861e0446486dd0db61e7c3ce821b1abe0cb406e87370e6a04543f082531add01c61b2800f00df03f464b859b0b9e12b2036cd9300de003403680990e8214ec14a85930b360e3c093878b05fa0daa036c06f00da003c038809b0e860b2c27e838f0bf61e5c17e83cc914309341b286d708123642126cd9b114a22845d588cd0852366c45288a1049a003c006800b005a0d94436816f11320d2c43d8dbf11721bcc36b806d0cde378c6fd88b50b8e22a40228de1063e04143d381550d3a17fa6fdc1c3084e0f3c6c8cd931b21378e6df88b90d5e19bc6d0ca9f0b2505be6cd88a51b4222840b7824d9bc622620b7c00f001a002c6df88b9113205bc39b8dee82df003c006800b10da21946d0816f114236fc45c86f31b362294016842906ca222c441802f0052007c1a6834b11aa21ec67281fb0ab615dc2b980cd0192143c30387e10fbe22d43e38ded1102171c126848509cb155426b424d9b7e22e4357888b11062f5c22c8223049a139452d83d5084937b60228e2282df22846df88b90d5e22640b782f7152905be45083651b3622946df88b90d5e00b4007800d00160d2c0b7887a9bc7003c006800b073e37ba0b7cdbf1172222c441801f0ab611bc234877705f21f3c3f18611027606f4066816e9b430d946d083cf08121e7c4664dcf801a002c007887c9b8f0e9c6d2c6130f253686005806d0dae364c0ab800f001a21f4005800f001a21943c088c91b2a0e426cdc02d06ca003c006800b068e21f26cac3991bd5364e1b2800d012a04146fd49058ca61e8244ac1050659176e39588c88793038c0708d76805b176c1e4802d0e363652016c00f001a002c2ed89050e1221f46df88b9112a0f241b2802b001e0034005802d060e0e643c9872b0c1e22c44328e0f1b020c941fd83fd013536061678244920b22546df88b90bb600ac007800d001600b444c83070e5635644588d9b11692256007800d001624122edc5db1b4a22d22edcdbf117222a4236800f001a002c6f688d51b4222b45b483c906ca00ac01485db1b02075c0968d930c6e225443e4d8f82aa17fa44ac60500da00ac007800d001600b43c08307075a23240aa860f1b1d176e6df88b9115211b46f685db0dda36844568b690c0a15641e485df112a1f0c6f186e51179368645483651b8e0c9c19281051b7e22e423683c900da00ac007800d001600b444c8781060e0eb446481551b420b3c04d4dc79b7e22e4454846d001e003400583c906ca01b41f983fb07fa055404d89051b4336fc007800d0016368456888651b47156c30785728ed711043b5843c9b2f15846cb489586ca002c192832907fa04222edc00f001a002c6e383c90bb6365444a45db9b7e22e445486fb0f0e0f2444588830056003c006801f001600b444c8781060e23241cc8d590e6a1e4c310872b08da22d46d18737116215dc3ef873d10f21abc67285db0eee07ec43d80b5008a388c3e348c18a7e13621e4c8c1001a002c007887d00de01b4015802d060e1e041e448c18056003c006800b005a38546dd88c09b3700bc014800f0aaa373c26c853b1b35389e2428bd69b2f19342c448c1801e00340058dbf11722324460800f001600341cc88c91b2e2204713802f00521e4c30b860f116a21942aa8dcf1c1e13646cdc73d0965365e713800f001a002c6f688d51b7e22e41b2888b0052007c01686fb08da1cd439b87930c0a185c3078621116a21940328d9b1c1e218c4668e29098212e4242873d10f212346cb801d10f6196c02285ff0b3622540d28271046e026a714ca990a8d389e007800d001636fc45c88a500de01b4015802d0dda2264183878107320f24464872b11621cd471387930e6e185c31088b51b36233471488a9152e1abc39e88bc9c531bb46df88b91116003c006801f00161c2443c86af0f3e1b6c3ce83df1ac5366e3d88d9a9c4f003c006800b005a00ac44c830707321e04464806d00de0f241b68e271102)))) (q (q (ReplayFast.packedGroup 6 0x3f41a5812f079a30345bf46958c6e1fa449a80a9014e04dc09a869510e51f260cd895507c224644a687c90f4124660a285d70f7a1a4a439c4bb12491f260cd8955028a022c044808d0cae194c49a806b1272172c71d419b8f62066a2e4c3350635066e5a281450d2617544988d3d091a2d0c3768b950db505165bb8b4712a205140cd89550f9218dc05680a90d52181443989250b92156448c85a50ae624844a0858b089615d406686930afa027444485df096a1e4c28682a500ca2d3442582f31727367c23848738f4e0ffc439494181ba03944a089248f93066c4aa81450b92156448c85a5168e254405680a916da162449280dd0f921aa4302892112831e9c5848873881238aa3e4c19b12aa2d1c4a8808b0112023432f8dfb1272352c6f5892102720e645848afb1c55066e0a280ad0152066c6f146b396821f244a2419b828a1a4c2e4857d16ee177c2ac89190b4a022c044808d0dce181446880ad0156027444485750ae62e844a2876f0dda2e4c4398776828b172435987b10f8624b44aa814503361e7a0a2cb4712a2051430f8621013a022c0448889011a1f8439b8b751281388e07186570b112ec61a78bf28d6732cc5d8419b91a202741ef83e114b5051635985c90ab224642d28b4712a2027444487c30f6224b44aa8575019203342b9879315a6143415287d50fc220340a2819b11a202746598a5b16770f7c3cf419b81c6195c70583e103351ace5d888ad0b9324d4359894d0f7a1722359c91916761acc4a04de395e21aa2359c9350d6618dc3328e3e8d6716f4720806b126a2d1c4a880ad0152022c044808d0d4a171c49886fb08da1ec44aa87350e6e1f0c49686b31c6e378c6d189389bc72d1c4a88935015201ac05686a50b8e24c423687350e6e1acc395894911a2027444485ff0bf604e427d8e23177615dc31087910eea15742af87e30f9e078c0f38857070a378a711cb4712a21a0c04e8889019a01943f38863103638a465381ff03c607a442b877702a615b471146b38ee21acc35a8b4d0aed390e032886e9c8301ac05680a90d5234f431b8e3f8f3a255271ec4fb0bf5295e3838a569c7702b405486a50cb61fa449a4e398f021b9a71bc6fb152d38d615084249c670cb413283269c63054c1ca4e2f8b4601aa716c7fb019d38ae4968e2395a624a270ac1631a6f34dc2a24e0f90be15126fdc08b0112023430b860f127a197c49c4def8b5a2d026f1c153125137860a98600972f1cac5cb45c98b921a4a69ec9350cca34f2121cc0704852e8636b87831741377e2d18e109b9f02ac053823b06aa09ca6dfc35b0dcd1fa63f48dbb96762e825bac7830dcd1fa62be80ad014e36ec5ba85a30fd2348449885590b0a121438984dc9a43123469047e992821fa45b0893c96eb15f45ba8dbb8dae02b4053808d0dda1bd46cd893096eb190c49e8089011602343268939015218dc05686a50ab2168c31389510c0a195432b88d1013a22242b9846316ea15d43c981690a1a0a943f08a5b0dc20af43cf4db38a8a1a3a3f4cb4712a236cc37788d1013a2224302872b0b4615643f485749b6702b40548af10d49366e26e8d7309bd2fd605580a917e9364e1f98d9302e629aa6c9c78300e60fcc1a38307064a0e3c1c881f502e20854130843c8b031dd42c04d918b722daa6b7c3291bfe0c9a6b2c01901ad356e1da83b700f13286338814f0bfd159e2b38ca098e30bdc3bb41918be217a40c8816118e115062a186890d1615040b287ec9a83100c3d34d0f924a004c008801511b9342e3dc8d0385da1dba676c5550f861ab266ecdf905e61f3a662c06510ea1ce2661c91900260054008887a995b070430c868a98a3281467c89c69827112c687400b801635925d9c00b1a8129de0058d5a919b002c66148c5801632b245ec00b198902460058090811f002c047403d801600f2049c00b012500fe005803e9173002c628404180160102318c00b0c610f1600583c4916b002c53b4079801601e2456c64d0f3922a60ba8154914b0aa4149489982fa076a439c773016a1e743cf86db0dba112c0f682bd1bbd1fa63c9879d0f3e05a415285730a1a1f9c43987391b3e06643b980b506de1b6c36e852b03da0af418680870fd12246553888b8922220e277845886cb1abc128834d06c921962aa870909b110a62c5852b0b110d966488a5b04b20a843f0434d84461b72129c1b30d5109460fe81fb14e100ae1a783f317e500a61ff801f869e0caa007c0e502210036082832680170d94007800d0016007c44c8029069a0d2c46a85bd10f500a644c801f0b3a0d940158029001e0034005877d11aa16f42d1889119ba007200fcdbb003d093642f816f808a329c6fb84bc803f007c45e800f001a002c4648dbf11721cac39e88b08137185c348402d834a042200fc02d06ca003c006800b003e0d2443e4071891a15845d9406d895a166a017c0dd0659007e007800b001a36fc45c886d00da22b404d825310f601c4440801f0bba00bc014816f090a135c3b084da8137003c006800b005a22a41b2401f801e0034005824d10ca36fc45c806d115a003c006800b10da1bcc357842904a621ec4528aa707921b746df88b903f607f44458883003e088c1288a5b0fd6026c0668c130c1a1f82452c00f001600340168365114a2314454c34d10f922966df88b9001e) (ReplayFast.packedGroup 6 0x9ac4d286e513421bbc35486ad0c6e16743c6853d19de10bc35987a30b1e086c3e04cef888a1e2c16886e68f1b019c1e285530f2e1aa41d989930efe267c4d086af05ca10d43c689990ab233bc726853d0dcd33be53c89908dcb019c3bf899f0e921cf43a389a30dce1ac40e786e505d61d9c31887990d520ecc21a878d1c9a264c4cc8991197f156453c46e58e921d1c373878b0dca265c3848bf68f17019c0e78447088a1e5c1e281af18491b96033877f133e09ac4d2846d0b721d243a386e7039e1e2c3cc83b3078a10bc4c985530d521dbc31b81ad0dca1e8c3e0c32d1cb11e3633186670dcd163e31b80dd0b1e2dbc4cc478b8c0a189c72e426b8efa09ac71f877b8e7a268a080c101011d17460d580c484d71df42e889991c7e268c39f89a916c217443be8e531c7e268c4ce87bd0ef6265c38c85d30aaa1e34355876f0e861d0437381cd0f82019c135804e8ef71df42e88999134212343bd899f0de22c123c4c3e90f3d17462e88e530b9a164c24d849f0b2a1df471f89a30e7e26a43c587290e861b9c0828101132222e414887888f17394c2e68593093e16543be8e3f13461cfc4d487430e4e1b9c08281a5035626441cb878994d2264a2e8c0670efa2684729877b133e265c3788da10f121e2c2e88051197e066c72f859a8a5b14b46774e5f8efa1dec4cf86f11c7e268c357891f112e1d0c3a086e70db61acc0c28105091612244c88df914bd32fe3be8e3f1346394c3bd899f0d5e1ca43a18741110a1b9c36d86b3090a086c2cd8271020a32fc4ba4da18efa265c4d0877b133e1bc472986af1b4139762b98e5b8ab6266a72cc3e71321395e1f382f106393956079808e9ca71df471f89a30c6e1cfc728c79d1351393e05b89929c9b06b40d783269c9708dc5984e49817a0502723c23504e139163078e4193262b4c4ca45a18b422d02663c6af198d38fe3be8779134e1dec395899e9c771cac4d14e2f93260bc44c84e2b8a2a13f26fdc59f0c721a226f1c6030bf605dc0aa4dcf80e618d26dfc0c302a936ee0338bf50f4d29de033801114ed36ae30b860f141d35de59b86030bf605dc28d86349ae703ec2ca4d61846e0c920efc1dd03be05e402681329abf1abc7094d3d84361aca67fc67719bb127c2c94a8789222a1a663c48d0de21b6a64dc0670026005400888c8992312cc62dc4db09ba145c2404c0d858609ca5fac1ab15212e860268274972f01341394b95859e23125c8c1050b29231603388c491fb1bcc47e4b858ee63372128c02504a12dfe37b8a8c96ef00e46bb4b5f806e32425a6c0a119fd2d2e45d8c9a968f1c0462d4b458072357a5a1c34f1b55066e299819a914b07cc4524b3f8186358259ec46309a92bd603380130022005443c495580ce004c008801511c100b6061802c92a3019c57a48c5802623124a6ca450d2a282a4a4c34707fe0c924a2c2f1154525061f38ae2927b031c2bd493583762d2a498c45d08f524b62048324925303f41a5832880cf019c59e492580320552490c1f30429247623688d183f222262bd87bf818e0c1a2c6c23306490d761e88b5e815718542b940a989261632046c427085a0adc16c4067968e25440338b9712a9022e00d848081130ffc59840678116022404680670dcd029e3cf82bd0d65027606e8aca80cf0d744a6878112a2019c49680a9013a0eb40538925187a2c7448e86fd0e56252439e8b831289029e1a380a6813b02743c08951127a185c033892d015602a43df8925068e2e443cf47bf94d224a21aec067125a022c044808d0f7e22241ae86e6911302ac0548857987a11123f4c1091add1f066bc8d7309b901ae15082a5085901a628785090d21019e0338b77129a1bbc6dd4067813a24f45b0879d013a24f4034879f07ae24a41e7806b0116022404686370c7a24e42ff85fb02a613843e083250fd20e3c13b8a8f129213ec03347e98116022404682fd0dcd1f0610d86b3128a08fc42b84fb167d1ace35786dc8d2b167c66346938d5e1bcc5464069962e2492033c08900ce01a400b829102a901a6045806910ae054c149419b88be12b20a2c167084d02b600b8154813b02740a280ad0152022c044808d0ab2156c49a806b1272172c32d86a4813b066c302809c8baf1e840ca8588814f0fcc5fa409d968e254404e892d0d2a051405385d70baa24c42e58935015a1f0c62186370d65066e0cd8955013a24b45a389510f8602ac0548793073230f422140a78d2a0274496819b12aa05145a389510152029c0458089011a1a4c3e0894d0fd201ac71d89390c1e15d40638889026d1a5604e892d168e25440cd8955028a02b4054808b011202342ce86930f8225343f48e2f0b7224d43528e3b126224e4307855b0d2a22260458089011a36fa34ac0ad0152029c09b8135018e16445c28578813b2d1c4a881450d2a16742e585d5126a24c42ac87c910e602723e4c3a70c421e4a04ec1450d2a172c49a819b12aa1f2444488d1013a32cc59d87ea9113051434a85d51262172c49a859d033625545bb894d0f922d1c4a8810d0d06027444487d9101e21743ef81c712320cfc19a891d008e249449089450e16373a490c6f5091a38a425f4919874a0a8421648738c3e11ac2b94695833625545bb894d168e106c0a280ad0152029c03480670fd224d403586a50c6e1a5425d87a1124a)) (q (ReplayFast.packedGroup 6 0x4445c4f4d94ee040c25280409e773afc5194f1781860422369cf170da63d7c7a683cf1e763d6e59b85fa9e9b2cdc7a68a6d1eb53d7e4808b37079e102c2fd8f171e753cf63cf8a4292032cdc7a682d11e7a38344804f5d920218027adc0150022318c64d49258e5621da480c0150022240424043c78f321e041e38175124a12027acc1f904d93d1e0608f469ea70bc42ac8aa29e7f16e44fb4f2d899a145c24144c5898a116c23f46d39e5a006c79f8f530da63d640098151035e17f45e184f50e2611ea7acc2cd1eaf0a2c0fb4f55881610340094f53966e3b1c2fd4f51978e3d4279fc6cf0036120459b80751e7d3d463668f4f8f3e28c279fcf3f1e9b06bc0d385fc9e7f005c79f4f4b93aa3d264e6872b13a13d1e0b981549e8b29444fc8a090b4e288a5aeca0d14722d744fe4f43826604d40bc80d89ab7356c4c14f418ab2271a79fc1550c013cf659b86009e7718dc79cc7a11e553cde5158a031452307c4f94f35947628b43958a409e671ec43514f318e321c4423f4f2d8d9e3cb2797ca451e3a289a796cb371c193cae5a98a449e531b345184f278e5628b2792ca451416190c5124f199e32280a791ca1f0c8628125e3cbc714561adc5144f21947a2b5c51b4f1f941a38845134f1d8c2e15ca78dca090c86288a525ca4b14593c663218a1c9e2f1e046d04f158c2e2872789c6cf09013c463cf8ec89e1f1cd4786c2a50fd9374e4088dd29e1706ac0d283969e130694061810a8bcf1f0c2f34f078dde1aca782c5b50b46289c32d8a0c9e070d641834f018cce198c764c0131d91353e3e18d4e9dff0fec2224efd85da1c2c1394efb8f0226a277cc7410e8629da77bcb690ae6156c4ff4ef588e61364288c51108c13bce1028e46963f155458f4ef18ac218e42d485849ddf0834183413f827604fa776cc5d137d3bae7498a069dd303d41b54ee781fa172c2cc8add08222a42772c80702813b8e07e835106553b86170826c9dbf08cc76b4aa584762a9276ec4111db703e41954ed98b7a16e44b04ed78822225276ac1c3144d3b4e5ca86ea9da31c1c3754ecf820a0ff41964ecd87e60e42765c23b069e1c2c5fa8bb09d93004400a88d29d8f14f40d782d10025335e0de8cd69d8b0ff44a8834707f629dc1944ec38e8e1d2453b4ec190321f8a75fc72b14513af627d82929d770d245f94eb9802a0044009801c81e302c40784eb78e962e521dfc3bf03b532ee56983810c0a32ea6fbc4bd1bee130275ac399060d3ace1a48d609d631cac4fb4eaf868601140894ead8e5626325d7c343175d3aae183812d02f60772730c6611cc13aa63858d0a971316a432186170f262e2457c4ea78baa24a407e8c8d17aa20fc4a84ea58c1e17ba751c3bf077a01e2750c21b044a24a44db4e9f8bfe17ec0a58e9d89ea01e274dc3b918451eae3d58adc9d333a644af833512b53a661a0833b13593a5e4b6834113c935ae3568d6b0d4537ee3038dfa9d2b0e1c1c182f705f20e8c1d08a70895712ac3754e938e56280a146c28d00251e9621887a50d511da63b486a69d230ec41d7807887770eec1dc80789d1f1cac5054e8d8e56281a745c3f306493a264bf833f13b538d61528e349d0f1d043a180109d0b1ca4165874119c53a0e74089850dee28a2740c6ef0dfa261a033ca2f0dfa2632005c06700152ece0338bb2919b019c46648bd80ce22f2009c067002500460338010802b019c00a4bdf80ce2f7a318c0670c612cbe0338b2e878b019c1e248b580ce22d2027c067009d014603380509523019c548407980ce01e273fc2a5107939f613589a50f0628b273dc55d0abe297a73cc067071e0e44144814b00f12df61aa8b7c975316b45d44e7786aa323273ac7b115b9186e03380150c352f2e03386730cea2f2a739cb950659356e4da8225143d20460338d5a8ff315642d485750d1633840b1810f038a033c3fc88109a271a246898d369ce3164c2cd85cf020d338e033801519c52fd6033832917ea1baa737c5371cdb180c55885fb1cd705dc6df4c27835e309a734c019002e120403b82189ccf2e143f14e658b4e2d02149c72905960a4a731c0670026004400a886a9af708946bd4e6180ce13d403c8e5f8c5239760a385fe954b1c3c5524e5b82060cb2729c20718a936fe0d28dbe949b06bc5264bbf8b721bec5df4e3f82d21f826e9c14b072936860b08d47987a26a2677c6ef134132de3318cdc972f1c6c5cb4a8786762642526c1a70bfd1f061cf8dea82c31e9413589a50e961e8c4c8858f149a09ac4d28745134205843bf899f0dde1d2c3d189910d5e0f3c48f889711be0b4436d86e7090a06ac206859b132626641788aa7150d1e8e208840f0dcd1e361788a948f17089411381fe8bcf075c3554161934e0f3c13589a5123e225c168873f0e8a1d2c4d189a10dce100c2068411132a264c4c8839f05e229345518ad319ee0e0418b850f02c21f7c2f38d468d2f17bc2f481931ba5163e20184010dcd10be217858f0f32019c31886970dcb0bac223458f80ce10bc3cc86270c62266c17584470f1610fc34f83cf1522164c56d8998885f1dfc4cf826b134a1b944d086ef07661e5c4c9842f039e10c421b858f0f1a264469e83248f1b1dfc4cf86af05e20f9c3bb8cb71cb5163e31b853d172a0c9448a8990885f019c1d98993078a154c3cb877f133e) (q (ReplayFast.packedGroup 6 0x291c7ab823d02160c0c17e8eab1e721cac4df8a0b174625c278eca47145e280c78a8b689d0b23544368879012221dc01888431192024c04788d90d5e16d430b8f1d0d9a15742af82510fe715ec0b487928bb71b3c24084ff078e1e04796847f202a378423186ed2012406c38d8f330fe6176c5e38de103f21b3474245db8dda118c1e390150f023784367848109fe402480d847f0e363cb43f98f33203640246f086ed1d0a3cac2fd865d2042176c458502180263d5c11e901d0ab22f1c79a901d0b461b347e98cb31ede00943958c5d1a76251c519873717ca407e05387eca03b28144bf869313613a165e388b7127e28a44c28a3110ee280c5158e8d03c61e747098657016a0d345bb8b8c8fe70db42f1871f169e3a1446a887910ee00c441a8843119200743578f850b46156436686210aee07f43f180650fbe1ddc42d87f311222e1280dc1510cc217f280cc5a314093a365168a030b463a327abcf5700253cf64de89e707ba3cf280bc9e513760f742134f338cbe3cca80ac6cf166d404e12083249ed726844ba8a8d13213cc67b58594878f3cc41e34fd79fae282a7e7cfcf146d0f1e36783c6a02312145c6500f93e2280450f8c1f14413e067c08992a01b03e453b500b9f0a282a804c65b0bf5401e0728c86a00b28fc51c898f13fa270450686b71fb921a635b8b8d15ae1e7401c82bd0a5606643f288690cb23ece02e8996823b0c9408e832c9aaf3ecc6ab85b113d9400e4e283d713b1385e51e8a071c2e288279ccf39147940064628a7706553ffe061803c9997332c4eb4b5d947e28e435b8b5c9ffb275430b89ca9ff733347974ff9939e0f5c4f14ff3835a3fca7fbc3dd13853fd678d8a429fe706942fe4fbd9f7a2eac7f8cf971395383627c8e0c9fdf0a0c7f6c2dd056111f6178833908f93fae14681f6803f00f401f801e9fd3272c32189c69fcf13e432e85fa9fcb17fc300867317853f8e02e89f09fc32db44b64f879f0e28242d2896e9fbf19d410b8e06985b05d46164fdd891a35ea78ecd671e3a326a7edcc7d12753f6647689bc9faf185c5004fd5887e110c1b18bfa9d833b040ff4fd38aee05ac2b94fd185e226f27b4c0e916ed2fb65f68a091fa226f25f6cf6917da28344e089730ab2312a7b4cf69135502fe05f803c9fa336244b74fcf8c2e287a7e6c2cb0e513f2e4e68a69136d3f264e7891513713f1e10181f69f8b053c0474fc38bf63ea629b8bc29f4b270c1ee89aa9817073c676447d87ce29fa1e3cb2d078e3ea47d2871b00ea01dc289847d0c02302c7e0c01705253ea61e382171f521c247e08b371a013f063a18e870e822e5477c801319c62bd443b832d0d26343a774c32d064a3ba401e4fbf844a3c1a7dec9eb13b63eee5b089de9f531cf438e4f5d941628dc5a089fa9eb70f444df44cd864e0c9401e823d14ed0f1e7ae82170dda3ea45968f5b08fe133c26687090e36120459b80750c0236fc0d48fbb0f6e1ab43cc83c70f0210dc193842f1f713eee7d4847f1eba1c6c3c08e4e9f7328c451c898f170627027dbc781016d3ea67ae8fa91f6b2bc47954fb392c616b44b04fb184820cb2746c5770ab2280c7468a0a8b6f288c2db896e9f5b27541f389be9f532cb47ad4d17939a0f5c4f0447d9a2e11f428d85fa9f3f27541eb89e89ef327441eb89e49ebb085c5968e070e9a2cdc33a86731eb9318e339867518c53d9e00881549ec32cb43514cf993aa29044c689bf13d20ce41e88cf89ea31d344628a7706593ce644e8a2097a31c2423f46d39efe1e4c3958bd0842f1b3c10b86d30a36240638c8482842f1b3c10b42c385920b0c15842179f3e117448086d31e7222d410b87e985121ca210bcf3912021b4c45a83b90c5a189c28d84830e361c2426884cf1f3e116c22e801b08c63de43f483f5002a1e0429e82170c060e347d647e987723ea43768f511ec2105c00d8019080e07743c080d91ece0dac3f44f51879e0b241618f5105613ce6369851b09061c244808f9f08ba3ea41e784630dda3ce46bb86030c520e341c4807914e63eb47a8c1f91ea13ebe5068f8716d13eb63b182b09e7324047cf8fa9035e3ce41688fab8e8200527d4c40b081a3e9e3a580149f4b1c5438d847c9ef306bc7bc4cb19962280a7b0cf61082e06ac0d785989ec3101c2c9866d00263d827d1ca911f4319bc2c94f9f8da63e763678b2c9f3706ac53b4f9986d2111a480c6cf12013e162ac8f849f2f2d844e34f95867229fa7bbc01909f63dda7c9c62900f13e462ac8a0a9f1f29a44c84f7d812e3df27c6c9c701ca25727c5ca471f1302dc7a085729f0f16f42d189629f0b168c2b94f838356069c062808e9f030e7c4ca4cf993aa26fc51b8cf913193dfe4e68ad313c13df604c84189ef727544df89e9146e23b44c64c6399360054009801118c53de604b81a71786180a480c6d3166e2cb400c89010c0606bc168853d00293ce631b83cf1e713dde301890182ee069c0aa46d38d9e24043698b370e520e3430049018d9e24027bacc4500213dce4db833b12d13dc603b82928da71b3c3694f6395063d8c2fd4535802214d46f04f6f947a26fc51b8bc513193db62d18eb89263144c4984f6b9b7e17f2628c9b118a225fa010c021111d3da67a089c7189625727b3c12f063e04da7b2c09908253d8e5e1845d01253d8633680151ebf) (ReplayFast.packedGroup 6 0x2402258c6250c5201e417587c31d221a7434f85cb07e63e62257c6250c5201e414b86050d061c4c38a86ed095e231c487894f146e28f44c68a41148a27ec4f486b70f3a16e42ed857d171a0d3468c879f0912122c5a283e10f96333c69a80cb0ae912be37681dd0e2a1c4c312862900f21b0426787831332298c24284af0962006c04c82451a8e350c19680dd1bbe39f2531c60513321e4c1cc8d4714c5350e4d190050f3e40547ef4a639ae20e3c0a985f702a20aa4230838f050a0a0416f88b110f2024c440886d1dd21adc2468d7b1a1d133e3c187130c4a18a403c8605099e066c6a38a62981f1e7c4d44a638d9e303c3c94795971a1c467ef879e8d9f180c0a982850502010425282aa899f189431480790e2a07742c9859b0b96133c0d582d1082e29dc08183230da2408c531803c899f0dac3028d7102a617dc59f832508c200f459c8c06890728d45c68a3a855700540a8860283bb1b3c0ee851b042e1c2424142178e221de40ee82ab0e22085c3ca84ce9a0b3e1450244cf8d9e077428d82ab0e2234143138d430906133c2c9860509061c6c7c54d058d9e2cdc0ee851b09020aac388860302a222d43f483b90c4e112424184cf096a350c302821708c61bb43c08593071e0a0400a851f135226945238bc70f3a3c6479186cd1e0e239436d803703ca3e1468285728e23077428d87110d9e077428d84810032120c2678f2d166e0aac6bb86030c5235347558155033a1ec43554eab83ba146c36784810556353459b860302a21d2c8164d4d83ba146c3678481055635dc3148b370c06006424184cf1e5a35340aa819d0ebe1aaa6a6cd4d03ba146c3678b37055635dc31480790fd2120c2678f2d0c0a085c231871b1d563a442f382eb0f863e1c21f903f068e402c62e8b69141225fc5028fbf140540fe8058e3b16d2280a755c1dd0a361b3c241871b1a9a2cdc24082ab1aee18a403c87e90c06054400d84cf1e5a181410b84631e5640fc408838f05520b7c3af86ab03b23aac80ec34b06493aae79a8eab1f0a407281fc3c7201535360ee851b0d9e0aac24184cf1a86164a16fc2df0489313e6278cca8d3b18a434f869d1a9a01e281cc97f140a281c5e289b0a04b3ee45034ffb8f860bac7488443087e075c1b44fb99f0a28ea7d7cad70dc212344fb4f9d8d5e01727adcf5b13a93e2681d8a1c98af010401e859892030bac74882b087273a441c942ab8556077428d87118e222402268c9cb15a6277a16fc2c720490aae7c4821703ba0aac45a8f9d09a240e416f86270c5a116c31b851b0c0a1bb43678483099e1c2438d8c571f5e1e745214faf8c6e1e7431b8a2713d62dec4b98a591f71315e3dc83c5088610fc62b81230b2d2a261dc8a8889a33e240ee82ab0c4e22d42fa851b0c0a085c2684f899f5e3e72268ca4708c61b3c241871b1ae21e047c442ab855618dc268866f0d9e31522f9c5b913e913462688f9d0c6e17cc7d7c6730cea40b22f9ca4708c63fea268c2ab0d9e197c7da42ab9f3a006c00c81dd0be618dc28d821708c629cc29e8fcd206e40e400a8675035a068c81f829300e60aac15384d10c693e2e23187811f152fb67d78a4289a30a4c039875f0e7a1dfc3c084430906036426784d10e3604bc122832d17d940fe52386750c6e0a2445a8ffaa017402c5204f9d9f3a077281ecf1920771cac51050398cda19c400a50378cba198400a4eb19d6227ca81ac617136940ce30b8a209fdb0e3c15f843e90f73a447f6807888bb0b9422141dd83ba117443d85faa0630bb41a7843ca05f1cac7cf47698ed21a926c2c8e9141121ee0ee845d1a0240bc6c2878110f536160ee845d1b0a3404817c673205b1d3400a502b941615647ae502585820ac27f6c2811fd93f964de83dd13cd3d8e4f084bb136d3c4e2dc89f09c1b27dc5198a071e7e2dca6f0c72b0f223cfc2bd4a5394a60cd419c897a9b0b077422e85f90d9e3ed2631c72b1e292f46140838e90f718dc72845f99a0238347e68014878f38ec4cf423d8dbe1dc473241dd90f6085c1e381dd1e2608f42fc8d8490f707741e3821717fe3c4c0ee83c7042e1cfc31b887b0a2639e243dcde1204908f6300838b0e5107760ee863710f608f472841dd97a20f1c0ee86cf047a085c3769029050a0e3c1578c630436408a739ce3b134d318e5e386dd134109a6119832504d207da43dc3c71fca05440ee8fc30ce614863a6801283bb0f1c7b186370a42378481283c70d9e085c7b185211bc208f4300814b0126024401d803d1a0218dc337865f003a318c3d487991ce60ecc23f80d911ba36240ee84cf10f53fee3ce8ffaa05317ec2ff8513029601e2813c9bb07ba2792789c5fb0a263c4a812c79d11a52f463678bd0a0470a140fb50218f86310a80acc1f1e713f7e4f183dd13713ce64ec8b17135d21ee097887a9e3b0a441cb4eab936e2c5c4f04e8598ba0f745d1c9e10e56279211ecf9d047a133c367847e8bb728dc5058a3d183e27ea11ec6cf08fe1c64367847f0e121b3c1e3847f202a1bb42ed871b047a2e8a62ac79d1e552e8e3c084631bc2120427f8e85169e3cac57885fa898b3154009423d8d9e085c1e390150dda118c3c08de1090213fc2ed847f0e363a145a78bc709a213145368fdf1f42004c145838f0bf62e8c0fc823c97471b3478e423d875a3c7431b83990026))))) (q (q (q (ReplayFast.packedGroup 6 0xecc3cc4f999f3226827dfc5d51f5f06740b881d89f4f15542e386a29f3300245e386ed0bc63e6420d897511be225c48f8b8d069a2f1468c879d0a561e7c0cc8b45010e333c420877707e202dc17c868316ee1fd27ccc0090dda2b5c3cf82bd0f3a2e342958037178e178c4cf8ab3123e25d44ca8b45178a34641eb872d104620bc66787771f270bec00284eb0e4a3e2e39782b89eaf0ae43924f558f3a1b6c68c879f0a56066466a87f49e730fcc1c74f2d930a2a344db4f1781ba0452789c49b00813ba6762843e9d573b141934e598aa601e26fec5b91389373e34185e092af0cfc1a089569b8734744c94d7d9b3217fa6a6c9090999344607a803c97f31ae436d4a638b3613242ca43138b5a12341898bf88013298c3c180089893023c4708091068e40023e9c1490bfd002600489a48da31f5c43186d08013002438987150dda1f4c4c98c49134225d43cf83cf07d60f5c48f8897132e26544cc848d0b5a01746598bf90dc21ae406e821b16be0cac070835112b131264d0897518d638bc72c8a7f132129b63f786bb1af91f4e4d087d30afa178c4c980b70d0638044ba879f14da265a586c34312b129b61f483eb123e237c4ac85c5008a1e743fa8a99091612fa530c2231a211f4e7c789cf1c5e31ac4bc89ab044a0c6406e879d161a1b82368c4bd097e14142a3453584360c921b8c3a107460dc46548c848a4325e419c89aa898b3f94521424794da27ea00ec7130e2a002426286d10f0614842058409081a091c3e986e7003a19cc53081f68a43381c33986750a4219cc33a874d0a6a3532536c61713e11f4e29a8a82803b1f4c00a8d0f15ea338c53b88b11102010435b8ab11fba00723e9c7d314d9131600486d10f0613142a1874d0e96370c62483f91c0e17d433a839700260a526e1c74b1af610347aa874d052a38c47d3887c9af70e442fa8e06898b01dc3ca865f1c0e1d34206874b098a2d8c6a6c01510f9351e4fd848d141500263bf80089a87101c20280129a6b126c23044f38bfe17ec0a584f300f130460a98a831ae20e4430185430306303e28a8634976f0544005cd7100152e9e2a184d296bb0ebc60390228017002c1c844d38d52134c35340098012298e3c189a880132bc400448f183060e52436c0110c3500263c18008896315645d4400980121d0c3a087130e2a1bb4258886d02a217fc30184f5134e18143c983991b4239e2436caf5118a004c00a8a7700223ae44368881091a23c2480c5431d3d23c63cf86e1079e0894434c32d11b920ce25685928ed30b4460845438c4a3e4a267c5cb0bcd12c638982da895f1d043a1806d02a2180c0cd85930b3603ec2f042db8e8230f416d44838336166a16dc7431b8601b600a8a7700d9002616d871313fa1c5451f8009148628e431b8f05090628346668b40890728e4376898f0d6e290c782834d148a244c46589530c6e0db432d8a2717ce150c30b87930d161ccc2a081bb1cfd11761fa845c85b72bc400441078fd620a416d40098e261bb408384b10f0626a425781070e261c543768009146a262c51d8bc5137a0fcc51d8a3509062b5c1c6c4850436164c77185e0801312bc08387130e2a077437680090bf6066c1c685930b3603f42f0438d8dda041c38987151ede077425780090bfe17ec0cd8a830b26166c2f081250da2049c1c6876b07321e4c7e786170ed10e360a883f5071a091c26747d389ee024a2edc4f70029002600483f3191e17842ed85928f2b01dc6e740098c0a1a747b787930f3e0f3c1cc839102ee18d403b84ff00111a762da8f1280130f3c302879307320e3c478839102a217dc0a9869d180e3d5c28f89a10ed2268c1e786050f260e641c782770d6e2e3456b879d0e4a00e424282bd0c92114c004859a8ed3260c5108bc513691a7614a809108c2176e24289a1171a268a257c6ed0e26041c25784b18f0626a44cc8b61201d12be08387130e2a1bb425885fb09c2066c3c1836d0b36164c2ce85e101fa26a43cf8fdf1ede1e740cc90270d6e3ce45c68ad70e4a00e424584891ab60af40f5829d04fa2b344138087095e1f4a258c1070e261c540ee86ed0f0626a42588c3d18920e441c781770c6a01dc1658295180e2e9a258c4b1146a262c51d8bc5137912c66248f6f0f3e1e744d183cf1fbe066435b8f390f2a1cc456b8039090a122c2448d5b057a166c2df8009959a2edc2f18391071e17dc13b84610e4a00f427581e310b61f5c00484af9bf2248a16fc391072a0b2414a4107895e1c4c38a8107096240842a985ff02960b7c03c44b1895e1c4c3768783201213842be868306da178c4d489a313421e7c434879d00f6253c35b8ad7171a1c94399852b057219644198826820f12bc3898715020e1e0c60783cf09621bb48028b5d0436176a258c6ed0f3e12c42ed821b0d3a28dc51989e3140a1ccc39887c907c20f7c6598b4a8d3b2b5c7d78a068bb70c94196836b024e048c3b444b18f3e3f7c81c901513762c5c4f241078f0612bc2ff81510e2640240cd8a830e2a1bb42cd85930b960dac08386d10962086c192838d080a133e0fb8a7709ee00f2258c9a315ae26821e6c2af079912be312862900f21c5425784b105bf1e0c6a382eb0f863a447fd84431bfa073c6b8838f1e2e0a1415482df065912c63c186250c5201e438987150962164c0cd86cf0da2) (ReplayFast.packedGroup 6 0x408c0a8828f1f5540563a083f507ee21b25d3cba70cc219743a1886c974f15546828ea30f861bb45d382eb0e821d0c43681cf16b62a344de461b93ce186c3ce468d94b615140dd868c8c3729040ee86370c3613d42a8851d1a0a18147fa90150c0629cc811cb4f02a6235230dca410c36288c30b8a73187a39e230dc6370c362eac4e94a7395a6274a30dc81114e62a0c71e85fb11aa13e41488743072a054430d4a738a860a245398e31072a23542fb8b4ea02b13ec69a4fb988aa0c3618687769eab1cd439b80a7201d3be605080a308553ba63c089a09c7f00446714e1f8a461b6a68fccf1190923d642e85448d0f18843e2436f9fb606762da893a80c71e74004836f0e3a067403142ff879e0bfc7fc419d8c6e067431b87811b4202dc4c982ff9d360bfa15bc1c30b8601a20e3c781123d018e0e3863700120dbc38e84b50dda018c4a189031176261c51b88f5143e3f3c79186470c9216d43c987350e6e1a1c5a8825906720d0c4dc8d1f12d509663cf82b7057a09625a8c1fb0d9615ec2b9816916a11a1e48189430fd61a1c5a548f58c6e387c47a89e29c3f15543e187630e821d0c3cf8af5079e073c2218e1d9bb61aa2682c1dd1ff523d620d88f515d61c4247ac7371176240c4a18a050caa23d459d8fb891eb11bc30f8d0480c7071c004871d096a1bb4031889311b6246c4c68e1d1306191c32485b50c2e1cd4053873714b61fac80788f50fc2367642e8d9c9c3b1a0c48d86ed0bc6346a575c5c715d632a60828ef880c738fc0e3863700121c743768063067e0ce41a18ca91e4a26fc68f89709953401439b809b0e6a1abc7cc8ab3096a178c61c88f58c8e19242da86170fd6337c3c9868790ba05940fec5450d21018e37690050d5e3e6455984b511ea3ba44a78f2513d228942be86470c9216d470e8a5b0fd61fbc02f806303fa0a843ec88510d9a097c12c8ca908d2012410d8225199e0d944df89a701920d1c2ba83290d0e387a774c09b0e6e1bb425a85e31c3a30e26a6c347093e126c7628d4c9c3b40143578f991566190c32386491eaa38743f748f58dda1abc7cc8ab3096a3ba44a788f514493ba6774809b814a028449d85b501353ba637684b51dd1403e323864914b61f847f5c61d1f6f0e9c3c94ee98e6e1abc7cc8ab30bc623d461c4e3f80121c742aa81c70d5e18dc1b782171f6e3fec7748e3f201e3fac3cf500f8dda1f0c75187630e821d0c5468c9b137e073c5ad500584461aca7f5c3cf1f3e39e64088e789fbf11bc287900a9dd31554774833f068624ac7ef89169dd3028c04f86ed04ba08944918feb12561f0c1a38ea30ec61d047744feb814602847f5842a974f01e40ea8ba69ff713d4312851c9fd7028c05083cf07ae10b44938399071e2ffc1c8828902a6150c71e8842828b0e9c0a287929f6f247c4d38e3f8dda38fa7ccc039006e1b7a71fc5e30d06346e39b8c398f3e24663578735014e2acc0cc86b30db600dc2958fb90fe9071e31b800906de1c745148985038e067448c8fb71399246617f8289077229cc718887710932ffc3a08743072a069c00942ff916a3a7a0cec6270f6e15543cc84d30d4605ec2ea85ff0bf6067427a83c503b1071e517878511fe24fc45b86ed18721dc442481c7143a3c5432386490b6a1e4c2b9857514b60a942868e3e838f212435d86b90ee2178c40982ff038d2126159879f079e0fa41ef83ed139a27844db8a6b068e05443a0900085ff18dc28f879f196614ac1e78a030dc2171c10d8225136e164c72d8aeb064a126c020810505fe3faa409c1990f3d071e2aa868311fe24fc45b8637096a1fd43f787e50b46346c42487cf1026017c03184710aee03244b481c70baa179c4f0833f123130e63768f99143a3c5478c86470c921e4c15288ff127e22dc68c86dd04463a8461c89689fbf17542f34f998bc61bb425a88b7127e23fc3418f990f3d346e47f893f116e168c7dc861f1a353e660cc8d190dba1b6c111852b168a1fd44238ccf0b462ddc2488777016a2d9c7ef85769c3b2144654436f86de1e72490c2a912410fc63e48e1c86df0dbc519800914563e645e3878107e123d63cf833f0c92191c1ef8d191eaa1fbc0fe82a1054a1f7412f88f500910fc651e89890dda029c2f183f10f3d3ee632b85a314b61f847c9c6211f253d563248cd487e31cdc45f8907128e0fc47aa86210b463e4e6d787929953001c10f84950dbd0fc645f8907128e1b6c7aa8d6308de187c7dc436f9f3200241b78a290e561e0451b436f9f32002438e86ed06de0fc46544ead8f022632654c7811d5921067838b8d0f3e2c5c29583df0332021c3f7881f10a208ac22a81ed0eed0fc65e384b507e115fe6548453092a13ac417884e87e31e043cf8b8d15663c1c10f822504461e742bf841b200a06642958225044600dc04387ef108221441f88455201e1dda2bfc5e3200a06642958037168a1fbc42884550eee3fec3968f9288ab14ac2bf84550929403e17c837916be114c54750058e56253a7fdc36d205d3e4e41788231f250dbe7cc87810012261438e86ed0bc612d41b74fe58f863a360eb8b1e86df28bc47f893f116e2f1c3ce8b8d069a2f1468c879f0a562d140cc8847199e1fbc3bb88511d1a0bec5bb836f113a1fd2746ca2f000a02d424a857d1b6a3a347efc61f08e13e667cc89a29fbb)) (q (ReplayFast.packedGroup 6 0x1e4c7aa846d1cc237820b8c68302e10a1615e81e50a56358c1428cf484ff2f1c12583bd0c421cd43958791128e22fc51989f713a21f7c3f18919014e2a5c410881904fe07fc17b837e877b1cac59c86d313ee3cfc1ac846d11110a3615e81e51ac62d14142cccf1fa507de5418077076a08341588285050207da141c7db10be011c6fb41718bc605c20fbc5ff0bf605442ed809309f905c639589471a3628ca0a4c1710bfd051e00481f7133e07dc2e8828304ca18dc00483bd1e320a342ff85fb09ea01e40a381491f7a21da146c06300121c6c5178265077a3c547bf83590f260e641468fc109ea066c2fb807903023af4062428d8e36099443b82050e820c1c256818105190ef60ee8ffb0a8601e414387d310ed0a1e72f8fbc83ef0a0c0ee80630e36092c37681f713f628dc3578e370b720a8c236894f121e231c38f8287144a410463c8fd319390a1e4fd8a370d5e38dc151894f118e1c7c7fd904700f2143c0ad8c9c83ef174414182650c6e018c38d824b0dda07dc1de82870c0a3a7430b88d890f3029c3f58d0c850f1e4c1528286877b09940ee86371ff6150c03c87d30c6e397443e41f78506174431b8063077a07dc43c8e9d8bfe17ec0a48e9c90f31bb438d87bf04ca18dc12588d90c8e192430b86ed04961c6c13288d919e21e4c1cc82a50e6a21e43a084ad051a397672e8fbd8e8240ba46cc69d143e27c4459893b11f62364357873508da078c54b873703fe205440d8fd30fcd1efe7fe8ff90f2507de031871b0ba20a0c1de869d04ca18dc376860503ee1e4c1cc82a50e6a3fe456983a30f7e190c32386491f8213d40cd85f700f206040628ebd1e4624cc45588f3203d3af607b88d18bc2164a3dfca1f13e2277c357846d06b2234454b476383f21efa132c01b1d7907de2e886050f261bb4031871b05060ef47fc83a30e6a0a941cc86372092191c3248879040a1d04256828d02ee0604183860304ca1c9c0fb428d8e8201e427a87290ebe1d8c146879f0c060f3c6df8fd515863ef243cc8790062210c41a901ea0931a744f888b3127623ec46c846d0fbe078c65285729ff31cd434e89c51396227c4738927139e11b47aa857b1cc305a473f43bd83ba18dc38d824b0dda3fec2a180791c7a0ef431b854303ba3fec03c871b1cc21d7c3b086a30d52074e0e985de9cc3150c8048fe70bfe39840ba81711fde2eac3a189549fdf1f0c56043bd82b618dc4e2889f124e273c23686af0e6a1b3415187e7103607fc0f187d310d50a0e2e886370012018c1418a2f1fde002451783bd133d3fbe4cf89cd05d201cc1068fef1ece2eac4f04fef8c0a2ce47bf8fc786b21f0c5608c39060e39e406b4f7589f62a7c23042878f261cd44ce86470c92264c1d189a1123e225c46f901e850701cc2e8863700c61c6c1418795050e3c94478c5ff0bf636fc241428780c61e5471e8073050e412c7f7428785d20a1c10183990f263ff4534903504663f1a1dec7951c7a018c174904b11e23ff4822828704063f1c11983bd17dd23c61068b390406024447842838ba218dc03182831eea269c4ea8f67175627a27bac2830ba200240318f750f093fbe0478d8e8407080c14382b09eeb18dc7fc8f67841a0ba4039807706b21f0c7518f6718723fbc1838f7501ad3fe631b8e3d0d061bb42f1904b20920a1c7e3821b0f3e1acc7fc504b8bfe053c743504990f2210c68d42838012181414187849cf3073c7434c3986c6075c22342838bc61bb4031824b0e36174414b8683208e08341748b391cf20ac4141874118720052823c8c7121e28dc4fd86af0b7211b471b8573208320540f286b29cf3083434182e900e60a5c31b85e316720ac4143828311e239e430184f9002230e67b38c39207f273c56989e29ecf1f0c0e78ac098733a7c7b3846d1aaa30e274fce9f13893d9e6fe85b91d3f2b4c4ec4e79829e1d047b348f190d6023c049803b007e2b4c136835912a9174600488f100c617444cf4ad189ea2d3a2e8ca2f0c6e410c813902d1e2a3c643c983991d3e3774148828f10ee054c3018ad10ba213d40c0807891e318dc031871b207e23c42578f2291e31bb40318637207e410473c88f11d3d411630b88d891e318dc82188f105220a3c822863509ea180c0a9887ca08b06040a5860309f221f42e8cc110ba20042478c8f1208a18d2478c14b11e139e631b8e79208713ec3a08743055539e63b18e789eb306041834e798d5e018c38d863720860d641d68ddd05220a3c73c84f51626220401d803f1eb238da73cce79079e0fdc3a08f10a0871bb4031903f0c6e41046e9828f052240fc37680630d5e3e6455986372082411c27a86030e82410a823c0790e4e052c3014dd39ba6411627a8728a087054c0a88d671936210c7aa88e09ba7374c03c50418f2a409c71e8a8313420a2443e8d3d1f8d40fe31b800900c640b43c2503984363c1a817c743002540b681389009ff7154c7fd5027876a0ba4144820d0561408e0a585fe8c3732b434487e10a46217c346406380c6186c80ac7811349186e0318009145a290430d8c529f570334088461b8c3600243c243f187be0fc230dc61b0f392e9e1a383248c37018c51a8009145a262c520871d0d5e186c5d38a230e6e3eac4e986ed0e6a252c48588c30c8e19248028a5b19e21f827d5c3ad202a39e4535838f09ea) (q (ReplayFast.packedGroup 6 0x2d543e3420380c60e2c1c680090f8618942a18ea305d6176c38d8c3900a2080c79545db871a150c17586251d461f0c031838b13ae00245188a390d5e1bb438e85550bb6075c34f804f042e2a7c26b45db8d562d6c2e389c1199a29e21dcc48516010e2e03189a9071a0eb40318a4500120ee4031838d075a2914004838b0f2a176a3dfc9fd123a38da2edc38d0012018c51887370c0a1cac51f87350836176c3c946cf842a07cc6e945db86da232c4a9883d2086056c2ed8078871729141c58b528ad711a42b5877705f20bdc3e3461b8fbe1f843f5885f037607f21c6c38d00c63bea279c6db0a56186a1c6c063001228c41c684f30d9e29143958a3f1c7a2a0c4698dd11f791b3e522872b147e410c4d488110bb714545a78b1311a50e361c684f38012018c5188a4513d6275c39b873516a60e7c3958ad314721abc52188cb12a6178c3e486170fbe1f8c5138807103213cc38e89fd049638dc0ff800305ee079c1bf838507aa050a279c85513d61abc48988cb0dda178c38d898f11da27045758a0d199a384c55382f905ee13bc3e38469098b124422c438d8012018c1c68a4507732d4c5418e3d11a60a44424438d948a27ac3028f2b15a6275c1c5904307723ef41c688d309f22c4a22ac28907290ee60a88391072a06ac14888d3018a180c0c08c0e871b3ef476488d3051e38c21c5c54305121d043a18ec902a20e52164c1af195d0a1e16483908407150c1768203050e3fbc0558f771cf200fa1c4c9d314f226f216dc781132909a6811807882e300546b341479d220fd422140ab86b20834136406395e2018c38d8147015605c413489d317561e7c53489e7079e0b6c4de8075069e17fc6df832684d3018c38d8147015605c4134879d02e23fd42ff85fb03361e7c1e78389098a1ee41d982ed1fa90e2673b88d084d3051c54180ab00c61edc2ff879907160e241d983b909e623541348f3c82e327e451a862b116a189c3cf83cf071a0b6c4e981710bea19b43388a8910d90e3678d8d8482e318ac1dd88b505d2189c1e78171098a1ee47ea800a82e339dc6b8838f0bc217dc367859281572bc405580630e3600243768171071a28ac4f98a2911fe24fc5e385e315ae2e3479b805d0f3a1e7c7e5821b057a121429583cf0332345c2c98ee31b9e1fd21c6c6ed06da28ac4f98a29127e2f1c2f18ad7171a1e743cf82bd0a5612245a28823105e2d2414e82b882e3051c77480ab0dda0024031871b178e092c1c684550bc63e643ce81710b72210222ac0ab0fa6051a1c6c0ab071a1bb4031871b13ee271456b879f14d2086c1e79003166226ba1c6c1471dd21e740a386ed0012018c38d80ab071a2f1c38d824b0dda178c22a87bf0bb521062368d548f7f1bb4125871b08aa178c3db8781204617fc3cc815107320ecc1dd83890aa61aa435181b303b204942ce85cb1c66293c80b83bd1f3205c222ac8a711de27dc3df872f08a91efe49788ef0f6e1e641d9884113b10e365e3824b0bc6181445a8627052e1efc43c8a2914563cdc7e5879f15ae1b6c1e7838d1a2d21e61258ee90f3a1a745598f9908aa11b471b85731f322acc82047bf978e0db43df893f145227cc5158a1d0f3e2b5c36d879d0c8e0af42448b451067208c41782b916911efe77487bf0f391f4e3c089a28f7f2acc7cc84550bb71a747cc846d1aaa1e040b889a288ab1a7449789f713e21e7c5c68ad70c86191c324872d057a1f5c3f587df10a6125422a84691fa517461dd879881571e740559015028d0b6e1e783d707ce279c3df89bc815700240a3806301560b6a17fc34f0b1a242400f42db8f02267a055c6ed0e3602ac31b82db1e46189c3db81dd0f320f1417f879e85b71bb438d85db1f3a1e044cc40ab9dd218dc35785d11f322acc2be85e305b6176c3cf86db0d66066415e852b0fa611b471b8d5503ca0a8c52d8ccf01551f4e49d87f48f7f0f141a78dca8bb71e044cb42db8c4e1edc7f387991c7a17fc25681750b360b6c6df45d18b3a1a743138fe71c7a20ca275c167011912be6938992877b029404f8933091a12fa143c1dd04fd0a1639b8d1e84ff0bb41ac87c31d4610fa0eec5531a09051e3ce8009028e28b45208c53028e26940a380091186242c4a58a2d14820ef44e98285144618dc13f826503b90a1639a8737050d07760ee8543050909fe0a383bd148218dc031871b00e609fc7fa879511e109fe0318637041a0ba403989d304fe3d9c5d589e6877b051c4d280630e36051c31b902d095e3fd2143c6471a3e1e7a142cffb00f20a1c3e988d484ff181459c8ad31f8e279a0b8cad7171a1e7c15e852b168a12240cc87ef104620bc40e8b4903d608ac1f38f8a828f051c0048bc700c61c6c37685e302e222dc49f88ff145227cc5158a2f15ae2e3460f879f057a14ac2448199168a1fd4411882f0c2e1e4c399873106e213ac7ab41718012051c5e380630e361bb42f1817104fe231c487894f146e28f44fd89d515ae2e343cf8e3708da1cb42dc872f05090a362dc89d884ff38ec39a827f0d3a1efc81d86470c9233c43958acd128e241c43c8a3284ff1cac3418bc713ee38dc0fc82a304fd05c60a38009178e018c38d86ed02e2231c487894f146e28f44fd8ad7171a1e7c71b846d0e5a16e4397828c82e31cd41b681710d3a40ec3958617159a251c4838a3313ee) (ReplayFast.packedGroup 6 0x3a3c463890f146e27a4512898d1fbe26fc5b78cad069a1cbc55380eb0fd9242618f81270e361bb400488f1018622d45e38e090f02242451fcf2d145124260048e090dda23863958a37131a1fe654689be863f049c25a86ed00121d7c2b888f100da22d418f86370f021fe218fc1270e3612d4376800911e201b406188b51c121e0447041278dda00243af857100da030c45a8bc7024e0c7c31b8e0911b1049e37688b5001201b426988f1178e1e0409345818dbe1604551858905e60bd4484491d88123d42484c0eb16ed23c6004890911e12466009801510ed242633a86730d1923c606180091c0e102c206874b0dcd1a1623685590e5e3f4c1c544d3945628cc51089f7140e3834246846d177e1a14812406d8cde134c03647f9978e28ac5198a3d13ca288450388d50e6a1fe45b3431f863e27ca470ca47178e28ac5198a3d128e22fc4f28a21131226ec50388d5066a1cd45b38737044a1fe436f858306361f241ec8d62824f05547eb872b024d236651489f3140626dc246855909621b7c188877691ab40cc51e41558e5627ec236900a818700240618155115319cc33a87810d1b1d3437344d394c61d2c703874d1f35120e33a81d2863f28a45b98a0283c3273c4e389c51e822d020e9c74d15ea004c00880151d7222047ce887682ab0024061878111a901b6337874b1c0e1d3418f806c8187030c45a80090d1a197c0aa871b029218143698cf90e96120a0a4c5550cbe134c79985d5029207820aac00901861a3445486ed02aa28dc51789fb1f3a282a0aac0090d1a197c45a86d30c0a17fc00488b501861a3445486d30c0a197c3a58e070ec21d340d38f330d5200440e981549153197c56e831f1f461d2c3a685c700d91a3645a8bc700121bb427988c7121e253c51b8a2f13aa289451e868d10fa049c2ac871b0eee2a9c4c682f7069a1cbc3a58cd5030a219e3a68c9a8d1b19bc703874b0e9a0c7c64d45718b3a291c7d0866f1b761652241ce0706df1d342088c9a863f19bc0d581a70906180a061c8b5178e00243d487b1018618dc3378a4709e621f41b788c7121e28dc51789e913aa289451e85591fbe32b43bb858505ee0be424887cf0e5e1f8a061c8b500121ea43d88bc70dda13cc463890f129e28dc51789e913aa289451e85b50e5a030c43e85590eee2a9c17b8e07079e049c25a871b131a0cfc1a6872f1b6233543f086450376217c6d94127946e01744fd40c3916a00243d487b109e628f43768a2f0e5a28942da89e9146e253c48788c7024e23645e385ff0bf6381c24181a701ba36fc0618f471152056c34684b50e3633e44c680fd081e0c7c19f834d0e5e25c464d83070386147c0fc81110c3615c4366468d945e1bb438e89fb03362a5c2c981f90bc20d7c18344f38da63c543959032824f22d400487a90f622f1c37686050da6231c487894f146e28bc4f489d5144a28f439681271416402c2ac846d08d21ddc55389fb05ee0be438d85db0f96263442e834d0e5e1a343228cd4824f22d400487a90c0a1ec43698a3d0dda28bc3968a250b6a27a451b894f121e231c46c8bc71c0e0f3c09384b50e36298c67c898d01ba03f419f8e35069a25c427981c31f56186a093ca250b6a27545178a37121e231c376871d10ce092c2368a970e5e15ec2b981f9018e1dd440a81e504f61b7c1bf84850732166c2c98307024e178246cc00911ab0584703448394c6120a469c1d50d5123461b18444916b1cfc00445f989f617e2453c9fb048e3a7a444c68b09a121f65058fd713b62b4c4e3487990d62b4c47048679d3e27ea424c0f700791fe663e88e50e6e2a9c68947bf8b16124452f83188d3f031c75a456b944a170c4b8438d8b7a25a2118c2311dc10e2e03288670c45080e4ae895f15a625c20eec6250a9e1a8a031c3b307ea3f541c8400980c626a43c0800900c628c451c86af14862914101871b13fa0e3451381dd0b7e185c2368e370f2615ec0fc8399018e3c0c4d441dd80c6080c38d89fd001228c4522838d0e6a077431b89eb1486289c2df8a451196254c30b8cad08da2dec39b87e31e5e15ec3fd82178abe033a101c063148a077400482170406289c4eb86170d3e1e4a10bc063131e29141c5838d144e077431b800900c628c451c86af14861bb47828617042e1cac3458a3f13520eb4613856b02a63dd47de88d28ad70eb4613841b0c6e3b341c889c1079e0fd419c82251d920c6c33681890ff228321c6c0630012291410181dc8717002438e84b500c629140ee8a311472290c37689eb0e6e0e2c51386370d5e232c4a98f050e6a185c65686890fc2217c70f854487172914101c65d0cc23b243a18b5283bb018c77d80630716275c522838d001228c451c86af1486077451385b50c2e1e4c3df89a883bb018c4d480630012178c1c68a450716275c101856b1e5607747b38ea300f207547f7456b8f8628c451c86af1486244c46589530dda1c74269855503ae1a8c4b985c7141a33343bb87350e6e0bdc2b58bed1b6a11a406687d38bb61f7a2b5c6af0eee0bdc17c87350c421f7c42a856b0f8e1cac448420380c626a430280630716275c522838d001228c451c86af1486080c51385b50f261efe1cc869f0e360d643df469f944e1bb45218cf1146228e435787351196254c1d087df0b6a244c4c78b511e5211a468c85db994a)))) (q (q (ReplayFast.packedGroup 6 0xb141774de393be12ec4da4de1820a29da631c79318c623526e9c6f1152d37465d189e892db25b439589689b9f0b1c166838e9b8b0c5c6438ff69b67180c71585fe9b273c5c2cd4d61880a3582198c33112e92b4659f8602953703f454d417b888a10fc0bd81da929b03744a648f991f22872148c2910e861d040098151072a2b4440842df902201e40a582de9b1f1d2c64d4b9b918a29dc5cd8d0e9b0b35c414a4bf989222fe26bdc3d916ed359e33a8d5f881a1e9a0f0c40d02a23c7404a867503c2355e27d82aa9a4f1cdc3f148c381d63da20aac26b02aa290c4e989a51fea1e0c5238a2d11861e0452048c3941215646598a231216252c46187a118f20a120aacd2704d6049e09387b302aa1e9a693c26b1a4e274a6aac27504e20b041244d2793ce288c4d287811a5229025b6c96916da26da576c7bd0e3215545764d1f92e62db44e048818022005400988809a3717540e686a6987717542aa8c3a9a2715542ea8f329a0b008c68243138dea0c4a217c7bb085d34362e28eae98fb156c75243b7876e364a1b2c6f306c931a663e8c689a0b31f4689454198fa150218fc6f7063d018e1708062885f1e0421744cd868e13322b8c89f0ae1041e0518106902b009440a4cf987ea3fb2671c6ef014d1be637c8dec99ab1bcc8024c49812631221a6c6b7069932be1a58ea698a719bc73648bd848222f2342c66b0d0902ae17380aa8b4f199477340718b4e01c2466c2411199313e1b68c4e981f1e1c6ab4bed8cca3c025e5c5011b892e861b18ba096e714342384b5b8142028c2164b598c8a13be0dd868a88b311642c2864109dd2d561148ad696a3104473147a38e961e8c70d4b41978e1dda460c48511812cc63b78c3f0aad2c4e40381428acb15945ac48a583f20c1a394cfcd114a1ca2123c3d105e20ccc5404173802200546f1886700ea14546c740d7848e28da060c0c102e6035a575c5190edd2ace53b80111e852a2678a8f7e94c73f2c5184a5188da27f248cc0111231292e3be89a8947f09ac00449f783e200fa266cec5099924764db82f1139924265198ebf146d23e681d8a2491e33d4c4d648e18aa63a8a46ccf53137d22d62fd8e6b0c05229e56989e690cf14dc27e48259c26276a3fcc0971ec91f4e2128427056a061c41247a5933e1abc4d0468d8f6a2c9a342c7b51a81160629d8e6e8ae3249c41e44d385e2357a1b7c36f0f4d120e0d081ab026907de2008403193501b6173843c80b7067c193401d93aa282c65f89be8013016c00e8a35001201b4389866f0cbe3d14504863716e627e20e9cfd91469007602d877f0012016c0e9873f003907862068c11011d074e02d877f001201b432f805b0e2619bc52886750ce618dc38a86ed2056294439f8e0d03c207dc34686850e9a3ae40088af51a1e074c67141f78f0607da123cfcf207d07de453887d14a239045b98fce80db00240368e0683a71adc18f41618a2a180a0a4c783134d01b6004805b0f06058202dc00900b601b40a480c3824e1ea43d3840b081a030a036c05b001201b470381278e9a2f2a036c05b145a002409389bd00da28d43578a090ab229e44e941558806100406141498012016c5208a2d0e7e314a093c411081e030e3a5886c80b7002437688b5178e030c3d9806d00b628a451585810cbe2c9c46c871b03ed016e00480c300da22d45e381270cbe016c0e981550e3605220e9c7b30dda28cc50381d300ba262438d89f680b7197c3d9805b0c4e0f1470385530f49055632f81550c0a1d8481041278012030c3d9812707f2091c1d98d7b0f31091e06180090f6615c403688b5178e120c12381490ce619d4395886682931ecc376872b146e05244c642479d1e1bb438d81551f9e307c12344838dda1ecc5e38a33128e22fc5038a3d1442235470b84d30e6a15642ba846d0e362a9c4c4873703a618dc3458e150d11074e5938a8d1375049e00480c300da1f4c3c0874b03a61c6c4cc81270cea1a32093cb9d0e9a381c63584031cc62bd46878011024e338a0e9c74b00da1bb424186ed1c0e100c0e947d38012030c3d9857100da22d45e387d31d1e1cac4ea85590eee0bc44df89a7164e2c243a586750e9a29da3e9c947120e22fc5038a3d1442235470b89d10e6a15642348cf11b3e1cdc17b87d28b03280c49f88b70f661bb452587f9139a307c4f9871b130a07dc31b86730cea160448e89b68b030d3419c82250b011fe637687b3183e27cc38d898503ee19cc33a899f063e26dc342c34707fe1d34800431f8672089417888f883ef2c9c7964149964e1fe2093c2f111f9030e45a8bc700121bb4061875f00da23c43c081270cbe382418f81f7116e24fc47f8a2913c2280c4db8a2f1c261f2446c871b029226142a18225052e1b7c39884911ccd07de18f80090186049c32f8e0911e21e0445a8bc70dda07dc47042698b46282a0fbc31f0012049c32f8683018623c43c0806d116a1bb42f1871b02aa1814342859d1e661db42a981f704d11a160aa83bd0e56231c4fd8a0b1fbe1a121dec943077a24ba18fc0090186049c32f8e090ebe23c43c0806d116a2f1c3768a2b1466251c48388bf13ca281c51e89bb0e6a3e744fb81490c0a1cdc81284690f92399c70941278012030c3af88f10f0201b445a8bc70dda15c4093871b063e24243398675123a28fc31b872b1fb6) (q (ReplayFast.packedGroup 6 0x30a0b0cb851ad9049e0e588d0819719d45e640c384d6032c51181611482185c06189d3024e229a0b0c0cb2029030e06186c1019639f2061c0c301961d340f080cb1e6a030e06180cb8e96032a0a7c5bd0b6a259a065c73f0195035e07d8dac819719bc3a680cb06fa119c2148745147e080c0828ab10b2a035c0b0879509e6126c2618db30daa053c4fb832c89e72c4425685e10f061b5400d8e77042505860828ab119423f0c68086d508be27dc76b40d7819619bc3a6837d0406041455884850b2a119c3d387450f6610a40b08bc709e6126c6d9814f00823b7c74186db01ad13ce5e385e11862268473c86da8407032c337874d06fa119c3d387450eca1ecc0b08a3f085222a42798c531586164c7d480dd01f606942f08e990bfe136430280430406045429987831d3914ce6e886d303862892279c66f01961d341be846708521e9c3a287b302c2121427987831d5d13ce06b8bc70db61bbc5448a2e88cf06ac0d38533156110a63378e1a86fb0044718416181961d3433781611a4638c215aca8d12f109e6178831701d21f4415a880d02860df20f0c75503c1032e39f8279024e032a13cc0cb0cde09e41d5c7b3164d09e67938e930e8a0eac79380cb148e178c2ac801d085209e453c4459974207c4124427988363c0c56a8e210c2e0dec4798db50f261cc439981690fc2019442f885b1e3a1adc78286451796296c73f82790e4910a65e38777085226ec17889d088531ddc395891c803b007451b43ab81960fe43378dc0856b1f8c3ef87cf085203a46ae40cb9e4e3afc06582b51e4e3b8475740cb8e9619bc3a68f2701961d1450582b5193610443d38765147e291c7578c310bba0eac2318bc3182a2da21d5c783147a28dc35b8a2f1d1e1bbc54f84d4856b032c184874d0cde10243a58bb681973c9c2f18745019621f406b83ab0ab20ad446a87bf13a10ad643e8a4709e6035c1d586b7056a26b44e182f110490ad622c85591e520ad430b87bf11cd0eae4ea88d91479032e793874d01963f5c505879307320eac3a58eb88757054453e40cb8e8a291c79380cb075611663c189908757291c793874506da0eac4ef89e913ca185c49588a30ff10eae06585e311e605241d58a79056b0cd430b837b0ab215d43d78e2115aa1e4c3e483a50e6231fc3f180650fc219043fd885b14b62f2c1ec82b50d6e3c721d5c7831339032e6e88eed12122f1c2f1833515aa23cc73380cb0dea1bbc5158a1d127e3c543c984670f920e9437140cb866a2b542ac8aa711f2185c3d78e210aea0eac4a38a2b18f21cdc2368d05019636c454040cb866a388423486170e6e156463c89470aea1ebc1ec8ce71c1a1fbc41780cb08b10eae30b8aa316aa1cac3c98df90f920bcc49f83a50755399e3a5874d0cde326c691ce6702a2006c6d946e38e621f8c11483d90dc52a062ac8c790e6e11a43ea87e30ffa2e1418b8a8101d2033a15acdf90e4a033c15a8d228c8b191478d88e90a891e8e3c087a29e5b0aa414a4f29943e3d4c4e54f278cde3c9a371c6e3062a12445c24f278f02368470d4f0589263c1278ec78313413c0e50f86b71e053c6e3228b7103121a3a618c0f9186123ce01c80351c2223ca214c7eb0f8e03a42144f058c82341a781ca01139632fc4da4ddf807200d46ef88f2976f2edc5cd4a6594ca287265dc5b51395322e1cf8cba94f31e0c4d148a98b3a1a747d08595093630323dfcad313ca25144d6401d947a1adc00e4459970a11643df461b8d5e29e2233cc7f1c26190432282f505e6296c3e587930f92119c1d2861a8ff31e4c6d787311cfd1ebe32287ae89e713cc6c9801c88b3191435785590b0603a436f8a5f08d211621bec39b084a0a641be4673819e15d2337c26b0cea19cc3a680130ff200440b8866f1d7218dc3a288a91936411457a80130022010401d80090b3e156447485731102118c64584d89e031b9c55e8e3e98ff167c2ac8b7b0aea2f9c710879319c21a240678505074a31fa076c03501d9230e2ac87770d76341c4618b709dcf2734771c78313253b863c184f29d7f28ec52089a50f063c9a749ca07141626643c18e929d7b39e44fa8eb58df628a2757c9a71d3a185c4ce48999132110a299c5330c053a9e38480089d4b0d540268dec9d3f28bc5828a36949f293c4d24a87950e2562299c53308be36ca623c363188d312e62589be9b2728f43588a2e83c307844364b0393f6282c5818a2e998f28046638a1c98630d2c19342e9890a12dc6c9427585ce30c2106c2e9041a09d274ece41134d3a3e51b8a0b13f628f460f8e798dde1bd44f942b1967e166a131c2e7087a098c1584bb983962ee2737c6fb0dfa25f2736c49d09a9303645a84fd1b6601d46df47f98ce619d400a44138ff2104c4a88c0c9cd72fd45f94e6782a21034730c0951b09397e3a48012854f0a9c14a4e5d93d20f744df4d859b0a0e5a0b0c15302c22a0a5b1ca250b3e282a0b0c16116c538ee01f80410dd538c600a80131c0d38ae5018a311e32341a70fc53b0dd5002e0a881ab0015355e2ac89b09823355c0a88c111e3a023a6abc095012e355a70bc3f90f4d05ee17283fb02f538563958e0d917e241c4a387ec9c1322dc47f893f0fd9381e020803d0b3537b61718dd3846e09ca444c6170406070c44442ef946e28bc3578dd2850f0a1c1ca42c58ede) (ReplayFast.packedGroup 6 0x3c8201fc71b06c607c4063804d041a081429880bf06c607c40638c09039611643df804d007e11cc130895109322302130c0bf03e2031c106826105c110c60f880c7041a098405f8363181210c4170cac5059e08c2106c0bf06c630241838439174107c607a85cf0baa17642ce80bf06c607c424284c90f060bb45cb821b041a2c243a68230841b08345048a0517ae280a106c20d1482288c30b8b66841b156410685751c561bbc7e7420d8aea38ac5808fce83e30834069845906c6013438d82ed04e62e840f88124841b1164170820d013202fc1b187bf18121c6c176854904622b14219876e88b302fc1b180d503a23022170c0bf009a0d8c0e5812d012a1c6c1768ba104620c041fe8bb884630d8c026845904e508361b1804d041a0044170871b172a09ca106c71b009a0d8c118812586c60134106807906c601341768551172e1364239803e81eb02fc1b1804d0266049462380d3039619bc33d82310cfe03d428b80f50cf602fc62381cb009a0d8c38787830472005462d45178e36366c26d8517041a01e207ac71b017e311c02683630266034c33d81cb0462010424e8015168603d233fc5990936315a33dc0bf009a0d8c09980d30e360d8c02682ed0a9609cc5d084dd03e2126401f466f809a19bc38d8c648cdf02fc62381cb009a0d8c09980d3164609241188f13009a02fc62381cb164619ba118c2050462004a337c597049319ec00e867e824b0d8c06a81d1186902ae0558078817f1c6c05f411f81e621f42ba40f38ab615644ff40bf81e6047c02680bf012e03ec3c1812500363242092c11f06c602fc0e58c3501e603e402680f5860a355205fc0f3023e0d8c02680bf0ff2049453b849f09321a3400b80f5049214c61768272824b047c3fc80f306c601341708ba104e6081411b866f01ee126c2c88e06817f03cc08f8363009a034c06a8119064602fc09284db0932126c53b810b05c2374a191c01b040a1e0c55a80130d1a127c62d4125817e11cc751807905ce0c8a079c11f06c60134387823901e629dc250853109b903ce3878363009a3bcc08f80f30356072c0478c35093a035426e84db0a2e3a8c0368078823f0d8c02686e30e1e3bcc08f8097024a2094751411f809a0d8c371870f0472047c2e78a77094222c475188d111b20c1a468c70f047229dc25087831666042c00c84810a961362458c6e30e1e013445888d0847308e41708272904b03cc047849d1de9049608f86e30e1e0d8c0268ef3024a0c1c4128a7701e606ac047843d093a236613086ea91a31284460c54909b122c608f86e30e1e0d8c0268ef308e600f432f8ec29153181c320c6390c81229e3d98ac08dc704941b1804d05da1c6c5cb8ba103e20c8c7518205114e00f4239804d0e36154437184d8914f0d8c02680f50e3608141768273059e092243ecdab0c0e2862191c82504e610f41918248904b026404a82e104e6254421e47f986c6013461a84dd09b6074428b87bf9d463bbc03c46e386c6013437180f7093e126c07d803d156e29da371c363009a0bb41398ba103e219bc5ea80f5046e29dc24c868c8cdf092404c80950cdd1a3601e810b0ceb081411982708cdf12cc00c810a8cbf03cc0e58c088c8b2fcc11d8bf487a70b541e98d248c83168c5ec8ef10d12118c46045dd8a6214f43554581816a05a453845378ab6286a299c59501f60df2279c01d1391119e2b08dc8866733343d78a0c8317062c0c483168623168c4ed427994a228c200ec26b00390786199896e803b1cfc00e417394ee231478040cb927e030e3c1891e803b1d2c00e874d0186197c43681e10196119c56e40cb803a1d3443681e11ace274c06589bd05e228242ac8a3b0e8a2a8c51a401d8e9607843a680c30cbe007456e846706f9007600e827903c21d340618173048e2744065868513760bc427989e482e707843a6817306221d142998a051362276c35b853716fe25fa29bceb90186073c2018b25133114ce13c80c30e8a1d340f08173062214cc3428e6315ea3d4c6874533938623c44f143118186197c34680cb12a905ce00e827903c21d34061865f0e8a0c44065817286230c444e389b105e213ce1e880c30cbe322a188c0c30cbe1e9c20d83cf1afe0c444d589b90ab2106c061865f0bfe18143df43118b46156420d833515ce34ec77c84f30186197c6d985ff089218145c28aa3207d09e60f0874d0186197c6b3827906222b741be8a911f4614dc55885cb15a10c4618881e10e9a359c3a5824686231d2c0f080c30cbe0c443a68d671c2e2552188c74d003a07843a28d670e96030c57a8eb91736005400880130d6e15642d18843106a00c470982f50f9213cc3fd8b850922162c07283111986033c36f8b670dea1814689888089e71f241b7c7310e661f8a13cc4090f4d091e00a8011002622c20fbc97b0686257a00ec74d0186197c0f0801d15ba119c1be8a910a6e3e8c2c08ab10c06172c2048b3e803b1d340f0827903ee091c00e80cb1b1d091e3a681e104f2359c6c741f784d2282c061865f0bc61d643d38c9b06de07dc206824684f309e43a68e390186197c3138a8a84f3030c32f87a70c4e2932123c55913aa28f448788c7129e27a44df8759066a0bc41e88c9b1c26061435e86bf048e2d5c6d880e904f21f1c3fb80cf19a110a6200843e84070b4456e41e18f62))) (q (ReplayFast.packedGroup 6 0x644546817106261dcc35c87d706321f3c43780b11bd215d430b865883df0054009801114ee23140f7437d831e3b241e78013002a004420d83ed11ba3124373431f863e1b9a0f7c1ef11b90c7e0c78ec908361e7c0c78ec9003e38fc135886d0dee00540098011108600c41e78c491a1e08941f683ef0fde0c4e3ce852b0dc107be1f9832c83231dc45bf404b803e38fc135886d14ee005400988c500220cfc0258954831f38e464d8015002600445ba88770e561cfc12341738672089457183e307ca0bc45508a6d063d05c611283390dee1b743b98319062a065435c86e11a320c4c07280e916ee1f1c69c8a6080970cbc19c884b11b9007e0b88ec900260054008801d1272007c3078322803f092c00a8013002205cc00a80110026012c43582f102e23b2400e8939003e2554135886d066a0df42ad819106c2210c41a80310eee15cc2f585e90e9e114457184e10a022bd40f786b7027e091c14b82928097007c4aa826b10da0cd41be81711d92007449c855b04960d8400a8013002220d4018836d0d360bd417985750ae62dd42f585e910ee0574226846d170a1f443e3880b0ffa1f640a080cf009606dc0c781148d3700540b88ec9003a24e41b0801300222dd443b84678ab6367a0b9c17311b90df6009801500220c8c0b88ec9003a24e42ad801f12aa0d8400a80130022210c41a80311bd215cc3e4887915a61e4c5cd82a50a1a1f7c3f1880710aa1a5c2268529170a13b43908776832305c4764801d1272007c4aa8361002a004c0088843106a00c41e78e391936156c3078deb0f9221e42b98399074a2e6c28683910fbe0f641ed81390fd6352c2948c7c82e3007c4aa80150026004453b88c5005300a43cf403b8ac219340c8858508a613b2014c3cf07ba21a200fc03b02e200a4764837d002a004c00886e70f0621dc01d817104d621b40148ec90f02326c00f87bf1a1d0df631b864306fa3ae200fc03b02e200a476480150026004400f83cf0ff100a6014801d12721b9c3c08c9b1bd60e6445340298d36220453b88c5005200ec0d98467198602fc37344679a1e007449c817104d621b41b08013002a004402084671d7239c431b86070d151a6e00e8939007605c41b086070ab615cc236891905da20920dcc1b90a8100ee00a8013002200ec75c88f3002a1a6c01d88f91d71209638a88c08d371e6c3e1824b104a1a6c37381731fde2de459248258076209475c48f98026004470348f397da381a45cc5550e3613723a7c013002a004402088c50e9e1bac12387070d6221da180c6310f3100ee45c8ec9003a24e42b08a77118a00a468787b5002a004c008803b05da23cc38d870b11022bd424686e706b209b41808be119850c061ac81d718720c0409648f385da22e4764801d1272158453b88c50052343c3da826b10da004c00a8011007609cc1b18cc301ca2fdc4408ba90e8a2bd245cc0150026004401d88c505da22e4464888104d623cc57a83610012310449c48f3802600540088041118a23c638586ea91a31eec3cc48c985da1f0c57448c1802a004c008803b118a22e613983590dcd22c618c831b05ea0bcc6bd487d8c6e2452425c3ff06551c662ad860f16d516962e9871886c31af42ce8013002a004401d884b1d72169466183610efa2aca1b0c6bd10963ae42d28cc306c21b9a38cc7191ae9212e2ce8825802a004c7af46bd8026004400a859d11723db443644cd899a23722b1c5630d7a1dda3fcc015002600443d08af90c6e381c75c47bf8d0600440098015108620d401890450b6a1e8460e83ed17ce1e4c3e68f0e864738e446440f78b9e01341af80fb01ee0c8c02047658c2e2912371c591035a3b4a346c5930a7a3b4c0d685968cff03342ba467b961603ec761466f94ae129c11d87071c3e396c71d8beb1ca637820ecc6a30d5605f40ec465f818e15d22ecc01d0e7e28522a4c937003a254a298c55b1bd615cc15281690a1a1f5403287fd109621d429880cf000a02d45c945318ab615cc286846d0e72033c05a80b30eee1c8463e4517800a02cc63e8d4b09b314a427644c98c8618e44e0801d136512ce3a38a7689332804505860913fd116681a89be886715645004431999a007407942e19996313c7d242c5942228643958a14855f37a42bb827193f611b451742638aa60b12130c6650d4508e63c9850302be39fa11acbef1f4a1e7a10cc0e50b563862106c489091629720f8c44b092905fe6d58a190c0e28920accc9706520c9c333866312a105560d68248824f09cc13882e70431049652b80f587fa2a4206cc49d08ea1362068c04d06c608e405f82ed1dfa2e8446281cb01a201cc15482af041e098c22381ab025a036473486e90eca1362068c04d017e0bb41b18efd174208d407a81cb00f2086406889f7093a11d426c8765024e111c0d5817f025903461b180d10cbd03d603b8551043211e437484d8817f0d8c02680bf08b203d438782391de60bb477e8ba10e8e23140e5812d01a6049424e89f681eb1e0401fc0f50bb2173c22c85d50b3a02fc1b1804d03e2031c3c187bf181206cc0e5803f0e360bb45cb821b08620314106815502b22bf46e7823082ab154400c815302aa098431b8d7709b214ec259426188660b8437782608867098435982e1943a3c5434542619f9e1a2c50f420d946e28bc52086ef1d0e) (q (ReplayFast.packedGroup 6 0x239c5b886570caa2e6c6d48a5a9737274c4ae889f124e3b9c2ac85a317322e546794b998c4219fa45accb317322de420d892711ce22d412b4b9984d6274c0ca865716e122d61e7826b13a61e7432689c90c6e0acc4ea8b7913563b8c4e6878519c61cac5628347139e274445a832509f213ec11f803d1cc52e5630f850d1f092de67718b79139e270c53789d7113e249c47389cd13261e044ea8cb30e6e2df45c9c73d13a12df63988b0a96f309ac4e989c314de264c4eb889f124e239c3c0878313aa27346598b758e6e1f245ab87ec96473aec11d8b228fdb1cd467187ec96af0f845f14a6f86fa26ac3a6866b0f4e10443a58e6286fb0df44fbc26b13a522263248e0b0d150df656c89cb1356249c47386170b6a0df44fb8b57139e264c3c189cd0e6a1cac39b888906821e4c2b88be7019a05945dd8de90d22176429289d70a8a338c3248a6e96af264c11d83491d762c8e3858bf4824b04945d849f793261e0c4e6895d0b6a185c44f892711ce1cac4e887350e6e1cf457a89cf139200744eb87cd19c627dc4e183f1201e1e824fbc9930f0627342da8617083602fc4e2879308da1cd4152857102d215ea1becad9139626ac4bc888906860cfc4ae837d138522264e58ad91356264c444895d06fa272c2da8617113e249c57a89f713912bd62988de893ef1e0c4e687351396185c4e187370b6a227c49388e7003a275c3e68b0a86fb264c3c189cd0b6a185c44f8927083627dc4eb87930e6a39fc5f38daf0c7a271c1be89c891132b644e586170b6a264c3c189cd1356227c4938af50aea31e42b980cd08da1cdc3f0885f1112106c41e8792911304344e586170f1e270c44481c31be92bd64e586170b6a264c3c189cd0e56274444f892711ce156c3c9873513921cdc3a0801d13ae1f3457a89c316170fc43cf4af588363b14562883d01ba033457a437d803a275c07e837c93ef0d4400e83ff1392323419389f7138d02265ea8eb7011106461aa85cf03212bd60b2811095bb19ac3d34ad993aa2b563c0899295a31ed449b48c3839e1aa22dbc5c70b6d18362d188c28b03008c2c0459f8b7218320abc59f1e0905360478e60801706b4005408f829a023a081c103011d034e069808e82a7054c04740af815e023a00cc01902ad005e00b81568213005c084410b802e042a55bc49f0b9e166238bc20704da09bc38b8050956706cc35244ef8c0e13ba306c55b1a6514162ad860d0a0a15ca075c0eb16e12ac650c8a250c72282a554ce5d14892a865368990953f28944f481c312e100a63ab841100511d963b28a26895b16542cd85c70959213623a8e6c907f171c41f45238b6a15d20e2c5a91a0e2f64020868918260714291880f109a125a545c16502da01020acc0fd02b12a0e06e8d9689570fe422041278956049a536c99507ba26a2264c9b5099226c2206c40d00211d563aa8757002100563a5801514d918be31783c49503156c5094a7d8ab6284253cc55b130129de04b80950eb929ce3a58a6d14e31d3400a40c5818a023a536c74d0cd6386a07fc403088500f607f803c94c335445084a578f4e100c0084a5183ae1f0c22348bd925203f45ea88bc82f702540bd491d8e9a2472526c2e5080211124fbc0dd1c311b964c4872b13090f0e31883c30dc925561728efe923b2c9c342891c92730ffc3a58155064d24de0eb86ad8baa1ab235dc6bb0eee07b436f492582760e0248ec669002124664cc8c750c86242600e89a88cd719a433548f98a7a0922335c66b002123ce29c81ad0021237611d870b1cd5236611d870b13520d245fa8eba91a70d5476d44ab803612aa046c7eb105202323b0c7610ebe1ab40d186a2918b1d04460c743002108b635786b5045922e60d78010914f0d3c57e4881880a379a43cc165169921de04b8099082921be6c38ec10d9921b61e78bf2882f0e541c781a7082d21ae52f86b290d319e4008484b9c7a2a0c04745bb8ab616ec6f4857310e603340648df2908726d448a89ca906b1f0c46948258d72324a018c403080200c23fcca4114e6279a371c4a70b6f164c33185970dc6164a2d7cc0f141225bc2d789f8829f053c2db474f8e423e1c2ce874f0b2e164c0d687090f7f14f4769474f9f0e128c390ced912de16ec4fc426784ce236234dc3f7071d17061fb80108b4325cc19d89c08a03166c2ca84a30bc1024e0d78bc881233b1475d408f811e024c048801089c309e478f44cd85e6361a228ce9107ee110a207c7490e8e00421f2c6a90d4e15542ef43e39766166a1bec351187a0c9a1b0c22517ad0c8e00d8f70863f16c45cc431386963232123c5d5009a22e207bc49b01ed07be3e58ccf089615da0efc40f08221d640084191809a325c07e8b7d0346077a0c7c36315b101062d4868a80531d54008401f8ab619342d0401588220042009c1c30b821a42008c011031e3b22008c011118a004c00a8a7700521e7c71c8c9b03222bd41e7873d00221b9c00980151892064457a801f0082091c6c687031249064600a8013002229dc462819111ba2aa40c78f10832300c44aa818f162e3b22018c01500260044191818f1d92007c71f826b10da00540098011006221ac373847d099900c60c78ec90f3e063c764879d063e004c00a801106c209ac436801f1c7e1bdc0c78ec9108620d401881991a320df40f78339044a) (ReplayFast.packedGroup 6 0x1e4c63186050c42075c5a84b7584d6168c79a4b5194663cdc56ac5d519d928ce3958737128e1fb451945d78cae175a4a6c3c7049f269c4c6824f1dda0ce43be8f34849f24d445a832f049e1ecc3e18f2b187a2894189894d064d093e19788b5126a2b54795824f16063aac07c8c9b12aa075c57e4b0b87f60ff40084b039d8a0c4a127cad5049e22d449a8b0b160614f455b4b0b849e2b5445a893501fa2c0e795853d1d1a2bf6792879c95ab0cbc45a893507fe2f5475b8324849f22d449a824f159f2f54207424f916a24d41278313079e0ffc537c79f1e55093e1358f3500ce263451b89fb1606093c177493594de263449a89e894df1b9453789e1067e39f2537c6e50e56279449ac33f10dd22d649a896d116a1b9249ac98d12e222d61a1886f84d63cd240cc7c31d46110421f81d50fe70bac03c45718c7a2452298c3b7068e0fcc57e8a6b09e713cc0d2801689e73ffc0d2801881ff073c07f44cd8bce119e3a6866a86fb1a243458509126907fe6f2879c82c32fd4192404395aa010c4c940af8b962de2021c9d506fa09ac4e98161138a16e444f892711ce1e0c4e686fb08da1cd423386051ffa185c30789c9003a275c02185770ee215747a0855f0e6e1cac36690090cb6094403289d11d8213ec2ff886303c63ffc714859b090a2efa021c9d508ce183c4e4801d13ae185c7fe860504d6274c0b089c50b721e0c4e686fb0e6a11b41be889f124e239c2b6872b0e6e27442fc87e30fbe01943f0847f0ff620644318ffb1c5237dc5df8043099a270c75180af0192329c6c586cd0eee07a40ff40af8f86031c4ae80cf06b6075c0578441025a06ac7de44cd8f3e0f7c5a2879c88cf09ac4e98161138a16e43c189cd0df6275439a846d06fa227c49388e70ae615ec3c987750ab615742af8737018e15bc1cc857113921f8c0fc8251003a1f3c183897913ae079419783491b4e26aa1bec26b13a605844e285b913261e0c3c089cd13aa11b431087f282c305841be8709139d0df613581610dae00244e489d3113e249c47389930f061e044e689d50c1e37ac39a82a506fa119c4d5886f13ae13344e1857102d236d46f489c70b7a32bc4ae44cd9aa60fc43e487a10ca61fb2233c16113261e0c4e6871b12f21bb45c1437d8c1e09ac4e9889f124e272c1be8cbb08ce2bd215ac65307c21e820b0c4f3138e13344e7826b13a6227c49388e702c2275c4c987830f0227344ea8cb316ea264c27989c70f061e040b089d70a62270c15a87c3116a1e7a0b0c4f30a6205844c9486f8f6229ba0b0c01d1392271c13589d3113e249c3c089d50c1e168c57a87b1021a29bc7c681608a6313cc4e3826b13a6272c2d48b5113ae00744e4863915aa061a279c4cd139e12d427989d70a623b8c4e68ad504d6274c4e5837d113e249c47389d50e6a338c60e8af314b61f5c431854510de1f8430e879302ca32ec348486f8e6e2752298c4cd139e13cc4eb826b13a6227c49388e70b8e14c41848b0b1726270c1708ee3139a1abc3778acf0c6e164c2ca848501ba2f5c6e28225044e38bc17a878113aa1cdc0a2873510dd2e4e7718b929737075c3e1818e972714c415ac4cd139e09ac4e989cd0dde1abc3e185550ede0bb415a45318a6226aa5bcc35102b114c627989d715e2171c26689cf04d6274c66e85930b2a121424d8105020614c43778ee68a632e3481789d089e713cc29886650b2616543d88dba8a6300744e48ad50a612c2e13589d3066a2c2c4e1453184d6274c65d89cb06fa119c2ad89d50c12227c49385310ae913ce00e89c90b3a171c2e789cb06fa2574233c6070ab6227c49388e70aea03344c987830f0215cc4e689d518f211a42338b851a4d133626685b706fa272c25186eb043609ac4e9889f124e239c39e867b0e8a1d1c207895d13ae061419d879f0f3a0fb431b84f30c7a1fbc28089c901ba303418c8449170916de25185b696170c2413589d3067614844c980bf12b9133677189c704d6274c2d189cd16f21d144eb8b0b099a0c244e3840f172627542aa87c304d6227c4938b9b021a3a3449b86610c0a2bd44e44b938f0238bc70986b117252de63a28ff113ad2d465b089ca899b3b9c7a08ad913860c24266801d046a275a266c26b13a6271c2d187c9113e249c47389c90c1e37a46cf8ef70e6e2bd406484cc96172b644e3837d16a22c2c5bc4b5193560df43c789c7176e2d444eb85550f86103c45a81cf0f4218dc3554bc9832a1e825a8c7b516a12ede1be89c70baa2edc77189c715aa275413589d312ba106c44f89270f0a2f246da80cd0f262e5473f4bc99356271c13589d30c0a183c4e48bc9158a03740168d7c9793007461e89d6976f0df45bc8ad916173b8c13589d31386227c49388e7139a1ec44eb8b9519661cdc5854bb3879e19ba084c1ab0211061e0c389d48db31dcc36c83189763075c1a8844496a31d6c335875916a21e9a5d0c50f18ed13ce323863b09e6275a28bc9291a5e08dc5d94187913e156c30385750f2605a42b9850d124e0a943ef88070bd602cc0a081870d150efe2ad85eb0bd2145c0a0808509d9067e17687b307fe2c245b88b25033e0efa5b8c3ff069e10fa225c55b190105864e4860f0676168c2ac889f124e239c5b8858b17323e14325844b1bd60a9428687df0fc605842b84b9b93aa274c2be8f8d124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f1412b45ed899a16ac75880e71d061e3c5e38f2b0b9a07fc372837112da1f0c2de815b03ba204c3ce45d38e661e743cf8d63171907760738bc70b9a3e6434c82ab116a28cc1a68a2a82b71e3c0ad8079019a2e642ac8de91dd60b142e381dc8b57039c741878f00962f1c79585cd03fe3e64372837112da1a0c3c3841b0d320aac25a80450e3a16ac1698b4704ba079411282230f3a1e7c02e86db033222d402a820d0fea095c17c8b868b57039c5e3878f0b9a1f0c3b78bcb0aa60b445468eed078e0d1c40c44cd899a16ac2a9827f078d17360738f3a8b570bb43c78f2b06e225b43e1878701ce1dbc004871b058a3ac445685c51dd629f435186050f260e6421f8359078d13361e7878f14dd0dc62d58637021a1e3c1b885a50aaa17542668c5486e318dc3c783708b57075c08687c30f0e039c3c78e8d0b4a007479580090b5601dc1758bcb028e0b447a48bb114d23bb22d5c10d0b4a00743c78f2b1d6216e40738bd90d32150c35486a70aa6172c03c8eeb1bbe3cdc0ad85591966175c51945a59d6216e43c780e7178e1a641628deb0c1e156c6f487770ae605a405a846d019e28ac49f87fb06dd13061128bb685b30b6421544578df61302093ce430cb1039e3c7812701ce1d147958e850f3d039e0738f890f1e1d14795840f024e3bb43c78c01058a29a43cf8f49079e115c1e340e78f1e1d14795840f01ce049c77681cf0f860614155878f14d21e743cf8f490c6e0fb42c386a90d561dbc302859d05d61e4c2a182c51bd219440b488b48b0f073c3e187670aa61142250c3f7185d0d5e3a4801081cf1e3c0938eed06ae039c207878f003a3cac1e3845714d23d2222bc15114d50dc600e8c5486af1e3c3de879d0e921d1c00881850f1e0b14073870b0dca012c3848eb1024e3bb415586370e8a3cac31e86511f121f0c0e78da9116a184c1e38793073205940b4844308821db41ad86ab12da167459540e781ce0b561fb840e81cf0f3c38586e50f1e012c3a481271dda3d2417882d501ce2b8c1108a6f14561cdc1e782ab0f1e007420182c50022147c70683a31249039e5158737117e3d241e7878f1dda0aac0c28419003a0b1409e808505e20e041c38ae3062e1e441d181eb01ce065c2f685eb08ae33aa16ac78f1dda3d2417883cf055630f4795801d08060b14008851f05aa04f418b8381070e065c3c887230bd90b56395893f116e23fc39982f1192a2b8c110821d06e204fc1d1838085571cd43988a2a849f1f2445a422f8cc6199c0084127881e049c7758105049e3e24333859b0f1e1d14795840f024e3bac082822e849f1e3c3a28f2b081e049c775810518020b14561822f8dd2161a093cb750f1e1d14795857d081e06143a3824f096a1b5c79a8a610e561cdc37d8907128e2d843cf88ad0f3a3e241e782c50c6e19545f689d107d21fbc40e822f1ef21c2c11d88d31d760d3c0288126845f0fa41e7878f030a0c24372804b05aa106c1e38107186225b4022822e849f1d1c75885cd1dd62f8c3c785ab093a1d1479582ab049e16941ab804e85571e3c24e87090e8a3cac76985cd1dd63cd4155896d16c23e242aa85d5094213542318bc31f0a1814307901b0589128624e87090b9a3bac2aa85d509aa118c7c288f30c0a302a155c78f093a1c243a28f2b0b9a3bac3a48ed309422f8c08688ad009e0b145b0879f0f3a3e241e7863710ca2f0c1558bf711e516ae75885ab081e0f1c3848b650f1e174c1a3870d029a23ce0c285cd1dd61e3c5f1804b0dca0b543dec7451e550b56369850f0f222e8c3c78f4b193e0f5c32a8145084a0b5445a470d879e104453745d38f1e12842e68eeb064e0f3c0d78411034e3cac56d8db305890d5e3de83570e1916ae75884a10f1e1d143748f2b0b0f30f419644a18b9a3bac3c78be3181a1214250849d181e25b4027802d18263cd42c38aed0ba615543de88f31ec235e22c3c0dd1dd61e3c7c481550b5636cc16286390ac2161a609c0dd0b623842607c0f91cbe3442606c5cd17c6103c07c804f0e8a1e3c79580dd1dd630342d288651e6a3e1c59b84631f0a365c3028ff3058930363c78c09849e3caa2e6c5cd17eb041420745cd8f1e2fd42518cc912da166c2cb86370b8e17347c48f350c2e2dec5d18bf7958a0f1a5fac4a30126103a5f1c8dd06920f1a530ceeb0f3e1e741e7863714c23c6432a8be317db05446b885430bfd2f8e51587310e6624fc45b88ff1a2e273464283a30f260f1c30283471b063aaa53ec78f058a30047c485cb12da183c2ad857308da29f25ecce791d692f36338866d00212f2e61f875c976f24747764b938dda340c7414a7d94522f1c53e878f058a28ac399893f116e23fc5ba8f350dea1ddc2dd81ed0db92de679a8b758efa0f1a4a6c2f3174924d61aa89348f7f165c2c980fb0f7d155e28c8556926b03f4565424f849e1e7245ac37114561cdc70643718e661cac704424f8afa190c81e404b916a24d412786e504d63cd419c8eed159e253412786e504d63cd419c8eed126a22d40258b0301fa30ca025c8b5049e1b941358f3506723bb449a832f17aa0dc43d98b7512aa1d2c0254b758f66075c5a8c8f9164d0dc61278eeb16ea09ac79a8e83178e24d420d88b51e562b9c6ef85591966175c5a887911b5e3e14519850d145624fc73f83710f3d2d466ef8eeb15ce) (ReplayFast.packedGroup 6 0x65604681dd0f1e017c795801d058a1a640ca82038c1e2bd20eec2ab00f601f403f88b4832b1e3c02f8f2b0b6a168c7c48eeb0f621994101874b032a0042009c1dd1f1216d43c7805f1e56007416281dd1f12182404686990556088c00982bb0c7e18ec45a807d15e9004e018878f00be3cac00e82c503ba3e24304801308121b4a009c0310f1e017c795801d058a07747c483c7044625b41af824f00263ac402684830e36039c5e386990556104c205815b00223bac2a5849f09b90aee018878f00be3cac00e82c503ba3e2430487930da60e641c881391a95093e0ee8f890446093c4b642238f1e017c795801d058a18240188ba316f618fc111424f8f1e017c795801d058a07747c4860900263ac438d804d0b9e190477542238f1e017c795801d058a182404680311746004c34c82ab0682070c5bd863b116a01f4348806b1a6d07763c7805f1e56007416280310f621d34335874b0022183c6af86d2832b1e3c02f8f2b0f62004c75885550b3a16f435581cd12d902363c7805f1e56007416280311b8e2e8a02fc03117461e1c0098eb10b9a039c5e3878f00be1bb4004871b03fe0b1437282b51b8e077202fc031174617340738bc700be1b94741808d03fe02140ee405f84463e240188ba300be0d040ca896c844700c45d18b3b05562bcc1028feb116908161f08c1a80bf17340188ba31676039c5e386990556017c3778a2b127e1ccc3cf879d17560f8404687df116a358c41085291eae3132046c0310f922e8a02fc24b0b9a00c45d18b3b01ce2f1c1558f9903fe088c1f08205116a25b402f8055074e06f4046422380622e8c59d869905563be40a28e350fc222d44158e0b05b1081610283c700622e8c0738bc70b9a07fc59d80131d620aac74283e101fe22d47f58f88840b0d7c1e341b98936127c026859d01ee04cc09a80d3039a081455a86bc832b004c758803117461e3c19783351dda0f1c07fc04d0cea15542ea8c3b09be116c0698d11026500fe3338b908027004c3c78f2b00622e8c01f808587c21e7a01fc5cd00622e8c3c78b751e6a004c7958b3b096a039c5ec8bc7155a0aac1274013896a039c3c78b751e6a2f642e68bc7007e004c7c487b10f1e12d40738b751e6a2f640188ba30b9a2f1c1558085068239d4101874b079e00440a286db0dba0614208848b116a08a47764085896a1e3c5ba81951e6901761788b4080271e3c00e82c501ce2dd479a8bc70d320aac2df860902b63bac1bd8af500622e8c3c78b751e6a12d40738bd90b7e18242e68bc70682070c0098b7b0c6e0ba436d403f80ba3baa018c78f16f2021401880e7178e173401f8e790f1e03fc7c48eb11f32106c15586dd0db6122c0ca8f2b0446338c324879f0e561cdc45a894719e22d1412b88170f1638da042c031007e02140cac01d0b4902162e6803f1cf23ac40738bc7155a173401f8e790f1e03fc7c48eb10b7e2f9c795822301ce2f1c7cc8699146600c44b685cd007e1e3c07f8f891d621e8460e83cf032a3bb45f48351191a3baa018c78f00623cac3ce85cd007e39e43c780ff1f123ac42df808500623cac671872b0372251c0738bc71f32106c34c8649146618740df8cf10f261a440b48f990db61e7c25b8ae504ad06e62e680e7178e2ab2042c0e7178e173401f8e790f1e03fc7c48eb10b7e3e6434c8a2b0e66088c795801d058a18243c982bb0372021431d8540857728ac2e6803f1cf21e3c07f8f891d62088c795801d058a18243c983990f660d345aa86e51dda0bb45b841b99456173401f8e790f1e03fc7c48eb10b7e088c795801d058a18243c9873301ce2f1c7cc8699057606e434542bb8f1e03fc7c4803f1d62173473c82231e560aac00e82c50f6618dc31f8e17116a33c47a4422394561ccc49f85cd01ce2f1c34c82ab155a2b5c5c6879d0f3e300415e84891ac62d146788832807f03fc7c485cd01ce2f1c3c784b500623cac11182d30dde28ac47f893f15e61e743cf863d0c9200fc4b6890d06ee0af415d8c4d0afe1c921bbc2ab116a1fac30e8d9c807f1e3c16980e71d0600fc1e343718b9e01347528b810396325c632801085a700c43c78f2b096a03fc7c4841b0b9a039c5e3869905563e6457982d3145624fc399879d15ae1e7c5c68649057a358c3eb8cf110a63ee412b42d381fe3e243c780311e56173457984b50d320aac3958737128e0b4c0fe8e0b0fda18740b2879285a703fc2da8f8883fb338c57982d30c921fb43f5861d10ba07f2169cbe71a6e1a3a111c0ff0f1e00c4604415b8c7218240ad403184461d2c3d985cd00621e9a111c63701fe3e243c7801d058a18240738bc70d320aac3a681891dd6056e3c982a502b5062633b886882b716a42b08589151601041bd87770bd6062405d87df06ee3b9207fc0ff08ce1e3c7da80ff8f861e3c111801d0e9a0b140ad874b0022365407f415b8b9a056c73c878f06e225b475882230f860b4c17686e500960114260825c82b71e3c111801d058a0dc44b687c3083617340738bc70d320aac2aa8b9311921b9402584cd05a60bac2de8deb0ab6056c3bb891d1dda0894178825d013e39fa266c74d0f861d2c00881cf1c3a03fa111c7c30f0e106c2e680e7178e1e3c79584cd0dca3a0c7cc81ff0b563ac42aa85ed05d61dbc004879d0f3e1b7454682c51026088c0ee80550c26)) (q (ReplayFast.packedGroup 6 0x28c70486fb077a12fc24288f08147026c49785ad014224ec017891b013e02941bd8917014612fc37a89430e8a254c3cf842b079e1872051c02f123612142468ed11285028604d892f0b7e028c49f80a501421a4430b870c8147160c04dc09b1256028c49d842b0a92028405285b50e4510ae0ce892307ba1a62051c0a312550f1e3d8874d0e960f1a051c19d1246087c05180a108561af61e783dd12a61ec43a68adc8137026c0e3468f85da1a3a04dc02f1236232404d4699843e3be2347c363172d18765cd892a86f70674491821f013e028435e419d923e00bc48d807f00fa01ec02c805500ae06741bd861d125602fc49787830ceb115c704461d805e246c1a4819d06f6187449d821f01460284052868f08560f3c18989331bf6190c2a44457813e0294236845686f71a6448b819d043e027c0508f17005e246c03f807d00f6016402a805715ee2d2c3778d3d157906760ce85bd122d067633a802f12360d24127819c843f247c10f8781129e24ec2da8617043e0dec49d421f865e00bc48d821f12460cec19a89171256075c5cd83cf0f161e463cf89528f171f0c526876d88061d9e3a58010843f0cbc10f89170682247c495802f12361f0c48e878112a61b944a740918e8e0242372c7c305da1e7c1e78b251032073c46280310db31c5459a421f843e0cbc48f861d8c3a160c34c461d805e246c38d802f01fe246a2c1c92f0df6210210fc32f005e246c10f892b06820cd448b8923123e093c33a421f843e16e4497421f805e246c10f89230676247c05f8916843f168c499802f123616f448b804d1a7d00be135894b043e24cc2d1821f12661d9c05080a5005e24ec321868e805f09ac4a5802f0686245c03d807d00ae01fc02a80590db22d2c37b821f123e0cfc4958781129e0ef42ea81d719da18143e1832f0b060f3c59c84408b07087c135894b005e0d0c48b833f12561d9c03d807d00ae01fc02a80590db22d2c37b87c3077a1e8431b8e8c843f09ac4a5802f0686245c19f892b0672248c48f876706262c0c1e78781129e1e8431b809b0b961872017c07b00fa015c03f805500b21b645a580a3013e09ac4a586f70ece0974112892304361e7c0178917079e407448f402f80f601f402b807f00aa016436c8b4b04d6252c37b8767005e2fe43ce80a3013e097410f88cf0142221c2d886e5022a02c42c187c70db62e3443886af0e7100be3b3807b00fa015c03f805500b21b645a5826b12961bdc3cf83cf0146027c12e82251246086c499876d122e16f4017476d9252247a017c07b00fa015c03f805500b21b645a580a3013e09ac4a586f704ba0894491821b014200bc08a47678ece071e0e3894e8ecf254c135894b123e1d9c19c833f0686248c495891716121ecc07e8b2701ba36644994767923e254c03d807d00ae01fc02a80590db22d2c135894b0dee028c04f80a104ba086c1128923129224ac5ad842b07320e7c1e78927064a0cb457d834b01ba00b448b8e75022a170c49d47238c0e1a42386c77f129d1b6636c891e8dcb027c0508343022d1b6639e86d30f02253a369c78300bd1a16342894a8d7b039408a46998f0624fa342c77d123d19d62d189328cbf37d43454659839e2312325c35b14a119062da8a268c3b15342f34613825a04c42ea80528bdb00f400845d3949a19aa2e6c6af140516ee3c7817f0f2516ae34288c4897b1c0425e444f889e32e22d4c2e50f86075c16884448a6f2914307895311962bd20c0ca450c0a2ce429b86050b5228342bf86050302034c03c851b0a2a16ac69a89fc8b57292c52185b90cbd16a65258a431b6a031c2bf45a5925237fc646457f860e150e3c182148827150c3f482890bee13e420983968a9716f44b9427580a209d22a0c9c10672263a10ec21d063100262e784d709be128c004400b8016072c0a883f7184e06c2277c63f09dd149e24a85270a5617a2266c6b518e112de3ea87e3101a1f3c2268696848303f41968241096e0042260d013201a0c9a25bc5cb007d120e39885d288f3153c23c84de8827220420380108817070c19e811481c70e3c20384050021038607180e114b9077e0ef8eba86ef038c450433181fa32346b78d431d8e2ada174cb0b20260042169c2b51aa61faa087c64b0c9e1fba020c5c30c723864087804081bf0b4c205899b05d2269c4ba826b134a0ddc4d08991132a0cc437b8991044a25644ca891f112e237c0b88999151a1b8460287730d721b6418a80df079e0f643e587ab168a2674206c60716f5102e1bb89a104d626944c88995066225d400e89a9132a2a8437b8991044a25647ca877309761b7c18d8637090a0374072859b13310ba64ba826b06ee26844c88959132a0cc41748995134a089448f8897081626642d880e50ac2162c1e488b0881726544d2840d0c6e102c25d89a8881b269420680dd0dee089420983150ee62ae436f441394da2b5c39f89a2881b1bdc11283190ee62a32205c6370cca26743048b7a878f19ac04643778e8a0b4a174c99b003a0b4e4d482bb8f360aae550879e849f2a6c28b42238f0226fa0eec60f0b7506563c08a0a811b10343d3405f8f1e21bc009c031174617340738bc70d320aac3c7805f1e560074162808d00261b947418f9903ba0654307855b0b7a37ac56985730aea1ddc15287df100e1a5c2268d190b01) (q (ReplayFast.packedGroup 6 0x319c3ce41739392061c4e541278c161ebc0b981c481031f0c04040c3805e168c57380c28217168c093408184ba0d6c0e387810102153c49b81d70baa1aac31b860500ee029400580bf03fa031c09880dd035a042c0c08c87008509761ad85a90f0202042a781d70baa1aac1d6844107ee14f400841fd9b6a1e7450640818baa3a8c0e381d7017e0d6c2aa8ced010218cc3c180d503f9090e64389c90b46365a0e3c1c71fc9088e6da8a0a83fb0c1c09889211e120e520e3c35b0cba19842d48010833b0fd41c782bf0879049e0178ae7172a030a052c0a5003a270457881c6818736bc73f40a59366071c01781270f0226fc0ce87930ab6226c20d8637018617a42f589c1014a08e20e3cfe5024d067609385d503ae181467641278f0226fc05f89770836116401789b50b6a226c0868203136600744e087930f9a1e0c4db873503f9044e264879c81c7156c30385228017002c19c80e30226173c264819d136600743ce89c08227002c19c80e306b6044c093819d13661e0419c89b5137e11640e341fd805e00cc152889b096a26dc62e873d137233540fe8e0b10f1071e00e89c10b6a1e0c62e81c7060a04c406e88c50d2a03ec4d841c78e820c1c06387430aea343c6ab867101ad0676017800b0672038c4da85b5113604341018222824f002c19c8223039606cc005833901c626d42da810d206a1a2c2648033005e16d434586910a4a14fc44d84b50f0e080c4d9801d1d4e2704324879300d20a942a2885d10be1fac3f082b302d2343c2bd849f1679044e0058339078226fc071839908b21e4a071c7c300160ce42ea8781137e020c4e0835b03ae3a3431b8ced1bb62e3c220408386b6020a061c7b506b6075c335840108820e64751854f1bb22b42041c7b503ae174c74640818baa075c3e185e70b52110401c866b1efa06bc340400b817e002c2ce85b513060d6c2d1897f007315542f385a9045d002e05f8ead00161e0c01c873d002500e605f8985021a261c74086af010200744c781ff007200cc0178985003a263c4498793054a004c7de8291030a25e41d187ec810300bc4498082801700bc05f8783130a02044bb889306b6002c3c083070afe26340fc82ad018600744c780e3130e3a043578df90d9a11a432581ff1306307443540e3817e25dc040878306b6002c3c0898d060e030c00e898f1242261439589890ea21d4c53480110d361482061c02f017e224c086808384062602005c783017e020406380d30f0226340058de91301002e05f87810016175432585550bce0b9481b400b931a004c3a087430bf200443ca800b04c9020605f83c1131a0e643c980398c0a185c4c1803783ae2b5201ac74d002100ce0e389030102236c04188df0066238c5fa8af6806709ac4858417122600cc4758037006a038a019c19d04d6242c06188d70b7a020446d84171226071c4818037006600d46ef803911de128c55288e30676395c18d8113022a239c46f83cf018e06cc1d68359060e099c21e40e387ba1722061c1c71206020446d8083085623bc0ce803984d6242c2dc803300720dea040c26b1216020437e819c810709ac6ef890a810309ac4858ddf082e244c135890b038e240c040833906860cfc47188d711be23ac07e88bd160624a418988f7013212a411f83cf07c62b1c47d408191be00bc07188e3006600dc12d81f904ba0a7c13581c71206020401a887f0106239c09388eb068e1e0448780c311ee22f43a788d70226045406680c7060e0e64751879309fe185c3ea8d2c8187105c489826b038e240c2ad860f1bd60e6406183070c6e18f406388fb1a5e1d3c2ba4127882e244c0418bab11cd020e01780e311c600cc01b825b03f2097414f857d082e244c13581c71206020c040803510fe0edc189874f11ae044c08a80cd0f02243c12188eb0816107c21187a10f2637ac287812684870eb412143b7838e240c203840e84870d1c7018e8b076e0fcc1838327047e359408140e3806e092c20b8913006a0c2472b831b11be0f3c1ee80e311de071c48188e711d6128c1d6838f0596090c38486ea81c709ac4858033007216e407184bc88571c3c25185cf0f7d105e0e387451205038e23680e2877b1ed448e437b8df632f21b9c35107fe3232139c6631a5d087e1aa8a9a838f09ac485803700722f5c0cec8df01c71e0c47f40cb889a211c41784ed0e5611c2061c5eb014b0dcc3d040a38b4626c2050c9d51bd6272204fc5a30b7227b203fc919133901f604a809701c6105a03dc779202901663be899a80af187c63b40558c0e16ca017c685038e015c02c807b00fa01fc02a80c31c12385402b805900f601f403f805501863824017821b0e7a3c1c5a5409b8a9a14f4351402f8136245c04f80a1127606744918745005e1e4204dc09b125e171422b80ca813f026c49785b9013d00be1e7802f12362e6c35e892a813f01ec03e805700fe015402c8b4b014224ec0ce892306f60ef44a983c7124e027c1e783d104e624aa04fc19d1246028449d83bd12a60f1c49382f1014624cc332809b125e1bd4052809f043e12fc2428bc1062d0ef6215892b187a09ce04d80a1127600bc48d8b9b05da01441398359123d0dee03d807d00ae01fc02a8059013624bc017891b0e2a19d2051c09b125e16b42be802f1236027c03f807d00f6016402a80a500ae) (ReplayFast.packedGroup 6 0x1e04004817f0b9e029400580bf06b61e0c181804301420bc433d8081026603743c98319131a089451b40818732173c33d80830022020409085950e9a19f2041c04319fe337431b8793122a2912040c0110262049c0f7859280bb002401885cf014a02fc1ad808100ba0c1c04184850946127c3c181190252046c2ca8131184e19e40e24131802219f4093c7b31499046603a81190b2a04d40e5867d00221ecc17284288233121407d84f300221d3414381c481070d6c02e8307010200c42e781270b26165c08d8083038e1e0c62d8ec70ed5020e239851109ad01760408077017e150c02e8305001200c42e7835b0142020c06bc74d031102860e580fb026101760f9820b010201d400480310b9e029405f859301ae33745338485002e00441ca81c5090a01743b88a7916fe2a0202ec0a10eae017201ac74b0069020e29e867c8103002401885cf010605cc08c8081033a072c33e818718c9067608c80310b9e165c04081190062002404181730b9e02fc1ad80fb0cfa3194297811b09aa0c1c108835b060e002403982ad055213cc21e83951ef9020608c808100610466018800902e6173c05280bf06b61214251849b093e07f40ce81d100f2165408c884904120c1a0cec35b0f0607142ca80fb033a00420fec35b0cfa16440e581af026210f406a87f282e70d6c0b98189080208540e8807905ba07f210ac18908020d6c3d9844084231e0c045c08b042905ce2e7859301ae0872041c0310b9e020c0e881cb00f205cc1088593043b127c01a421183a201e41ad818905ba10040fec7b3087d05ce0e580090062029405f835b0e121c4c175875f087e05cc33e801101020fd40f7c485038905ce24f853d0101049e0938306810700c42e7835b0106126c24f84cb038e04d409b80fb01aa004403c82dd04120b0c21e408380121e0401885cf0b260d6c086863701060624200876a81071dac1e787a11436289c2da853680130d6c00481731d4600c42e7808303de07f400882e505a210f20fec5cf0cda164a0f7c0fb0ce21662041c01d0062029405f848509461e0c0e284a1010505ce0048172838f034c424813082e701dc01885cf06b61e1c753855102e60eb4250819d01062f3426a851b205105ce018867b0aa21e1c753801d0062173c05280bf06b605cc09881c709aa12143c181c4838f01d46df85130a3618020b9c5510f0e3a9c00e85cf0f06071424284dd0236165a050c9cf139a0d844bc40098f021e1c00e80310b9e029405f8ea7014205cc24284a3001204643c18e831222165443e8042801300c425184850f0e3a9c05081d1003a029405f835b00123a8c03c8307042207160218e8314d22442004c031094612143c38ea7014207442e780a5017e15440e286370b2a048400485130a363cc20e2c01d0f06010c7418915122105ce75380a10b9e05cc2a884dd030f04842cb417383a2173c1ad8ea30c6a01e40b983070412165c0908dbf1092317c26d41738b9e049e08c85968143072c04180a1179a0202050c3ad017e0d6c1fa8287071e0a04147828b05be15fc0a981291de9020e1d6849b093e00441fa8287071e0a2c0a940818b9e164a018c78100160294018801d017e0d6c086841b096a1e1c0418a4702fe00640508081079e10042018011024e27244e589c70c7205ca093c033005e147c3c38a4701e612d41788ae3062e1d1c6ad8c510f5e03a409387eb10ba061c03081650cbd061e01780330fd61fdc3394127844208a44c340818836043400e80a107321ecc220843f03960b943b340198f6600741ad83ad15920fe40408c2d087e072c1758019002e034c2bf40a182fe02843c98ab1005e00cc0bf8787148e03cc50c898d1416231c0938a2481030eb42554031830e0204052800b017e0d6c08684b50f0e291c0e2878103fa00c47eb88d5038e158c01780331b522f947098cb30ab22b9c35f86b70fae1fbc429825d0f9d071e7eb8787148e32cc0f781c7144907be3ba864315f20c3c2c441c7805e00cc17a82f30eea2f943c38a47021a2b9c310879f07da0c3c3f58a5b0b161fdc06781ee80631e1c52381c70eea0bc42ba80c7043a0c1c3c1804312420e3c1e787a100623c9210ec399075a1e4c4ea41fd8f0e291c25a81fd07323a8c1d684f5043a1e4c0e382f113a908763028ffd05e20f9c48a83810c6e04e42fe41fd896a1e1c52381fd043a3f5c6598be515ce15643c1822d0aee142c13282f11ffa128413382b30f3a004431b8c4484cf00bc01982f505e61fbc52d8b8503de11a47154265805e00cc6598be515ce15646d48e13089e1fac3eb8a5b108a214c2388cd30d5e09760748d48845b00bc01987831fae1e1c5238cb317ca1564063816b060e248412e8da91c261fac3eb87ef0fee214c40e80cf000a33840748f190b160c6411688fd092d09761788ddd1ff908763c181c70eea0bc42ba8043018e0c1c4908ddc83fb1e1c52386050f2a1e0c0e3877505e215d402180c70d9e0c1a0e3c033005e375c6d481c7140228944598cb3172a1e4c7c98f0c838f00bc0198da91bae1f343f587ef14b621144018b61115625fc0e3855f199e03bc10e41c78ae6367c2278b72838b043425a8781005e283451388cb0f0e291c20d8765148a3e143c98f9306660a9428687e118f6217c32f4187810204343c38a470302286c3c085368303)))) (q (q (ReplayFast.packedGroup 6 0x3cc2d180ff13de11b437d8f851fa6187c39b811b050510860eb83ad1fdd090e02c8a1713020d0c19f833912ca27742f589b28303266c1978059142e10844c08343067e0ce44b289dd1366090c00c8e030302286a121c2431422266c2108059142e26041a1833913660cbc3c7817f141e16d437e8d590ade1b0c234873500261cdc4b288af139233c408c836503c61334079873d0b4910864cd852f13360cbc02c8a1708421bec37789ef1426154446e89b28aa3016450b83350676277405f89648843016450b8a0f0b6a1e3c0bf899b115e154439b87350f260cbc1cc83a7084215bc032846d10c6197a2a8c9dd0e6a1cdc5078059142e16d43958a150f1e05fc4cd832f115e1e4c1cc856f0d8611b44f780bf12ca0cec4d9873d033e284c50d8ce303fe22242a8842902ca1a422b7c5730af6031c452856e8d7b2fec81846998d5e07fc2144695845e34ba247c2ed14a1120650d87b1011911266578008858b068c1c741d1915e0a8c09487fd0236217c08c86cb0d921b043c782c50d8a0edc133824b0ae615dc3bb86050c2e36ac05a82010cea07444ff810d02de112402789ef0b8e155439e8a13160a121424784e5090201d434a8c0b118910ee21c843b060d1a564ee8d6b0f6214da100c2a3115e046442a878f0ab2080434a86c10e561b243628577058a1ddc0f480b503a2224439e8a1284030a8c093881b005e08040f486bf1c251a5645782a30d96049c017881b040207a45d2468994261e0c3778a108d0b016450b832f067e0cd44c0824f1365150e2a1899a8d03016450b85b90b7a27bc00489648cfb32cc0c346799472007450946758aee3f4c067467399662e5422c4207840e1c1c723466385da10fc56081a1081d187637a8c1e8c2b1824644815a84172f9c34487930416142416141f792ae07da1ecc22907b20c52309c60f115e187c08d418b87b6062c213427f84862842055c54d0aa61f0c13f8ea3158206840ea89510155165e2e385968c1b08942e445f9868632aa2f5c1d706960eb41f987c30881165e251870916ca1b8c0818596880310043b645e7868e154c2a68b0b1031176e6a781168ba715a4073426380ee098a2e6c1cd01f204d22d9c0110a9a198c267413b8276082606782090ff9164601380230af102363a6874b031202322c5c75b0311160e27f87a682bb1cf402f41418e6e0462059c0b302ba05022c0c3a30439159e3038b6a8acb023c1c84563944a05fc2d945519532061c47a454f80ca218a29cc539065206bc4a843d3890a2c120d1c17509e503c602283d3034603c22a4cb55053d15164f88cc7143d0926093882c8347200c0ce415598ca055412481a3026914de29b80851435150e39a852e8a6f1a0c50d853716760c5a29bc79d143514be3c18a1084871e0c4cd40ff8e3603fa09bc9dd03ae0d6c50c898100b2285c50d852f136600244f7805308da16e439a82430b9604dc063857b0aee18843b8855d0abe094471b424380b2285c4f785b908da260419c81d706b627fc0798ef70aee18143ce80c70c6e184c62180dd0a9a154c1218ea3103211742e0452f80b2285c4ee81d712aa14bc4f7805308da16e469f8ef713fe03cc3028577018e184c06e80f90b12004431b854d188514be4ee81d70a472bc458f45118f02266a1c5c38b0231142e1fb88c489ff393447c409981320254124440b833a0cf640e822a825f073472a812e866f0cdc53f4117878a2342078c1c3067a102c078811689af040c6b7432186420312257c4af1351135604c834f16162c82265c811050d13263998731023112f65118a091fea18e400e8a16896f31ac4d244ab83de0672250c9990ac2266a24bc5cd140908e62f585e9122a08e2241c1d1023111c654b82a3076d11660c3811888af3a4421f431b81ca0cdc18d403380662e12017c02f1989113e019802f096d043e019802f021d080e017820281c300cc01780e0887b00bc241437d806600bc1be42d3806600bc1694257806600bc12b4429805e00cc3f64171806600bc0b8441f805e2bd220bc033005e2df2106c033005e08320eec033005e0772201c033005e160201dc02f006600ea1f8c033005e361a11cc02f04710f06017860c876f00bc760436f805e0dba076c02f01d90e2e019856486f700bc64e43658066176a142c02f00660a121b0c02f07150cce017883c820f00cc08343198066205218bc02f00661fd2187c033005e0fc2182c02f0066403a181c02f00661b4216fc02f00663a5209fc033005e04fa16ec0331b150b0e0178e7e857f00bc73d42b38066159a128c033005e0942156c02f00660d92154c02f16890a7e0178b76852300bc6b142818066333a133c03319490996017861484bb00bc0198cb4845b00cc0178cf4843b00bc0198c84842b00cc0178cde842300cc5a6420b806631a2104c0330fa107f601987ca83df00cc3e741d180661f1a0e2c033005e296a0cec033005e1fba0c3c02f00661faa0b9c033005e1f5a098c033005e1f92043c033005e021a094c02f0fa9049e01787e680cb00bc0324121805e1f8a08dc02f0fc1046601787de821300bc5af40e7805e297a052ce6f19322612050c5b913e5020639580808107039c040ca2f1b2609c4366405d8652042419240399fa2274a018cfc9147100261ad80310012002e2e78038801301741d683990062) (q (ReplayFast.packedGroup 6 0x1044610417d809a1c6c00e85550baa19ac35586a309be05f428d863283eb16f42b98575019a0fc20ecc58b03b107ce1ff85830f4e0c94167818883c7007400141d183e63cb20e3c1f50346301a0bfca4b148504de27484e3090504ae08d8e0e821738b409040038006266a083c22b03d6001c5a4405984961bdc1b5853515ad00a607e8c970b36129c5ef8c8d065a2fac0958321011e2332001c10713ba00a4507800312ca070c02c8a170682170c08588af040a05fc1ef878114322bcc0358187026e2f9c67e811882ff1e7c085413780d20c12001c0290f0628443c08a1902fe000c3c9410b8216266a08fc31314e203f433b8ab6819f04841f887fb0ce9000e0868059142e00a450785b5020e27744578dab074a0e9c39a81210ff6000c2b982170af5000e4cd810d00b2285c0148a0f020e277409b898106be0e9445783a70e6a019443181210ff604643c785b508c611b423489ef0cbe013438d81b303a2078c00180cf023e173c0e3849b09b5074639a82671b3e100c2ba4137820e27741d288af074e1cd4032886302421f7402c8a17026e00a450785b50dfa090c0fd81d084871bfc32f80490846097a0ecc7ad0eb61d6452b4107820e266a0c5c3b307f2386c47c81a914f505c636e86e10d7212520b2c2bd04ad0186152883b10ba21c41d4806102d2059412c8738820f062c0b88a1304a626cc0ec8a150052283c0838a1b183a2bcc121824f13920eb43a088c502c6309c53581a50f06166c1e98a10849f062c50987811432016450b8029141e22bc678824e84b315ec236865e8487286c3c08a1904a61a0420d80290485094e129818b83b2062a129c1d904a6176450d42538f0228645098029141e2bcc02c8a17115e14c44e48cf11b6e093e08a852e816302c40fe424398ce0a0a0f2c0d70f66350401a41d98f061e0450c871f00bd05c602c8689142d045639b8428812305d400b402984fe093c04889dd115e04540b8855900ae00a450d87371966011e187879e8053011c4d9824f0d82090c3d8805f00521e9a0c5c73d142905c60b88a13049e1b040ae4171849e045404889dd0a86016450b87c90dde1abc0c589ef02e21aca0c5c6af00b2285c37789ff049e02444ee82610f3607fc29b417180b2285c71b81e503a104564cd8059008e26cc1218a170b3a168c2de85b913fe25944f7892901fa165c10d85991c4e284a05cc5550b8e0762023c09113ba266c58b8059142e02444ee8335084222bc50d878114321f2412c89ef04a614fc02389ff0902150c4e4839f07a20bc41ae8cf70702062c08c80b91625011e02c8a17115e04542ac848d09621bd40b886bb17c212e425f80e908ca011c0fe87da84a7286c3c08a190f62016450b809113ba0cd4121825284b3286c3c08a190f62016450b809113ba0cd4121855504a709641cf8ad307a2109c302825284c3155450d87b1012227742e3848104c1108602c8a17012227742ce85a30b7227fc4f785550f0228642108a1b09021ec4130c26117162722210c091162e27721f6ccd90ae50a860c38e25060509661e389c88347068c1cb424f8a222862121caf108ce286a110c7c3184a045a100c2ed0db10246048899a83031bdc1a686b703fe2f143cf879d0332095a0b1c3f50b8104563a28a1281230244085ca1b020f15443c180f38e7e017a048c5510216154408389b30302090c4b2898100b2285c09b80910d0622bc3c18a11022a27bc21089ff01e6388c7c98b950402096439b8672822b06041218965130222bc236824f0e6a15dc7e9816f0192217442f82dd02360a8c366409180b2285c08a8059142e024434441078f861e7c53483cf13920eb40e48163020d07261768359087d058e02c8a17022b260437e852e820f29a44e483ad0aa21e7c1e787c30216260408a8107039e25941ad844082170d64372410780b2285c2a881370f3e0fb43ce863714d215b43e1841b0d06041c4f78555022a073c35486ab0c0a171c3c9810b13fd0456462840f02c5041e02c8a170b8a0114695841b062e0454150810682c7284c5e28a14822b016450b85ad083601142fc80e5044204546868163039219f4407456f8e6a046a2b6c3ef0f3d15463c08a18884310842e383fb161608bc66e44218b2e284c1a38059142e0c9410d8f070a5d0a0e3c788af141e05fc105424f80b2285c1278c3d07fe286a127c701068e0c94562821b01ba2ebc68681f9018e15b459c830684871e0c5ea8a110e56231450a418180b2285c2da8283141d04de0c0832f00b2285c09b89b3066a0cec19c89dd12ca26040eb8b9b0f16093a09bc1811336090c14181370a5d0a0e02c8a170b4616e42de89ff13de11244b241378486060402c8a17026e0d0c3e1891d049f286c4c0818113360cbc372413784861e3c0c0899b12ca093c1de841b0f8604da127c9650486106c184818113360cbc02c8a170496093c05f834513fe03cc4f7883908da3e147e987370c25090e12189c90302266c1978059142e22bc4ee833f068226044b2868513fe03cc2d18783142203fc4f7846d0df63e147e9872b0c3e2854266873d18e611c2121c99b0a5e266c0c08243065e016450b828312ca0d0419d89dd13660eb41f987c316310a0e4cd81810486016450b828313660cd421089dc850704344cd81810486092c341832f00b2285c457824f13fe) (ReplayFast.packedGroup 6 0x832072c8c9132e264424081e30ac2163c5cd895901ca2ea4315c7451341163e3a5858e8c2b1584398861482c31c240b04629847e0582313c5c300210b3649482cd0625180632b8bc917d10ea63798d1881031c7c04043778eea0ea2157c55b055d06de0db8376831707940c545e38bc618ca00bc5e3002d000e30080028bff17fc00146259f8a000a0a9c153000513de27b80028c3f18b400145f78bee000a2fac5f50005052e0a5800282a30544001461b8c56000a309c6710005180e33080028bfb197400145fb8cb6000a2fcc629000517a631380028bc3189400144f989f2000a27dc66d000513c6278800289eb13ec001444f89ea000a011c023089d0efe30783be81031b0404041b986be06e22efc3590cc517663c78c62850b1cd414245638bc6158a2c0c3a10b010dde32783768447088c26145a58b7a2e620c1c1831509100e257891087e3100c57042fd85fa0982065c50d01950a6e380829a81c30d2c2d2407d8d3601f2000c00101c103fe1a580fe86e31c6c1b8419f877a067a1e1c7bb0785034638780d0876f009c1f84025804a0eda1fdc3fb1c95062e1e3818a8a2f0d1c755421f843e145a289c70510990c8e289832281b31c1406c41598b9605622e7c71b1d4915ae2b584c28b87171c65b40a38146138a188c3110a2116fe65d89f684d309a426145218a4227da2c4cdfd13ed12ce74b84f280cf019c26144af98b205fa250c90d08410cae4728ae0847b1cfc009409d8bf6000a00ec5fd00050056636856d065e26541a08959013a266403f823d095e00744cb804d002a1c3c5658ded0965007604e8999047a007204ecc6d0ada26541a089591b4239da00ec99d0b7e15b4197857d00fe0cac4d0857d18da15b4197801d013a162200ecc6d0ada0cbc250801d135221b43d0432b8afa2fa406e832b1cca0f3c2508af9121108f64ce857d00fe31b42b6821b047626842e189970dea123411e45c398da15b411d8995068200544ac44af8ada0d044ac80f9065e3b74195856d080e12ba2e0c6030005162e37a8d20858b08cc19540158ada31b438d8ea5009a0cbc2c580150b9a30ec29d86e6802b0cbc2b68c6d058a162c00a89a9133a06440aacb611331005638d8ea5009a00540c881550f45162e636804d0e3617542e7899d1332162c4d4801d1152000a2c5c5cf0baa1662209c407064d0b160be873f135226544d38c6d0ada0b144ce819108232e244cc42c58ada31b438d8ea505890d564808002858b0b140be8995068225642b6832f0eaa10445e942c58ada31b44ca834112b205f411b899913521e7c3ce8bab115a0f3c31b89930006304437384f908262d3c425417d932a0d044ac8c6d0ada0b140be82379a5e08bc11b8354858b162c001899d134e15b416285bb980226a2162c013058905f62c58999132a2684636856d00060d044ac88ad1352268c30e89970e363a943d8817c8b17268c4ca834112b22684636856d003a26a42c589990b3216ec30e89968b7728fc0268c3b0aaa17542d7c53b1b3516664cc8b611339162e07e8e010322265c37a8b0f17190d5607e83550651160e0f587d284d70c941a3834f016d016613580588adb09ac52744b784d612da25ec26b09790e261358388807309ac01c450184d614020dcc26b0371154613587f887cb09ac1f2454384d616ba29fc26b0e41053e135814e83a709ac0e9453784d6408229ac26b1f0d0dae135836a8a6309ac4c5452f84d6288a288c26b13cd13ce1358a3a86cf09ac1b3436984d60da2271c26b1379136e1358784898709ac52044bf84d627e2258c26b1411126613585de892b09ac2f0448184d62692233c26b12dd108e1358a34884309ac516441f84d61c72206cb4307f62b1405b440984d6288c52086170e7e05fc20d84090c6e18f400188c50ff230f460844098e7e1e740bf4403804e3e1445543d182562ed21d4c5e90bde064c724424f849e282a1aec35d134d093e00e80030ac22ac41278c4b12e10e5e27685ee86bb18244ce42d99c6a0b62190ca1f146e182481f42fd84d6053c0c8869c858f04ac34842c5803a000c7c08aaf13390a0e19981691bd109fe51b89bf0c3628ba12cc71b009a17546cd41e184d63a644de81e113cd071e7178b07133d068e2b98027083d004e00981a30e9a102400e8259038e24b417e827e834709ac0488784831309ac520801d000618dc0c48a4918de282a009c74504d61024196821b0122068c119801283470a0c204832d03460912141c26b01221024193832d058e0e3c17e878484b3361414182c483471024196823b0122017c0a4ca2f04b228da009cf35178e3a0c36e8013146d024613583211ad21024048832d058e07446038327029200743cd83c706ba36ac11d8e3306aa1b540a78463034610c42b94321864205221aec74504890c861e38399003a16ea0d1c1890b2a166c261874b16210246204801d0122068c1c740918122102400e82cb0507361414a807309e50246204801d01220a2c14140919e160242141c277078e0a0c082876685070524130801d06421264141432181ba00740018c6f1c32288414185e50e4a1adc3a28a1e85071e4c1cc827f95f61d2c0d2801084c309ac5234091871e02441cb425984d6290481c832c84a70d044b9424f84d629044b889e9003a000c1278a2515621032127c0350f62))) (q (ReplayFast.packedGroup 6 0x11be2ad846f1a6103ae32b80ea8d373f4c311468f8f3a2a642958bbe8d171dcc179850f08e119fe308867e864b17ec192468980d6046232ec65d13bd1a16227867100051a064cb8999134219f62b0864d1bdd19de4ca834112b119d620381b08cc30be40fe465d944e0f5c4e5402583d20092274c4270f3e3b544b944e785f20de454784e909ce12aa31fc8ad0f3a18f450045f78dde28c22b6ca2713be2c5c4da453392c20d044ec4519867e260c4bf8c8312f1130e4f5833f131d0176119805c896f08fc02e44478c7e07121c9c4f9013909be26180e3144909b62f0860b1d460bac32c8446839709b4137871b00a1063e0e582ed0ede2cc40c78519035e069c00e42e78e7e0652073c0e7033a395c40180ee859f075c17382cf173503460688480861729d414487e902c617dc1c9420d980a1b7436d8229041904e62e5853281cb13e43f4865c81a303442b68661096e03941cc82ed0e8e0d5c6d08bb881a3268433084b70ada04e437a80d1132d04e64c880351352268409c89a315ae0c2c3cf4139896e264401a89a901ca0e6419786610ada0bb4528899d021a106c38f8675008204e44d38af3183a36a40b98875030e185c15280610e7233c410880688ceb1c7c25b8991006a26a40728399065e19842b682ed14a2267444b841b0b6a04e44d387350c2e338c5798c1d0e6e061c08c83a300c114ce11785328ce30544462466d8766198e3dd85e90f31039625b86610ada0cbc17680e514a2267409c889d134d04e66d08dca81cb264401a89a90ada03944ce8663134e0f141d9899307ce1e8431b863d0c3604e45f8466381ca22744ce40e58ada36840724661950e120232ec60b060313e42fe809c85cf1eec61c82e70601196e227809c859f0ecc3178f7d05a222e41104231845e1a9a068c68f0e360bb416782310e8e0342327c14b000518e60b183908c6707bc43043258bd20272006d0130019054e0a985fe85831e9c3a58a7082471edc16882c115d20b3c09142c185a20b8c16081238aaa1edc3c0832d064a0dac09186ac834b0694196462d98e20d92315c07700e6178a30ac4bf0a7e2daa305c5e10bf201e22d7c5af09b917d646480511bda2f2a006c00d0021174e0e7840e84031f0c100458f82a2180c2ff45878a9a17f4354456980f6130a2abc7bb07661e6431882eb0ede30fc2c386a108ba004227dc555173d114638a87c305da073c59a8450899316746b9853e88bf3a8c2a984ce82eb17ec04e85ff02ea36fc577859b08be066c25484fc827304e42ff44919b1a3b4c241c1050a2d0c562e085ff0a2a219a0d4c315165d05360a68d85094e06940d4859a884b1c545e582d1186d1076022865e87b7187c1ed438f8c7a082a0cac1951cf90a9e1f9838f1d1633e421f8c07054d0f6e30d807883a3167464b826080fb02540e8807c87ab1ee43c083b3063236f41c8861f0c3622140a885f500f221ec5ae82eb0022054c21f8443094a076c091859a87371ee4176806317950e0e0e2882f0d622a3c5a4800708a62e3462686f308150dd601480fd1f6208621aec36b06490c663dc8fdc862b1d2410c42b38f720ecc75487990e8e155a14cc2810eed086630984fb002108263648c05063106d630c867e832b1b0403d886e8293017c0ca805f02921e04517414980be2f1c0f18781144a181c0f1805f144a18e400989d5147a1cbc39688c70ac23e1423480e8827b124468340e98eee352c17b813e812303241db408d8e8a1cfc02f80d70e961d345388011020a052201ac7450e7e02444cf8e7303c6156c24089a10122267c37789a303c62a8c01a89950f5203a444b8f07160a07b4396872f027a264c04683c713322674524807f195a37ec249812a827b12044d08091133e1bbc44b81e306da0be471787a314e6035c31b899d1332182c5fc848281d302444cf8035090239cc09e8091133e06d473980e9090226844d186ef02fa264c0f189a1006a265444b82091332035c4c88e2f179e2a8c41285d281af035c3d14209934202443d281e300e234244ce8a731c5d06d6048899f036a03cc4d341b58902078c3cd87a9078e02344ce8431031b181c6c840e98122267c01a84811ce603a409ec56d14e60052074c035132a264c0f189a3112e03a42ad8035132a264c1ce839b0122267c0f189a30f4a268444b8aa3099a0be41ba81370e4903a61ea813d07060e042128427053209ec3ba82f9036a063409b85f0812302443bf80e882fb1adc55640e9806a269c7c08deb03c502464d0873f134600d44ca8481112e078c1b6877f134e05f404889910e621ccc1e3899d06ba01043c983a709920dbc08d880701d21dd415983d9044e0c541ed841d038a18ec34540e9929a2a8c17a813706ed00d60f28034808326742da8480806b01044c88999006a26742408a4903c6386407482190ac201fc44b873f134615a44a689a70316264c717860716ce182c64a82088083078c01a873f134601044d381e50ad326742408897133201fc30a4041806a267424081e3173a079413089991272181c5b383510082256201ac3bd090200d42b489751192265c37a862a8ad3120401a86f70c5503965438b9b096d00d64c8803512ea1cfc4d18745178a268201ac9910f6a03944cc808d1c5e078c39f89a31192265c44b80350e8a06144d086b70eee15a460286db16aa) (q (ReplayFast.packedGroup 6 0xbb438d87b918060f145e5879914ee0b4444c417b80fe0bb438d87b918060f1468588c516520b24263406d862a26a40c78495031a0d8c1928195041a01fc3dc834f00da05ec10c85950b26066c04e85c10c3e36fa106c18d1d7a2f1c0c78abb133a265c4c889a11bf230741064363831e12540c683250e8608642ca8ca9084d0c9615d818f831e01fc0eb83630b960f0c2ed431583ca01fa0c7c315031a063c19242a780fe0ecc153432580fe0d3c46481951d7a2f1c4cf807f11920bb44d1899713422a5c56b81f90436072a18ac18d00fe23240c78bc70a7e0c9403f855b0eee267c71783190c0a15cc2368996831f063418a818f06490c5603f82ed0f720d3c159c8c503b3073c1fe8444831f1e94462809703de38bc54a418d89921c2c03f82ed0f7206342158c03078a103c59482c90a01063626484c500fe0bb438584d50e7a07643dc818d1a160acc2968e2f081e063c4d48315143a26dc2b889cc862b156c6408c011441063603f82ed0e16135424a818d0e7a0c520c6c99f0ab626740c68996862b1c2c3a4868d0432129c2808b3f06291326262807f05da1c2c46484d50e7a092c3a48747045e0044264856d0a0e267a2e1c07f076616360b184428adb01fc0e785e90441141e66d89a3132e156c37d846d132225343968a9d0ae6184423844d5869e24d40288abe898b1cf40ca43bb8b8e0eea260cb0b001911ae58584c0888f01fc1f98dbc80db01fc1a783b307e622345fd8dbd09aa01b42c6829481cf0bc435787890eee37e42ae80e687933c6448a439380fe0ecc1c942578792095a205c4f50b810e4e20587690726086461388f887270e4c35644278b2616540cd8b3f0b81107e2c9819b0139102e03f861f0c3601e4185c28906150eee01f862687732c344ba439d99621dda0f7c07f0f76058c0f74397967e12b20f7ce9b0c6207ba1bcc66d00fd0d761fd8010861b20c417c8ba103fa11a434d8f8485c715644cc4117822e01fa0f7cfdd00fd045e30181ef022d01fe03f878100690b6e31d8446857f19a43358a711d6502ce2ad857308d215d454e846f0eee0bc4019880b10b202cc1cb4123836a024203fc7811352048c03f8781057730044ce40ef900a03ba131c263066a05aa155cc011bc50a6664f817e80ff0b6c77d807f0dca1e7c13d83d70085097671a81870fee16d4195825d02322e8415b821684f719c413d861b0d0909ee44083bb07220e542038289002201e427c861f0c9d098e2da89b4838307041ce842680671dd46f8803282e3156c0b8407f8efe01fc0ca424184820b3410c417582320ea4133407f80fe3bea0b8c5750166352a03fc79d024605c431e86510c9a194c4ef8a21143a28042ad807f143e1bbc2b68b1715462b5c3cf8b3b043607b41e7840b065a1e040ba417182e2191c324807f178e098c45189e513c2278c37786db15ae1e7c15e82a90536095c1c1837904f60a6214dc2bf0619098e3c0899f02e201fc3c086470c920aec4d18bab06121e7c1ef8087104e26847838f8b0705090649480fd04360ee42cd407f85b601fc31b81230f022eac155899300522fd4280407f82461e0403f41ef8c36196a0b8c12314a905ae2da89de824701ec3c089a90f022654372812302d609cc3c08171132900ee6cb8adb017600ea0b8c7050f021dfc7748b3b056a354c0ce88510f6e1e7c1e78e9b0c621e641dd81ef1d06098c20f88c50ec212d445681710baa086c1ae41ef96760ad46a9819d103a156c1258309133e1e943bb822b1e0d05ae39e8122826f156c0228cd7027e0a6c2b986f90a0e04da09fc46b08ca04de3168118821f1cbc377872d0ab61ac408786cd0aee15cc0b586b104a204dc262410f88d20edc0f7813f0c22043c6a5412382463bea0bac0fd00b1048e3bf82db04e61e044ca82410dca0b8c0ba8ebd0b8e048a0bac6e50f020b8c0ba82410e0e167438e8123807e170c0088405024618c43cb8bd08e3b14fc5788d2e8e0f2f1c38389a10db61e742428bfc8e0f2aec2ad8bc70eee2f1c4cf89a1132e1b6c3598b3b0f3a1e7c6608489055207b405a81fc8dff168c2e8ca030dde2812171c1750f021c8a0bac6e50f6e17a417185fb0bfe34bc7d786a90aa617440ba87988ba317a43db85d085c71e044ca82e304e51bae3778b8c85c717a43c082410dca1edc3cc83bb0dd60b8c20fc41f04c51bae2f487b70f320eec2a986eb0dfe17f4091801085c7154c5e382e3134226643838fb285c72ba437f82e30bfa1d72387c9991f6626822a7c0cd0a9d090612086e489cf0fac1f4855b19020bdc27342418f02265412082739756010a120c7810f3e0f3c387871d04820dac3a3800c848309cc120470f8f021c3c391c8ad13311c86197867718da2b2c07c840e8e3b08ec44a840e8e1f1bac207470d8ab62512383ccef133d0c963db85e90bf60c942ff8fa703361b442cd85cb167d16de38485b68e0b1edc2f486850ba1007e4d7801f13611bfe35186a91f7e17fa375c5e90b1d1b963c086e513511b9e7c780428dcb1e0415546e3866a270236ec5fb1a5d1b6633b823718d905960cc81648da317ec2c946cf8c6e0e4c008422b83da08aa364c5fd002112ae23484aa890f22b41b040b18b7215642438b6f1982133405846c59102004235cc60300211ab600881510bfd1a8619f8341066a26144b48237136d) (ReplayFast.packedGroup 6 0x15ae2c7867106021b122b3cda9030d158e45383fb1bc1005e00b862a84df005c1374557802e178a11ec0170479102600b8408849f005c1274321802e0c822a8c0171eb5153e00b856a84ff005c13f4189802e0622009c0170025150e00b85628a73005c6a3452d802e3a7a111c0170445020600b80808107005c041404b802e012a285c0170ec9141e00b8a9e8a03005c55444eb802e1542157c017055d09c600b827089cf005c7c844db802e2d8a26ac0171b250bbe00b82ee84d3005c13443cd802e0f32264c0171e49131e00b8f5c8933005c7b74497802e3ff2225c0171ef5111e00b8fac886f005c7e7442f802e3e7a033c01700cd109e00b88c6883f005c51e43ff802e26fa1f6c01713d10f6e00b89a687ab005c4b843cb802e28da1e4c01714490f1600b8a448787005c4fd43c1802e282a1ddc0170c690ece00b83ca8763005c517439d802e26321cdc7370add0e4e31b85c086f319c41c8828702c60dc610c836989f217021b1c2190b810d4600b8a3703fe067440e817310b628f4600810715ad0c9637780a70e6a1cdc1928e0b07c20514124c24905b10c9637786af03fe029c34c8087074e20b42758792863f0c5418cc3a31b490c5639b86ef0d5e07fc39a8429043a241216ac58f0ce217fc3a186c885a317ec20f42cf85a6371c08c425784ae2b6a165c77505f2175c14f8173038a306442d888303f90b26326831e831f07540c742bd8c4a06c215dc6bd1d990a9e00b8afd14890a560a7837104c109ee3e181d712aa1a52122cb8d15ae1e7c15e829e84630a7c58242298c1e0fc410142218bf6171c2aa8fa70d4a17fc3e18fae841b3e9c0f7c743045d076e6c887770b4a1a2a012c6cd054600920e8c5d70ce5071e00b84da834b17ec1a9418f8762163208bc7c305da0d3c0ec840e81af05442c78d710c1501fe176870b1665007e79580178efe1e0400f80d7002e01fc3dd842f1b42045c317863105d6062e32c8442822f01fc3dd81170f31007e0ca80d7003e005c03f842f0bd201fc3318117886e2bc4110401f803e035e01a89a8803f007c4cf406d82c600440e78440803f01b403f80170f76007c0eb80d70766117403f81d70f76368422182eb0e4618c42e5823081af01b406b89a2803f0c2403f8017003e0da421740d7861238bc225406d802e01b403f899106a210ba036c01f12ea268c4ac801700da267c00b868301ae005c2aa807f0f761cbc44b89930ab6320426682f903ea181408b87988297139c56d4117912e01fc00b87bb085e10dc354863709ce1e8206bc6fd0a7e1cbc44b89970ab61cb423680451bee153c2bb406d9322267c03f87bb00da111c456899905960eea036c07f076614fc4cb855b08da0fb200bc781002d018e0a780090d39005e240877f00c6078c4d4859900c6078c00f80171c9e01fc28580d6802f007c00b806303c601fc05b804300da0b5406bc3d500fd01b600f8e83178e3daa031c03513522674031855b00fe01b41d983190c0a373204dc14f0cf61a72031c31500b716ec4ce40178f0201fc3dc806301ae026c1d983f3111a111c702805b17f6117422182eb052a301c767801703060c6206bc063003e01fc04d83b307e6111c5ff828f0e7a23141228ece8137018c06b801f1c9d01ee2ce814f03a2296407e83510a72323a031c063006a18fc4d4406380c6007c0f1805b1c9d018e03f801f0e7e018c03d83b307e622345ff873d118a36040d2407b935201b600f80b7115a271a031c73f003e09ec727405b80fe1ee41d983f3111a0a9c0a5815106a2076c18c844305d60f6a00fc77f00da1e044cc806300fe016c00f807b0ac2026c08b89a8813701fc2d589a880f7007c0f189a880c7016c00f8a731df5016e03687811332007c03d805b00c6158403f809b022f062c71787451681026e00f89a880f7007c036807f05da0d3c77d807f0f721e8c1ff8c1716a1018e3c0873f1351016e00f81e31df5007e036807f00f6018c4648781003e0de4340807f0e16155a00fc78100da266404d864d0ac2007c03f8063119201b43cd805b031e150c7178777022e1ac45b641179fc226ea04dc01f0f36016c031818f00fe23243dc806d0f0217a47178499022e1d2404d80110c0615b20c7c2cf00fd045e5e38e1280c7016c3c08117003e01fc17687b900da063c03181c7140a1d1c03f83b30b86058c6148010838f2d8452a418f9c5e010c171818d073a38bc3bb86b113761ffc510418d879226da08bc01f0dae2f1c036805b0f361e0408b818d0dda1c6c387418d873601fa08bce2f00861ddc5348d56803f1e0439e89a100b601fc3c0873d00f601b40c688c91d7a2aec08b801f031e1d040f7418f8ab6034471780430eee250424b82290c9a0f0208bc5e9022e23120c6c781057601b43c082e30726016c3c081c680b701ec106806d00fe016c464818d0f021a020c6c07f0f720bb41a781d9119201b42f483fb002215342fe853680b701ec02d818d031d0836765807e831f01fc3c08ecb1341063636b806d0f361e040c689990dae3af45e38b611fc5063603f83fb05da1ee438d8bca80b701fc1a782ed0f7223141fe805b088901b63c0877f062a01b44d4417b8ab6159a036c18f00fe01b40bd80fd16860aec10c859b17aa2a4473b417b80fe0aec3cf83cf07aa1b9a036c18f031a0c54036817b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0174139812a1d1c09c400b801612020a8c2590a76091a0a3c0df06d6045e08284128017002c4d440d98b72080a005c00b022e0db402c889707b62654307855b0f260e941d38b3b1aa60ad416781c50a1a140c40486970af1002e4d4811700b2026c0e383db1342002c4cc867d132e054406c400b87b6225c20d836d0136071c0058997028e0fdc0c0818e828f0f6c0e3809b0016265c44b841b06da051c0c7c9590ab637ac2cf85a50585060633381cf0f86172c07d84cf0d4e06c42a981770aad051e3e185cb03ae16cc172845d028e0e646ec8d4e8017083c005415181360fdc0e38451039e1c4c3e18deb0732110c1758a7717fe159410984750da9036600588c508360db446488ad140e06044bf400b8e261f0c06c8151031e013c00581a91d2210d4575418f81b2171c38985550f86137423c849f0aae0044172818e83531f0c7f281d708ba08ba0a8c0d90b8e1f0c10082ed0aae07542ee818e822f12044d4811702a2347208bc151022e01620a8c9a902a2016404d81c70d82225c1ed89a11326183c0f589990352083e0e787c30aaa07320f5c60f172a2b6c65985810f25073633385c70d55054624083db039a05443028059038e1b0444b89a91342264c0d4c9970dea1e4c0d483a10746167c01741cd93520f6c04d81510c0a26847208993112e181446289a303521bdc464897483531e4c1d187890879062e4e789c70cfa27120a8c15100b2071c360889713520f6c4d08993132e1bd43c4859f1bd60e841d1843d005d05460a8815580b21c8c4d441518136071c02c80d91c8a0f6a08bce4515b103662e385550f861a8c11782e509f5016602c848080fb18dc5594059838e0164381809b022e0554207860302a203642c785c10c0a24c41ed87930daa0e6403e40d982a2180c04b81c70aaa163c2f0860b0b82062c027873d01b213f20c5c703041e1cf45e186d482ab0554381840f0c0605440c5858f0b8217e449886d5079a01f639e807c831707340a88603012e15542ea85130d4a178439e84fd0b81055620780d787ee035a08bc9a900b2026c0e386c11326045c0aa899507ae26641ed8897172a168c0a2818b1c6a00ba0aac99913261cf44d1815512b216c40c5c3db0e66266444b818a82ab26641ed889702aa027c399818b972a32cc7c98142822f071c37381171b8505567f28603081d045e38187470bf6045c2078b0b0352073c0828beb0579016624089a90316026c0e3889707b601644cc82e30b463e4c2eb80e5132a2cec33982970c161ccc71a89a30ad62a82072c9a106da055202cc9a10316026c18580e513461adc4ca85fb0afa0f6c44b86830f922cec3cf879d162e0f3c55083e11a5e0c5c02c85290a561c94626836f03d60cf2185c9a106da026c0e3815588360c2c4d18155030225d207cc8810022180c0e680f90ce909662aa825881cb039433885fb0bfe170430584f50512231478584ac861723142c785e10616182a0c5c9a903161202159c7c305da0aca14ec6050725062e04d818b069e0f6c04f8683112e26844c9899905c6265c7c98789172a123465985d717521bd409881c502e6074435d880d10c60e84674854709720a74232866107090d3e0c5809b069e0f6c44b89951326266417183d70b4605143c48e3503a10d3e1ed87c30aaa225c4c9899905c6168c7c985d70f1219cc14b87330c16268c46281cf0c061aa20c5cdc30afa026c34181c703160d5c4d08993132e268c35b86f50db6122c3ce879f0f120fac18b418b81361f0c0e3835707b626844c9834f12ea11f44c88da107261814305879305d60e640c543938bf60c0404e819b09ea166c082902f02050d3e4c987c305da23140e78da114d211141a7899086af1f0c2fd8fa709f60bac305421787960f0c1e0861d083d060e37b86f512f9055617682010f863a44212409b890226742dd809a816f14043cf409b9352010405b83db0726026c20889948137026c3a38749043200440a888970bfe18143c987cd054a265420b877a816f26742dd8041016e04940aa89a8824b1d1c1ab80950c26049204dc09b04c102de72780411352071c60080b70e921e7431b81258e8e058c00881510b8217fc0c18515077502de09286e68083010405b821702fe10240ca89f70a5e30041bcc36316c212c21b1c67106f23a44227874306c5085e4d4899d042e26a44ce83db008202dc2da841b0c2e2b343c983991c9e26844ba820b030218dc31e8277134501060208480881314442048194808326a44ce8041042f16d41ed81c70d82185c56688890f261f3415289950f922cec20b8187005e1fdc28680690ae615ec0e182168727185c7204041808226721c3c63704ed0106020815483e31e742278392808301044ce81f107b50aee2b182bb05fe3a4427b84a508ee11820f8c5b50afa0db420d8c010c2e2b3444487930f9a1e741cc82a50c6e09dc15d89a31322268435b879f0e6236a414d833302e62b5c626816910a61bd40f8857a85770fcc70282ba84ef19c42e084f90c7101064ce841b0082225c1ed89931346185c2da820b0e661cc43238cf1028708743cf4041838e1b0438f889707b6264c020861718022224678879315e61e241cc83a1026200bc406850d00d21b9c2b981b30eea157c8188143079e2c2c1c3827714e915b6264879c82cb1e7c3ce816515ad) (ReplayFast.packedGroup 6 0x8240558a690dde1abc4d7846d1c6e25dc0fd86f9046605ba055c00b0f86017c1ac80ab04da230c12c420994d2256a0edc6af0dde1cdc55d80610836011c4d58df90202076c103c2831bd5076e02f86ef0d5e1a0c0a889c508da38dc0aa895d02f208240ed417983f61be4319816e82ab002c2fd87c303ae0d6c2e5826d0d4d054610782588203002c2c485bd00122572030c00b0836011c0318a63008e018451c8a271196275c4e086af0dde33c439a82f10e6e04643bb8c0504cd01860238061139e287c4dc87370c2e33c460e87350f9a0552030c0470afa1abc377832b19c61cdc0ff806102f2036c4da884305e2375c18b40e38016084c1a38150808f011c1e28ad901c604045d583ec82030f14005834707960ec435786ef03fe1e24213827b07aa16f410385c7041e084c6a6855b020211bc46481c5009e139423186cd1fa60a8c08d420787aa16f41e583b10d5e1bbc0ff84270d060f0c13882ef03f2081c1ce8ca70df207ec28482330a8d081e005834707960bb481c81ca808f081c0238a31052b345c3cf4047840e038c02389d713d62b4c02f86050c1e1b741108392808f081c0238289939e09d65d589e2808f081c07186ef1576011c02f831f0e6a1cdc13a825507261814569879312f627641d181751b2109d600586dd0d5e092c1a4832512be16f412a89d9072611b471b86050af607e434f879284ab171c01f87430c4d011e10386af0dde07fc39b8abb0e6a011c4e1420781c6095451889cd00161e241a3827b12d216f41038deb1aa6156c080860f07460e842b9850d1c110956071825504ea273a142c20f0c4d09d639b800b11760d1c13d896b040e09ae2de855b0c1e37a426680c903e90956005834701c61abc3778abb0e6e09544eb820704f6156c3078973099a1ddc17c81f484bb002c3e1834703b20966462805e84ab1bbc55d80e300860c7c103423386ca2172109c00b0b8e00fc6a686d0840f002c02f83470f86081c136820c840f002c3e1834700be0546136839281c7038c1e58ad9078a0ec41e487891b6e2bcc0a883ed085e070412e415187960f140a883b0838f0f2c1d886ef07f6071c1d883d30795038e0718e83157603d40e68a8903ba002c35787350e6e338c0ff820101b60c7c4ef865d04820e7c27442019396125c4e185bf060a0df207ac00b00be23143a0848281c7092c07181cd15121bbc54481cd157603d40eec9d70a162b4c4f540f58e6e03d20e6ca1f0c2e40fa07ac3251386036c4ef40e38016106c1fd80e31d7a0a5407a80bf036200840e6814d038e017a0e6c6ef139e287c30b87cd03670a143cf40e387f62aec0d98a39144e275c51886410a16017c39b83d3038e156c0718203099a048c2b941c7843232a42cd41b38016106c0308abb0692071c50e8f150f1216d46788db715e61e4c02f8c01038a0e641d0811b0a1a01a42bd81b3018e2c741838b0b09f21ca20e3c41b00c22aec39b8151143e16d430b873519e21f340a14061939e272c24b89cd0b7e338c57987930e5601844448186836317dc51c41a18e6e036c4c1847d1369063e1e28181888e1e7a0bcc31f143e18f401841559b522d2a0a8cf070f3e086c1e7826a829b28c450e84a10c120e3a0a3c9cf113e275c19289cc827f278c45189e1138627ac4ef86ef02731cdc06d402980520dd42028218820b0ebc61141038bf60d52080c3eb120903967c981d081bf13641df40d18b7226ba020c2890c1500d62c783010021005632b83eb0f41002e240800b006a03443908014806b1204005801501a23b2c56783b8802b00d424080410016034419789a9002a0ee433b82ed0f86071c100871502021e7c1e78445087e07541d988c904e900564d480151332268402086830016043406f899518da0cfc0a88997091a1bd42d686010206195459d82a081bf04344d483db002a26644d0889700821a0c00580df12ea1bdc0e382e30b46080c65980e50bae264c3c48e510c6e3f944cb848d0606095437041038b5a162a080c3f308ad037e3e182ed001603445cd8b0b187e1c540e340c597aa231204aca4909920f041e5858b0785016e52489c71fd2162c4e240158902005400580d1065e016c3e1827b07720bb40e38715056617d202dc6d901a10056240805b00160cbc06881c701be0ee400a82ed02721c5404a8051092a37b410c85930b2a04147a640958016034400a83b902020cbc176813901ea03140828103012a13dc1ae413984661c5a062c0c50432166a080c3f3057503d624d849f16160bfa06fc00b002a034419780fd1c0a03144d4899d180203f410c859b01ea323206dccf11b6e1a62062c01501a210344c940b98aaa02e40e681a11ce9002e01a800a813710045cd4095893630aa047c3c10a022b6a039c8ad0781016656d83c08017055404d800b00b2103c09c808f028e01ca047c1c70136002c02c840f0272199c1a9807300a2037c1b38207012a1cf404784a701260532047c101011e031406d8179135230f40d840df880e19ba039c1c70136002c02c840f02721c0c3338353135204fc597836b00e608d4082832880e704fc1b580df020a08fc1938f8301b601d4039847b04261b5209fc9a9046a2ecc3cf40598902026c02c800b038e103c107841b0d82225c1ed89970c1e156c2dc85750f2605a4101857310e60b0c152813f03ba)) (q (ReplayFast.packedGroup 6 0xc72041c00b0086016403d810d0f06002475e8cf10106026655d8a391462142c4e082790d5e1cdc6fc857b0e6a042a041c00b0f0601ec0048ebd1576010c03fc79d0c8e06cc531407b80161e0c07a407393060d0c4b3406b8016378428b4063980225ca02cc07b00c6002a02ac1d7025a031c1574047808e1d140058783013201541f683c517562b6202ac09907620f1456c804700b20f0c035854302a20ec41e186fb04e216e42ad8fd3055e01542cf807f015e01ca03fc27107860ec421383d500a2032403f839d02de217442f82dd02360a8c651406b87620f0c2dc86fb04e20f14035815100161f0c1a3817d04da18142f080830af63a8c3b1406b87860f14058806b02a102c61e483b1078a109c1e084c915f202c4659822c80d72fd40c2405981320ec41e28ad9008e01ac0a2814b088e16dc02c414b884e1cf42cb841f02960f02035c3b1078a109c03586830e7a069426a83c104d2139c70982f719660c34116879e80d70f140a883c500d615b20c2c40d043206120c1c3cf0f4228342188d1e82fb05f40c1418580160d1c1948ac50b360ff446640d580161f0c1ad864b03ae0b941758587088200440d58603025a14dc06a8e588307002c1a385e70a6e180c2fe82e882fb002c2fd87c30bce174c35441618b12271438c89cc826f27f413c855b0c1e2eb2006c00b068e00343a8846a825f133417c83b6801b002c1a387511616145c5d39013001a00b411f8011007a06b420540d380161c242ea835f009a091c779849d081e034c0974113801608ec1a48160821f1f0c0e7860307c903c600585d31fdd02e608989c08133002c023873d0da50236030815c80d7002c38483470c52128c552800b0e8e1242023c04703c61cfc0c283cb15b2107c04c83ed00d602341ce80f107aa02e41e180450b8a1bdc35b8427030604da05cc3d5073a1bdc1f6873f083e1adc21381e301720f0455582f705f206dc1a6829f0db503c60308185079602341ce806b01320fb40238ad901e223b41ff40f187621bdc3d8873f083e109c0f185a704d20f0455582f705f2043a046c06b030a0f2c023873f083e1adc56c81e3011a1e341ff408d801601c63d882bf058101ae0c2809907da011c39f841f15b20f2c0f183c9011a0e7437b818907aa153c476806b078605f403884ef01e101ae2a7850707aa0f241f684b5084e156c30381b516f61a4431d850500d604aa0c4c00b0f06023404c8185008e078c1d8844b0312047c0c741898016052639f8148823f047c005408d80c206140c480990a0e0f5412583c907da011c39f841f07960ec412786ef056e1cbc0468ad9084e0ffc2a88b55038209220c4c00b0f06061404c804715b2078c1d88189031f150c1e1418987921c6c026855b115209fc0c883c0813306141e5804715b202641de83ff05e21cfc20f8aab03c502660c283cb008e2b6404c83c30792078c03881e50781026603083cb01320ec43778189073a063c5c183fe831f002c3d9834703e50626005873f083e078c0cf870d07fd0266005800916120dcc1d580dd013206220c2c0610309063654e8202830b03cc02340b98cca1ec405c410f869a043a0c1c2d70546097a0bcc83f12a1051e2de896a808f002c3c18046828b30041e441018016075c1ad85cb026902b604b85fd015a007203ac00b0f860d1c03a81d50bf220642c38b0a81d7034c09940e5830627d4380898680c31e0c0054047808e018421383cb15b20f141d883c10d5e0392030c061008e03ac51c88cb141a275c51889eb0d5e1bbc569850f0e6e10c4266862102322fe41b240eb80c20a54030828900c2011c3778abb0e6e338c08080eb0287005434386988203271c4e187c916ae19ca075cbab13b5018603083b107961abc02383c1078a2b6421380e589ce09a4067c777099a1bbc3578aa705f2175c5d08789048a12ac16540618016011c03080cf145228c44e68a03116e26dc0c682f107ce3e544c282ed0f86401c4b4800918723a8c0f589150bc2154c31b8536819f018402380cf147228344eb84d31381033e030820900c2011c35786ef15761cdc67181ff01ca033c00a8687085103964e389ab020203ac7c98672819f29a44d840319e4600c2030c00b008e0d1c0308a31139a280c45b8b6103d6168c2ac8a1d0d0e1e240e882970e66182c51585e7019e206403c8b0b0bfa20d2067c7c30c16113c28e88c5064611fc30181cf1a360f92030c0470086018445d8a39140a2e5465987370d0e050a030c043008e1abc3778abb0e6e01845068431099a1ddc39a86870b460be408c83b7154e033c42a862d0e5609ac44540618dde2aec021804700161bbc39b8ce301b6018418f805f068e09743e182e504da1a1c35786ef03fe1cd439b821d0d321e840c286ce80c32804130843301c9011e023817900c20b847a7804702f2018417081471472275c4f589c10d5e0e7c1788deb028a37e439b872b06fe0e042c18ae2828f011c0bc806117de0b844e7889f138626ac37781470e6e18340a28dd50d3105e6023818e82a329a41ff4061808e298c0308683008e076c51c88cb13ae270435786ef05e2017c39a8df90eee156c2fd815102aa14fc4fe827912e6014471b80ab02f2263a0edc04703b608264e78a691371076e03080470e6a076c34186ef15761cd418f805f0bf605440aa853f00a2) (q (ReplayFast.packedGroup 6 0x87c028857d04961a0c55d80930a6602ac1a086a116762574357846d0e6a327c1eb839f0f922ab4012831703260e02055c9c313c21abc54b87350e6e1a1c556869908e2087400381e70f42064c16f409384aa171c25990110da1022e377808392d20d044f0406f8682270c18f89e080c7094c4f5405192d60d044f1403787da0cfc1ce401b808e007401b84c30036011c74485191f75006e005804703ee03841668313003621dc5ed806e806f007401b83c5085e014426487a080a3002c01b8047003a0fb41a083d507960644166892906260f0c10d84150dea024c2428b0100c20ec201bc00b003a00dc52480510f06020a01bc00b006e00743c1804701163af40c8813f0682018c4b3408b8c1e2aec19081dd1512134439b87351aa6029c06d8200806f007417e803700a20184041c1cd0dde2a22028c00b003a07340ee80510f062a22028cb150d5e1cdc39a80a703fe080406d8a010866033a01bc01d008e00dc030813f068225746948966806f002c00e8191059a0c4c07e8219082a166c0d3819b0b8100760058047065e00741e5803707aa0d0c19d839d07fe1e0c1d886ef01060144005878307960f0c17687c303b2231420f8ad70436072c0fc82ee81070074023803707aa0d0c1ce88c900a3002c00e83cb008e00dc1ea8343073a1e0c1d886af0dde0cec1ff83c515b20f240538db706a230040e3856c806f002c00e83c515b20f2c023832f006e0ffc2238339073a1e0c1d8805100b6139c13f4051821a0f1421383c915e61e84321864901cd00de00e83cb008e0cbc56c803707860f1402880af00d619f41e0405180160074023832f15b200dc028405d801601461e183c907961bd41e28783012a0ec418983cf158e090201bc00b021a0f2c213800900c20ec4357805108923f9401b806b078209a427386370c0a04f43bb8db51a960be417b813a80a3002c1e583b1017e3a0c00483c500630f2460082410ad900760238051006201a400e805d00c23a0c29a8abb04060d0c4c38985063e25e2018c01d00ba043403d801d00ba00c42ad81d70f862c7c0308637010628e446589d7141a28c435785a3027a00dc30281d70f862c7c31b87370e6a03a2041c1d70f86148a00ec00b00a2017401887c3008e0cbc00e8c610a8200240eb805310ae01fe00582e505d6016430580d511c214da00ec04700a20cbc018805d00c2007412e4075930a0d0c4b4401d801601ac03a87c305ca0bac02c860b00f20f940878439002213c400e80ad018215fa035c00b0bce1f0c0eb895500b21aa42f0860b1d460bac32540598bfa1ae2028c00b00ba00c4023878300b2014403f85a100d63dcc46486ef03162aec18f407f8016014402c805d021a002403dc09f045101460058783006201ec028406b92d60cec4dc40519192014403580aa80f7002c02c878300ba00c4023832f0012123c75185e10aa614dc035c60304b1017600580310f86011c197805d00d631842a080090b96075c029813501f616cc172885680d70174018804700c2012c12e82e50e8201aa03bc00b015e013c2e3820f1a9a139403b80170a363a8c2ab808b1eb101de00585c7041e3534057804f09ca1f0c7d38b1b045e2c2c67d881908e6135a034c98f068625ca02ec00b0062011c197878300b2017402d85a10ab6183c4648ed902c215cc013820306760c644dc8315136d016e5cd805b035e16a420c405d80161e0c0188047065e17ec02d88c900a202aa02dc00b08be123a02cc00b0f060bb412e80308087002c3e1826d060100c6021805900ba018400580470a82318400480e50062148402d8abb067206844db405d80160164021824b0f0601740048ebd00b627f455d8a3913ae289c4e08a0d1462123467882f10d5e1b7c3bb87370e6a089c1c5405b8016002402d854480bb011c058895d067626aa02dc00b00622bcc524841b008e04340048ebd1576016c67887891b6e061c108883700d20d1410a82f107ce33da02cc00b00b2010c3c1805d1472232c5138a0d14621abc39a815a80bb002c02180590f06300450f8a1d139622cc50086af0dde158432687770f42133417c83eb07d208c202cc00b008601643c18a2713ae28e46788a310d5e1cdc2188f1f025e1dda02cc00b0f06016402180471d062aec02e80731f2e042c1a189870272261202ec0c500bd016600580430f06016450f8a1d144e272c4598a010dde1cdc0a1405980161e0c1848043008e016451889d7141a33c439b805d12e610c42858f1f099a02446da405d9196092c20d810d068a15bc41c40598016010c3c18059008e0cbc03d805f089e01dc02e829280f7002c021878300b2011c197805f00f613d427c800b07f601742f6851680f7002c03d8003013a00b429e851680f70eec0bb84ff0b81016612583090836011c0868345106e3e5c6db8af30f12061a021c0610016020c03d804718c2002407280431576016450f8a1d0342289a02cc00b010601ec0238c610012039402c8abb021a010c678807f0131020e005807b0086011c3c180830161045655d82028163168405889b50676259a058ccf11b6e042c19d89b9113602c44db410b9b6e33c44b5888f12d202c657981148107002c3c1824b00f6010c2be810d00123af455d8083143e28745328a2713e226d442186af03fe1cd434380e7004a11c41f38197044e) (ReplayFast.packedGroup 6 0x217c12186cb03f6099c2b9403d803601d401e815d0c1e00240868e830f260a9455d82ab0136080c600865302d6287c02ac3a70d3100f6005800d003e183c086809700160d2c00683311491007e20784071861006e004801b007a0f1402a8069078616e405b800b0ab6087c00f83c10c9a131a034c00b001a015401e83c50762006c1af8009009a03fc38d85d50aaa091c04984df08b6107c0478b37169e03dc0754055801600f41e2800900360d7c1e48055158e0f3c2808bf30626025202ac03d07920f1400d800901121404563403d803604340348055007a232c06c89fc807b00f40ae8ebc807b04340c6806f0496002401e828d02ba02842f98abb064901be005810d043e01ea02ac069003601bc38d85550baa013426f846300aa368a037c0d3021a045438d804d0aaa1754069806f0b5d01a6034801b0d3a183c086809680d3006c086808b00d2232c32082028137287431e8f6281331bbc50f863d055501a6004860f0496043404b816b1492098c2da88b3143a10ac03440978ab6068a045c01b0012043417e81910451006e004800d00360ec41e2808b006a107c04980b7001a00d436e801f042d024e069824707961214375408b878a002405b800b01160f0c37d801f011b025412083ca81170f1400480b7011300241e281910ad9006e00d800d00be00d600590270ce2182c001c003006a113c265407f8bf6027202ac0d300de1bfa00fc00b06be2c8a00dc009021a006c02a869d00ea28c44f58a2713fa1bec00f889d0e7a0e9c04c407580be00760068671003a30f41c840558016006c02a80751462236427082410cf101d6023805e80ab002c1af86ed0c8a3af2023c00d0ce2220400e804680370034004810d096a015403a88cb1462142c4e089eb0c82289c00d87c90e6e1e4c02f8735073604841cc86711002217c01983910cbe367c1e781bb0ab2157c6a2407580aa002402f8063801a19c40318395050e0e4456f87270b8101a61928a1e80ab00240c882fd0226173c02a80690bee19e2034c06900bd01c678a86ef086d01a6006867100c60e4420388c480c7002c0068811001a19c40f84055821a2aec02a8a0d1462142c2188f930e6e367c5b38057024202d47164055803a017c023c00d0ce20e441e784070f42004431b8368803b002c006839910221e4c2ec86050d09002600587830011006623682250d5e33945eb8df909120942004c00b001a0d6c1d6801d0032011c1e2839d0762019c004805304e2018c03481d70f86192c22e844107ee16cc1e0805500fd01a600583c3001a0eb41e485430096107c040872d03f20c1c0638cc10af615742af861904a1012e0068363054d0026005800d00320f140048e050bd615b2023c00b001a007400c835b075a0434025805300c6011c0eb87c30c96117422083f70b662c54101807e80c7002c00683ad0d3a027c0eb87c30202117407d85b28097002c006801d06b60eb400483f3159e017c0828bff0afe360408e401d801600341ad83ad021a02fc247869d003a01740258427078a0ec41ff83c3079209c437d82a70a8630741b1841f15e61cb4040872f0ace07e408c83070c3224f202ec00b05da0eb456483f90f663f52025c69d008f017c0c6800b001a0eb4338836314d613841e783870f410076005800d017e0eb41ad848f0d3a0434702802b047a01741148ecd0ce2017a006c00b0f0601a4006801d008e0fb41a083d4801b002c3c18047001a012a01ec08b01250036023801d001a01a4031400d801600f4038800c807b01d400681e30e7e017c01e40758016003408f81df0291007600587830039012e025800c803b003400e804700971cfc025401d80161e0c0238075003a0034079801480eb002c05f800d03c61cfc04d87830d3a017c1d883c302f60f22034c0f300190076005800d033e0224006401587fe0cec1ea400d802a0184006801d0e7a007a01ec18f076100760468180801b002c3c18047001a0cbc00a88dd02ba00da006c00b0f060054023832f00d201cc76580a3096e013c00e8075007a2c54006807b02c21cdc135403d8016103c04b83fd0a2e206401e8473093a219202aca8300a901ce3a384c080d300540238ecb00e62b3c034407380161e0c00a8ecb008e01cc567801c80e700547658047014601cc600800d801a017a051c015008e0cbc3a3846a803b0e741a183d4802b011c00e8015046a006a049c0a3066a0c42045c1e114a601bc146833501a101be00582470e3606e2031c3ed066a0ffa00dc6e313d5005600e8047065e006c03181f709860564744806f006e002c3c18aff008e32cc00a833f16ae2cec4c281c51f260e6a00accb31386278439b8789002a1cd47c9845880df168c74440638016006c00e804700c60f2c1f6834107aa03fc10f80610a720ec475e8b0480c7002c00e804700de022c028806301261bbc3c180828127002c3c18b150a6a011c0498341138627844ed8737002a02aa049cb150a6a258c4af89690e6e024a055cf930d31022e005806f0496006c00e80ff00c23af404589cf04ea28e2045c08b141a28c47ce89fc81172c54139808a81273e4c5ab8698811702ac4ec406f80161e0c0058047003a006c10f80510116002c023801d0036087c0318051012602c455d806f040502c602380ad06821f044ae40ad8b7a257a049c00b008e)))) (q (q (ReplayFast.packedGroup 6 0xc0118535003a001a013c39b0389001e0068671000e0b54023860a800f009c003800303ee2aec011853500ea263c5188a3912e6289c4f58a0d0a163c7c6da87c90d5e055c5ac82b71c2611a405a82ac804f003433880030046001c018809f04ee3b34034863700b20f3c3d080b9131e28e44b98a0d044a0c6a011c71f004e00d400e80030c1e1e4c1528abb015a0e9c02b80650046152a032c003028d015e001838c806b003433880350206011e01b8454806b009c00380031576053c03a898f146228e44b98a2713d6142c39b8b7b03860adc3e481750d223644292812a804f003438f8363004e027c142871f000614fc00e40278006053c00e4023856a1a62003c05f0e7e001a00ec55b0c1e00341b680a10f2615cc1d383a5004e37a428680650252216c4068697089a037a003c05f012e000c055853515761c7c0068007006a011c00e8a2709c210c45188a3912e628344f5850b1382070c05481b5096a1cdc02b82c6800f000c29a8abb001a0db4049855b0c1e37a46f5809504061f241d2857301921434011802f00ca04a400386bb1b3e216c40683bf0a5602da023c097000602ac29a8abb001a00d40238431146228e44b98a0d13d6142c5138f1f0aea169439b80571b22024435a8aa707a102ae2be871f012e092c00180ab0162078455d860f0ab637ac15280bf040602846f48d150f920324286802f03ea04846c88d9f0d8611a40f6885105e6149c36f89b8817f000c05685bd12e625a4192896a816302ac38f800d003e045c6b080110a3e02c455d800d06da183c3c982a50ab6028468a87c90a1a0194094802f10b620346cf8469016f13b41bb40b1801a007c6b081170006053c313853e8157003404b824b000619c401a814f157602940f0801d146228e44b989eb0a16289c4e087370e6a1f243c981c30242049c1cc8033105a0e441ec83cf05b1029600f811711020dc4008409780be000c04b85350836028400680030a6a00c433882771d9a01a431b8182812f025c02f40a38e8201b204fc3f5051e01ba04bc41b0006025c04f80a18ab6183c006836d0f2615cc15280270a1a081a04fc14f119214fa04bc3630019024e00189eb12be276c1648092812b28144568a388127000c006836d13d6257c4f089db13c6354c05385b104ad023e32983ef0f41002e136800a811b10ec005408b8392002a044c5df001501ee2f5800a80df36e4005406994d6002a02ac0ff0015014e75d800a80930d1c005403d860e002a01bc3b5001500c61d6800a80530d64005401f8692002a00dc34b001500261ad800a8007002c3c1800d00060f1c00680030e7e004c0f1801b084e0ec420f83ff09aa0f2400484db078215843bb894d05ea3bc43d7801f0e8a0f2a00fc6ef0a91002600d83c900061cfc26a800d00260ffc20f83b103c600241e5867b031d002600483ed084e00341b686ef16aa156c3038df90b6a15cc3bb894d09de11a401981fd10160b6c0b8401b81e6000a00cc60b05a9000e03080090036000c1d88067078a007c0298029016e0f0c2dc8271076200241f6810d061200c415a82af018e00642e583c119662b6c3268d9707be338407640318b721b7427383c11b223f4c01e402987860f140048543016e0f140068031005215b2018c08d0015007e00180090762006c01b839d078a019c018801f016d00f63418427001a181416a841f0e5a1cbc243401f896a00241f6810d001a0db4184801f01160f2c13484e707822cec3578cb30bae061c0ce8ba10eee1f640248055007a365c05d80ec80ab0f04134842704462da405a846902121fc40f4825a807b0f2c59d81c51062208c1848683001a0db430286230ad605b40b3841f085a346454983828063000c00483c5016e002c00183b100360f14033800d003e00c41e5401980160d2c09980dd01fa0f042d68d968007006c004807b00d2000c518898f13d627f44e08b530f921cd400c873d1471000e00d807b014a00f4001860f0f26017c152873d021a01bc55d805480df028404b40558012043404b828d0be60ad402a4003801a000c037879280d301ec01e801b00d204dc029810d0c1e022404b800b0696167404f85cd125203f4166808e8113002c1a581590111023e11f88cd07c501ee00d8009021a00341b684b500f6023c04988cb146227ac101855b0c1e168c39b87c902ba1cd41cd8a39080604a442786af101a149c3bb845306ed024e25a815d00160024529810d1d06183c044857d1576024c4f08985145226dc75082b51b52354c1ee8da70b9204c417a80ee812700243c982a50e6a024c15a83a70d321c42049c2a5001a0db44d683330ab636a46a9823902d2057c32985790bde032c0e2408f80f600f400d810d001a007c0458089141a232c2d1820281130024086860f07e20224101408b80160d2c4948c8d01fa045c0bc40898c1e3a0c188901907e21e4c1d382a5056a2cec34c82cf172a280a03dc00b007a003402f867105aa1784305881108a901be02f8399008319c402082d48007000c0064069801a00f402f867101f217f41b440038016181402f86710005007e00f800a808301041ca403d821a00f4034860f0d3a025a034c01b007a029403a8009021a01a4518403d80360024086803d146212bc034c98f13d6130c51387351196142c32087370f261f241cd81190fb6) (q (ReplayFast.packedGroup 6 0x24267854d00d9004600180310352013c0ca85c7041e15543e1809f03de083400886ab002e127c0ea80790a36139200ac00300a60652000c0030016108c21086af0ab60054298801d001e000406283888003000c0bf84b10c9a108c21086f30ab6119c29a813d0b0a124c66a8d971a32000200ec003002a002c2ad800d08461084357838900060014210855b0c1e012403b80af0031005600180050016003421182ed04ba005200cc0030c290056001855b08421abc1c4400d8006002c2978c0102fd002e001800d0026000c006842308421abc0bf89f7002a138c01c800b0a62006470984b08033000c211819500060f9c0aa833708cd002e001819500060054006842308421abc00584b10ab20e22005c7c30052002c02d85fb00fe010c2ff84f5072d0056001800d032a012403587c30016038c08788c4802700640ca400d800605fc297800d00060de4007c00303290036001852f02fe27dc00684e3000a000c21087351b5236dc57981870006001400384210d0e0502006c005000e000c297841b02fe185c00782610019003e07a8004801b12f4105400780062b82002c569000700143a28002800b01840068003000e00140158066801b01840078007001a000c3a283c50062001403380f10289003e030800d00061d140188007000a019c0788125054d001e030805f0e7a000e030801301e6008c00a800f0026007402f800300420014006871f0032183c1018d151bd6001c28686c7054a00ba00ec00300460054007801300420014038805f0f261c7c00e82a50ba22e545b48f930d8e00ba011c00500ae1bbc032401d803a00540028e830046018c04c809a802b001475e8e83001a0054464805c802b004c00a805e803b06c40024015883600140098e83000600341b6805300e2053c00a85d116d21e4c28680c2802b000c009800d000a3a0c029814f00e2106c1b1855b0b223454363814c802700141d886ef0795003e002800301061bbc028400580c20012003c55b0b7a19fa002c003000e0f542de800d000a1cfc00981e30ab60ffc20f894d07620f1c1e4826f0c0e1cbc0918d14800b001c1d8800307aa001420f872d0b7a109c397800f02320334012855b0029003e01a801d0066001c1e2800f07da2cec1d881870f3a1e7c32a868f0a020f042cb83c2804b000c012804f000e0e7400e803307aa003c1f683410b7a335c0de80cd008a04441e180dd034a0f042738db11fa60f3c280846310ca1ba41964035800e003c1f68085078900960198007078a003c0124033800e0f1400783ed00060f54002841f16760ec439684d50b7a109c006836d079614b456b81ff0f3a1e7c58b82a90332208c019872f1a320a4415c8281019a0e0c54785e50ae900ce003800f07da001426a83c5079607fc20f8b3b0f3a1e7c0cc8087103e14b4154882f162e2b5c1158aab020d007600383c5001e0fb400183d5000a107c59d83b10e5a0d042de84270792141c00e820515e61cbc015839d030e071442e811904ca107466b402b878a009601e879e803b001c1d88005083e135400783ed00060f5439783c507922bcc1028bdd001a0db41e580a7162e021c1a88383104e0ea413e40158c2215d2002c007003a001c00183d5001e0fb41d885bd002a003400c846f0ab60f1415a871f06820db435780a703fe0b4c0b9819d038a1ddc438885b00560f04012839d0752001417d83dd1c6a1cea002c55b000a02d405d80bd09da15d415781110be218142e3855500f9009600680190e3e008c012402b801a0db401d402580060f541f685bd08de0d0421383ff0a0200cc71a861106f5008e006801f022e231200cc019006e010200ac00d000e0f141e48c010ce2005400ec73d0795005600383c500060f5400783ed079216f42838af3040a30041a083b1084e0034053856d030e07144148015073a0ea414081b518f21a2200ac3ed0496029428082d8801f001c023841f004a0f141d8802b0f86003c2ad8015073a3204396872f003a012c1ff401d800e156c341800307aa16f41d8842705e60bd416481f5078218442db83b7023609341e140158f8600d2007c7c30d06001c26a841f00060f542de83b1084e003406b8023006a0ffc00a839d1bf21cb4397800f034a00741e18271010218140228df703f615cc133885c801f000c1ea85bd084e0f04273894d03ea0d840b380cd001d00ae00383b1008e107c39683c9004a0f1400183d50b7a109c01183ff183a2bcc2b3885d0e5e046430c81bf019a2eec32f4023801a00c40158022808f1cf4012c41b000e0f2c012841f008e1f0c025841b000e0f2c012841f008e0ec400186b30932086c01482ed039607e44648080808f001c1d886af078a109c006836d079207fc359879d0f3e0594324829a804b00340038031078a000c1ea80470f86010402583ff059200941e040538f86027c018802901450096003800d0f86012c1ff80310082156c1d886af0eee0bcc00183d50b7a11bc6fc871f084e354c6d4808f038a02cc0fe86050c2211a410680250df20f0a025c00d0062008c1f9808a808f001c1e283c91802012a01ec3cf00a6140201ac00d00620222011c003001a3b3479c80490182248401e400780be1cf4003401d801a000c00e85fb0bfe2ef459f81530b3612a40b18011051601ba00ec04900e5001e079805f0e3e) (ReplayFast.packedGroup 4 0x5fc11b84e3001e00443298651000610846d481c5000e00143e4839a8023000c11b84bb09c5003e00180128017000c008800b0a62000400784208023000c0058531000214444fb801503a5003e001851113ee13ac0018005000e108c0bf87350962335439b86210236005c32b86550389003600d81588017000c4fb842308421abc00784e3001632fc258400b80060004005800f001a002400e80110bf601fc2ff819b0561007600180110441003e001800100160034004851113ee003c00a80170c6e000c0088301013a17fc27a802d1182007c0d382c50c49005e0018298802b000c00280090002003428889f7001e095414e8ad2801b001400185110f8227da005c0030012108c21086af001612c42ac83890006108402a84bf0de212340018b050841002e00180050012000428889f7073e172c6f585fb00160034008c60509d500362e582d08017155438d8247009a137c22d8b37165a0272004c00308120006001842102fe108c005800d0f86000400a85310de6004400484f3002e2f142714009800612c432688e9097e1f0c00b84e3001236242334009813e00c43e180091fca14f40364017806201241f9807b1e723b3421f84411242030404640118006002c0068001002a00440ca8003000a156c3078421003200c40f7809f0f86))) (q (ReplayFast.packedGroup 2 0x183c39a8cd50e6e005416981188013003c004800d001600040018511084205fc008801309c612ec32986511b520014003860f004e00567db80048027171c00f803f1ac2189a008c003000a183c2ad8019084100360018423084200240088531001a1a4c271400f8012003c00540118006002400580010a22) (q (ReplayFast.packedGroup 1 0xc1738061000600140bf842100021444004800f0e6e1cd46a98005000e000c258830f15b5002600180010a22108c210817f001e00242988007000a) (ReplayFast.packedGroup 0 0x3098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453779 : (runProg 6 (evenMask 217) (s2453779,get4 s2453779 0) p2453779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h64 h119 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2453779 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z870 u26 26),Z4124,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1569,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z292 7),Z3896,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1032,(R Z1744 u106 106),Z2434⟩,⟨⟨Z513,Z3966,Z513,Z513⟩,Z1312,(R u6 Z1912 6),Z2667⟩,⟨⟨(R u70 Z677 70),Z4039,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),Z2185,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4142,Z903,Z903⟩,Z1599,(R u42 Z2348 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3912,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1778,Z2476⟩,⟨⟨Z558,(R Z3984 u26 26),Z558,Z558⟩,Z1356,(R u7 Z1962 7),(R u54 Z2706 54)⟩,⟨⟨(R u71 Z720 71),(R Z4057 u26 26),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u42 Z2225 42),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z4165,Z942,Z942⟩,Z1636,Z2387⟩,⟨⟨(R u65 Z399 65),Z3930,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1825 u164 164),Z2541⟩,⟨⟨(R Z601 u5 5),Z4002,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,Z2016,(R u120 (R u119 Z2835 119) 120)⟩,⟨⟨Z755,Z4076,Z755,Z755⟩,Z1520,Z2241,Z3309⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3691,(R u6 Z262 6),(R u6 Z262 6)⟩,Z978,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z478,(R Z3948 u26 26),Z478,Z478⟩,Z1194,Z1852,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z4020,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u57 Z2076 57),(R u120 (R u119 Z2891 119) 120)⟩,⟨⟨Z791,Z4095,Z791,Z791⟩,Z1544,(R Z2275 u106 106),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z4129,Z876,Z876⟩,Z1573,Z2332⟩,⟨⟨(R u71 Z301 71),Z3900,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1749,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z522,Z3970,Z522,Z522⟩,Z1322,(R u54 (R u6 Z1921 6) 54),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R Z2193 u59 59) u171 171),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z4147,Z916,Z916⟩,(R (R Z1611 u64 64) u160 160),Z2359⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3916,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1789,Z2485⟩,⟨⟨Z564,Z3988,Z564,Z564⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1973 7),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4062 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u26 26),Z2229,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z163,Z3635,Z163,Z163⟩,Z950,Z1640,Z2392⟩,⟨⟨(R u42 Z425 42),Z3936,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1150 71),Z1833,(R u54 Z2554 54)⟩,⟨⟨Z613,Z4006,Z613,Z613⟩,Z1403,Z2038,(R u120 (R u119 Z2839 119) 120)⟩,⟨⟨Z763,Z4081,Z763,Z763⟩,Z1531,Z2255,Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3754,(R u70 Z272 70),(R u70 Z272 70)⟩,Z992,(R u42 Z1701 42),Z2416⟩,⟨⟨Z490,Z3952,Z490,Z490⟩,(R u120 Z1202 120),Z1869,(R u119 Z2639 119)⟩,⟨⟨(R u6 Z650 6),Z4025,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1425,(R u57 Z2083 57),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z800 1),Z4100,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1549,(R (R Z2297 u61 61) u173 173),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z4133,Z889,Z889⟩,Z1579,(R u42 Z2336 42)⟩,⟨⟨(R u71 Z309 71),Z3904,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1760,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3976,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1336,(R u70 Z1935 70),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z700 7),(R Z4048 u26 26),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2214,(R u54 Z3178 54)⟩⟩,⟨⟨⟨Z88,Z3555,Z88,Z88⟩,⟨Z925,Z4152,Z925,Z925⟩,Z1616,Z2371⟩,⟨⟨(R u1 Z370 1),Z3922,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1105 u118 118),Z1797,(R u57 Z2493 57)⟩,⟨⟨Z576,Z3992,Z576,Z576⟩,Z1380,(R u119 (R u71 Z1994 71) 119),(R u54 Z2761 54)⟩,⟨⟨Z735,Z4067,Z735,Z735⟩,Z1510,Z2233,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,Z954,(R u1 Z1650 1),Z2396⟩,⟨⟨Z448,Z3940,Z448,Z448⟩,(R u119 (R u71 Z1156 71) 119),Z1841,(R u122 Z2582 122)⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,Z1407,(R u120 Z2049 120),(R u119 Z2844 119)⟩,⟨⟨Z777,Z4085,Z777,Z777⟩,Z1535,Z2259,Z3323⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3810,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1001,Z1716,Z2421⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,(R u57 Z1229 57),Z1880,Z2650⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1430,(R u42 Z2135 42),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4105,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1555,(R (R Z2302 u61 61) u173 173),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z4138,Z896,Z896⟩,Z1586,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z313 71),(R Z3908 u26 26),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),Z1773,Z2467⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1946 70),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z706 7),(R Z4053 u26 26),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R Z2221 u123 123),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4157,Z931,Z931⟩,Z1627,Z2383⟩,⟨⟨(R u1 Z379 1),Z3926,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),(R Z1820 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,Z1384,(R u71 Z2002 71),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z746,Z4071,Z746,Z746⟩,Z1516,(R u42 Z2237 42),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3665,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z973 u148 148),(R Z1661 u161 161),Z2404⟩,⟨⟨(R Z472 u106 106),Z3944,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1186 u56 56),Z1848,Z2610⟩,⟨⟨(R Z630 u69 69),(R Z4016 u26 26),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1412,(R u57 (R u42 Z2067 42) 57),(R u119 Z2849 119)⟩,⟨⟨Z786,Z4090,Z786,Z786⟩,Z1539,Z2269,Z3351⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1019,Z1731,Z2427⟩,⟨⟨Z506,Z3962,Z506,Z506⟩,(R u57 Z1235 57),Z1892,Z2657⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z845,Z4110,Z845,Z845⟩,Z1564,Z2317,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4125,Z872,Z872⟩,Z1570,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),Z3897,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1034,(R Z1745 u106 106),Z2435⟩,⟨⟨Z516,Z3967,Z516,Z516⟩,(R u122 Z1314 122),(R u54 (R u6 Z1915 6) 54),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z679 70),Z4040,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u61 61) u157 157),Z2188,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4144,Z905,Z905⟩,Z1601,Z2353⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3913,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1780,Z2482⟩,⟨⟨Z559,Z3985,Z559,Z559⟩,Z1365,(R u7 Z1965 7),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z721 71),(R Z4058 u26 26),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u42 Z2226 42),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z945,Z4166,Z945,Z945⟩,Z1637,Z2388⟩,⟨⟨(R u65 Z405 65),Z3933,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1827,(R u54 Z2547 54)⟩,⟨⟨(R Z602 u5 5),Z4003,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,Z2022,(R u120 (R u119 Z2836 119) 120)⟩,⟨⟨Z758,Z4077,Z758,Z758⟩,Z1522,Z2242,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3696,(R u6 Z263 6),(R u6 Z263 6)⟩,Z979,Z1693,Z2413⟩,⟨⟨Z481,Z3949,Z481,Z481⟩,(R u120 Z1196 120),Z1860,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z4022,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R u57 Z2078 57),(R u120 (R u119 Z2892 119) 120)⟩,⟨⟨Z792,Z4096,Z792,Z792⟩,Z1545,Z2276,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4130,Z880,Z880⟩,Z1575,Z2333⟩,⟨⟨(R u71 Z302 71),Z3901,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1752,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,Z1327,(R u6 Z1923 6),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z694 7),Z4045,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R Z2194 u59 59) u171 171),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3546,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z4148,Z919,Z919⟩,(R (R Z1612 u64 64) u160 160),Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),Z1794,Z2486⟩,⟨⟨Z569,Z3989,Z569,Z569⟩,(R Z1373 u123 123),(R u7 Z1976 7),(R u54 Z2758 54)⟩,⟨⟨(R u71 Z729 71),Z4063,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1507 u26 26),Z2230,Z3293⟩⟩,⟨⟨⟨Z164,Z3641,Z164,Z164⟩,Z951,(R u1 Z1644 1),Z2393⟩,⟨⟨(R u42 Z428 42),Z3937,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u119 (R u71 Z1152 71) 119),Z1835,(R u54 Z2560 54)⟩,⟨⟨Z616,Z4009,Z616,Z616⟩,Z1404,(R u120 Z2043 120),(R u120 (R u119 Z2840 119) 120)⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,Z1532,Z2256,Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3755,(R u70 Z273 70),(R u70 Z273 70)⟩,Z994,(R u42 Z1704 42),Z2418⟩,⟨⟨Z493,Z3953,Z493,Z493⟩,(R u120 Z1204 120),(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4026,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1427,(R u42 Z2122 42),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z804 1),Z4101,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,(R (R Z2299 u61 61) u173 173),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4134,Z892,Z892⟩,Z1581,Z2339⟩,⟨⟨(R u71 Z310 71),Z3905,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1763,Z2462⟩,⟨⟨(R Z551 u140 140),Z3977,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1339,(R u70 Z1938 70),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z701 7),(R Z4049 u26 26),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3557,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4153,Z926,Z926⟩,Z1623,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3923,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z577,Z3995,Z577,Z577⟩,Z1381,(R u71 Z1997 71),(R u54 Z2762 54)⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1511,(R u42 Z2234 42),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,Z957,(R u1 Z1653 1),Z2398⟩,⟨⟨Z450,Z3941,Z450,Z450⟩,Z1163,Z1842,Z2583⟩,⟨⟨Z625,Z4013,Z625,Z625⟩,Z1408,(R u120 Z2051 120),(R u119 Z2845 119)⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1536,Z2266,Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1002,Z1720,Z2422⟩,⟨⟨Z501,Z3959,Z501,Z501⟩,(R u57 Z1231 57),Z1883,Z2651⟩,⟨⟨(R u70 Z664 70),Z4031,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4106,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,Z2304,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4139,Z898,Z898⟩,Z1587,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3909,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1063 6),Z1774,Z2468⟩,⟨⟨Z555,Z3981,Z555,Z555⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1949 70),(R u120 Z2692 120)⟩,⟨⟨(R Z709 u143 143),(R Z4054 u26 26),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1483,(R (R Z2222 u105 105) u123 123),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3598,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4159,Z933,Z933⟩,Z1630,Z2384⟩,⟨⟨(R u1 Z382 1),Z3927,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),(R Z1821 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z590,Z3999,Z590,Z590⟩,Z1385,(R u119 (R u71 Z2003 71) 119),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z749,Z4072,Z749,Z749⟩,Z1517,(R u42 Z2238 42),Z3306⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3670,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z975 u148 148),(R u65 Z1670 65),Z2409⟩,⟨⟨(R Z473 u106 106),Z3945,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1187 u56 56),Z1849,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,Z1413,(R u57 (R u42 Z2070 42) 57),(R u119 Z2850 119)⟩,⟨⟨Z787,Z4092,Z787,Z787⟩,Z1540,(R Z2270 u106 106),Z3352⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3866,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1022,(R Z1741 u106 106),Z2430⟩,⟨⟨Z507,Z3963,Z507,Z507⟩,(R Z1237 u26 26),Z1895,Z2661⟩,⟨⟨(R u70 Z673 70),Z4035,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,(R (R (R u42 Z2143 42) u58 58) u170 170),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z849,Z4111,Z849,Z849⟩,Z1565,(R (R Z2323 u105 105) u125 125),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4126,Z873,Z873⟩,Z1571,Z2329⟩,⟨⟨(R u7 Z296 7),Z3898,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,Z1746,Z2437⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,(R u122 Z1315 122),(R u6 Z1918 6),Z2676⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3522,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4145,Z907,Z907⟩,(R (R Z1609 u64 64) u160 160),Z2357⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3914,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u54 (R u6 Z1077 6) 54),Z1783,Z2483⟩,⟨⟨Z560,Z3986,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),(R Z4060 u26 26),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1496,(R u42 Z2227 42),(R u119 Z3257 119)⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z947,Z4167,Z947,Z947⟩,Z1638,Z2389⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3934,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u119 (R u71 Z1146 71) 119),Z1828,(R u54 Z2548 54)⟩,⟨⟨(R Z605 u5 5),Z4004,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1396 u26 26),(R Z2034 u56 56),(R u120 (R u119 Z2837 119) 120)⟩,⟨⟨Z760,Z4078,Z760,Z760⟩,Z1523,Z2243,Z3313⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3743,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z986,(R u42 Z1695 42),Z2414⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,(R u120 Z1198 120),Z1863,(R u119 Z2627 119)⟩,⟨⟨(R u6 Z647 6),Z4023,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,(R u57 Z2080 57),(R u120 (R u119 Z2893 119) 120)⟩,⟨⟨(R u1 Z795 1),Z4097,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1546,Z2278,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4131,Z882,Z882⟩,Z1576,(R u42 Z2334 42)⟩,⟨⟨(R u71 Z303 71),Z3902,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1754,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z527,Z3974,Z527,Z527⟩,Z1333,(R u54 (R u6 Z1924 6) 54),Z2681⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2195 u59 59) u171 171),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3550,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z4150,Z921,Z921⟩,(R (R Z1613 u64 64) u160 160),Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1795,Z2487⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1988 71),(R u54 Z2759 54)⟩,⟨⟨(R u71 Z730 71),Z4064,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,Z2231,Z3294⟩⟩,⟨⟨⟨Z187,Z3642,Z187,Z187⟩,Z952,(R u1 Z1647 1),Z2394⟩,⟨⟨(R u42 Z434 42),Z3938,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1153 71),Z1837,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,Z1405,(R u120 Z2045 120),(R u120 (R u119 Z2841 119) 120)⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,Z1533,Z2257,Z3320⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3756,(R u70 Z274 70),(R u70 Z274 70)⟩,Z998,(R u42 Z1707 42),Z2419⟩,⟨⟨Z495,Z3954,Z495,Z495⟩,(R u120 Z1207 120),(R Z1875 u5 5),Z2647⟩,⟨⟨(R u6 Z653 6),Z4027,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R u42 Z2124 42),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z806 1),Z4103,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,(R (R Z2300 u61 61) u173 173),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4135,Z894,Z894⟩,Z1584,(R u42 Z2340 42)⟩,⟨⟨(R u71 Z311 71),Z3906,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1768,Z2464⟩,⟨⟨(R Z552 u140 140),Z3978,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1940 70),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z703 7),(R Z4050 u26 26),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3560,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4155,Z928,Z928⟩,Z1624,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z376 1),Z3924,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),Z1799,(R u57 Z2497 57)⟩,⟨⟨Z578,Z3996,Z578,Z578⟩,Z1382,(R u71 Z1999 71),(R u54 Z2770 54)⟩,⟨⟨Z742,Z4069,Z742,Z742⟩,Z1512,(R u42 Z2235 42),Z3300⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3661,(R u6 Z255 6),(R u6 Z255 6)⟩,Z959,(R u1 Z1655 1),Z2399⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1168,Z1846,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R Z627 u69 69),Z4014,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u120 Z2054 120),(R u119 Z2846 119)⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1537,Z2267,Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1003,Z1722,Z2424⟩,⟨⟨Z503,Z3960,Z503,Z503⟩,(R u57 Z1232 57),Z1886,Z2655⟩,⟨⟨(R u70 Z667 70),(R Z4032 u26 26),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),Z4107,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,Z2306,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3501,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4140,Z900,Z900⟩,Z1590,Z2345⟩,⟨⟨Z315,Z3910,Z315,Z315⟩,(R u54 (R u6 Z1067 6) 54),Z1775,Z2473⟩,⟨⟨Z556,Z3982,Z556,Z556⟩,(R (R Z1348 u59 59) u155 155),(R Z1952 u118 118),Z2697⟩,⟨⟨(R u71 Z714 71),(R Z4055 u26 26),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,Z2223,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4160,Z935,Z935⟩,Z1634,Z2385⟩,⟨⟨(R u1 Z385 1),Z3928,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1127 7),(R Z1823 u164 164),(R u57 Z2505 57)⟩,⟨⟨Z596,Z4000,Z596,Z596⟩,Z1392,(R u119 (R u71 Z2004 71) 119),(R u120 (R u119 Z2833 119) 120)⟩,⟨⟨Z751,Z4074,Z751,Z751⟩,Z1518,(R u42 Z2239 42),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3689,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z976 u148 148),(R u65 Z1673 65),Z2410⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,Z1191,Z1850,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4018,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R u57 (R u42 Z2072 42) 57),(R u119 Z2858 119)⟩,⟨⟨Z789,Z4093,Z789,Z789⟩,Z1541,(R Z2272 u106 106),Z3353⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3868,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1025 u5 5),Z1742,Z2432⟩,⟨⟨Z510,Z3964,Z510,Z510⟩,(R u122 Z1308 122),(R Z1901 u69 69),Z2662⟩,⟨⟨(R u70 Z674 70),Z4036,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1449 u157 157),Z2170,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z858,Z4112,Z858,Z858⟩,Z1566,(R Z2324 u105 105),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z4127,Z875,Z875⟩,Z1572,(R u42 Z2330 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3899,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1748,Z2439⟩,⟨⟨Z521,Z3969,Z521,Z521⟩,(R Z1316 u89 89),(R u6 Z1920 6),Z2677⟩,⟨⟨(R u7 Z688 7),Z4042,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2192 u171 171),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3524,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z4146,Z913,Z913⟩,(R (R Z1610 u64 64) u160 160),Z2358⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3915,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),Z1786,Z2484⟩,⟨⟨Z563,Z3987,Z563,Z563⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1971 7),(R u119 Z2742 119)⟩,⟨⟨(R u71 Z726 71),(R Z4061 u26 26),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,Z2228,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3633,Z162,Z162⟩,Z949,Z1639,Z2390⟩,⟨⟨Z421,Z3935,Z421,Z421⟩,(R u71 Z1148 71),Z1830,(R u54 Z2553 54)⟩,⟨⟨Z610,Z4005,Z610,Z610⟩,Z1402,(R Z2035 u56 56),(R u120 (R u119 Z2838 119) 120)⟩,⟨⟨Z761,Z4080,Z761,Z761⟩,Z1528,Z2254,Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3749,(R u70 Z271 70),(R u70 Z271 70)⟩,Z990,(R u42 Z1698 42),Z2415⟩,⟨⟨Z486,Z3951,Z486,Z486⟩,Z1200,Z1866,Z2630⟩,⟨⟨(R u6 Z648 6),Z4024,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1424,(R u57 Z2081 57),(R u120 (R u119 Z2895 119) 120)⟩,⟨⟨(R u1 Z798 1),Z4099,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1547,Z2283,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4132,Z884,Z884⟩,Z1578,(R u42 Z2335 42)⟩,⟨⟨(R u71 Z308 71),Z3903,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1758,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z528,Z3975,Z528,Z528⟩,Z1334,(R u54 (R u6 Z1925 6) 54),Z2683⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),Z2203,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3553,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z4151,Z924,Z924⟩,Z1614,Z2369⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,(R u70 Z1100 70),Z1796,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3991,Z575,Z575⟩,Z1375,(R u71 Z1993 71),(R u54 Z2760 54)⟩,⟨⟨(R u71 Z732 71),Z4065,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2232,Z3297⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,Z953,(R u1 Z1649 1),Z2395⟩,⟨⟨(R Z442 u26 26),Z3939,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u119 (R u71 Z1155 71) 119),Z1839,(R u122 Z2581 122)⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,Z1406,Z2048,(R u119 Z2843 119)⟩,⟨⟨Z775,Z4084,Z775,Z775⟩,Z1534,Z2258,Z3321⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3757,(R u70 Z275 70),(R u70 Z275 70)⟩,Z999,(R u42 Z1710 42),Z2420⟩,⟨⟨Z496,Z3955,Z496,Z496⟩,Z1210,(R Z1876 u5 5),Z2649⟩,⟨⟨(R Z656 u142 142),Z4029,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1429,(R u42 Z2126 42),(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨(R u1 Z808 1),Z4104,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1553,(R (R Z2301 u61 61) u173 173),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z4137,Z895,Z895⟩,Z1585,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z312 71),(R Z3907 u26 26),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1769,Z2465⟩,⟨⟨(R Z553 u140 140),Z3979,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1944 70),Z2689⟩,⟨⟨(R u7 Z704 7),(R Z4051 u26 26),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3581,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4156,Z929,Z929⟩,Z1625,Z2382⟩,⟨⟨(R u1 Z377 1),Z3925,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1806,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3997,Z579,Z579⟩,Z1383,(R u119 (R u71 Z2000 71) 119),(R u54 Z2771 54)⟩,⟨⟨Z745,Z4070,Z745,Z745⟩,Z1513,(R u42 Z2236 42),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3663,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z972 u148 148),(R u1 Z1658 1),Z2401⟩,⟨⟨(R Z469 u106 106),Z3943,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1174,Z1847,Z2594⟩,⟨⟨(R Z628 u69 69),Z4015,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2059,(R u119 Z2847 119)⟩,⟨⟨Z784,Z4089,Z784,Z784⟩,Z1538,Z2268,Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1004,Z1725,Z2425⟩,⟨⟨Z504,Z3961,Z504,Z504⟩,(R u57 Z1234 57),Z1889,Z2656⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4108,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,Z2311,Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z902,Z4141,Z902,Z902⟩,Z1595,(R u42 Z2346 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1069 6),Z1777,Z2474⟩,⟨⟨Z557,(R Z3983 u26 26),Z557,Z557⟩,Z1354,Z1958,Z2700⟩,⟨⟨(R u71 Z717 71),(R Z4056 u26 26),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R u42 Z2224 42),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z4161,Z939,Z939⟩,Z1635,Z2386⟩,⟨⟨(R u65 Z396 65),Z3929,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R Z1824 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z599,Z4001,Z599,Z599⟩,Z1393,Z2011,(R u120 (R u119 Z2834 119) 120)⟩,⟨⟨Z752,Z4075,Z752,Z752⟩,Z1519,Z2240,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3690,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z977 u148 148),(R u65 Z1679 65),Z2411⟩,⟨⟨Z477,(R Z3947 u26 26),Z477,Z477⟩,(R u120 Z1193 120),Z1851,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4019,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R u57 (R u42 Z2074 42) 57),(R u120 (R u119 Z2890 119) 120)⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,Z1543,(R Z2273 u106 106),Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3895,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1027 u5 5),(R Z1743 u106 106),Z2433⟩,⟨⟨Z512,Z3965,Z512,Z512⟩,(R u122 Z1310 122),Z1905,Z2663⟩,⟨⟨(R u70 Z676 70),Z4038,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),Z2181,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z866 u26 26),Z4123,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1567,(R (R Z2325 u105 105) u125 125),Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453779 ok2453779)
