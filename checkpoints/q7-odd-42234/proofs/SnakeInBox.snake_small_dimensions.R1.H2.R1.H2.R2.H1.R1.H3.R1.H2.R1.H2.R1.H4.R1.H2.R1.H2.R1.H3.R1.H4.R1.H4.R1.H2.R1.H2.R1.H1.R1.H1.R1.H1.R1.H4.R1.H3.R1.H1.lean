import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 13422878792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412634141899923931268) (lf 12986944728738600452128)) (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 14630469672) (lf 7449600047) (lf 7449600047)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 118209782145171) (lf 3359067) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 6375858207) (lf 3506557) (lf 6375858207) (lf 6375858207)) (node (lf 1135011022027194524) (lf 139654889193596) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 68725718556701) (lf 140754200363192))) (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 16107233392) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 270353) (lf 3195197) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 123157382692916) (lf 62126769446959) (lf 62126769446959)) (lf 100949364644900102929465414) (lf 136904835916005)) (node (node (lf 17044376608787) (lf 3309923) (lf 17044376608787) (lf 17044376608787)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (lf 14430027926) (lf 140203773485287)) (node (node (lf 10625756950164884652048) (lf 327685) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216672815) (lf 139103053717709) (lf 208915598639164))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 1187904) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99135754491495030974873608) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (lf 62127843418185) (lf 1941613)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (node (lf 11584834533905444192282) (lf 15705260122) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1549304248956272712) (lf 13577312605488510992432)) (node (node (lf 93469629776035) (lf 14630469637) (lf 93469629776035) (lf 93469629776035)) (lf 11806208975238779568176) (lf 69825364451407) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 1917073) (lf 12685025453) (lf 12685025453)) (lf 1486230763086635074) (lf 131407277777095)) (node (node (lf 14295670933) (lf 3244369) (lf 14295670933) (lf 14295670933)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 5704933443) (lf 130307900350637)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311901) (lf 138553766936676) (lf 68723839311901) (lf 68723839311901)) (lf 14967070875) (lf 8892402629997261095088)) (node (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 122610245099679) (lf 141303956250849)))) (node (node (node (node (lf 548871) (lf 3211529) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 14362402902) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 141302345490641)) (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1916968) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 10134659209) (lf 3195229) (lf 10134659209) (lf 10134659209)) (node (lf 101167352037526) (lf 126457259802696) (lf 101167352037526) (lf 101167352037526)) (lf 120960574849172) (lf 13503521126143398363182)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 35738356244511) (lf 123709890978005) (lf 2072763))) (node (node (node (lf 73733) (lf 3490067) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8486430125394151096454) (lf 13060754226330580041762)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (lf 16040730831) (lf 136904835915977)) (node (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 119861129461846) (lf 12416639157) (lf 12416639157)) (lf 5839167561) (lf 140203773452495)) (node (node (lf 2617548835) (lf 12214255621) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 9298167940976811344028) (lf 17249050861))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 128107132035271) (lf 129757741613220)) (node (node (lf 29139004465171) (lf 3227975) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (node (lf 35738222026805) (lf 139652607492186) (lf 35738222026805) (lf 35738222026805)) (lf 52233044189211) (lf 13577312604388730732592)) (node (node (lf 55528357404707) (lf 15301640197) (lf 55528357404707) (lf 55528357404707)) (lf 11806208974138999439392) (lf 105784551419033653416149022) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3162411) (lf 1417349) (lf 1417349)) (node (lf 15906349229) (lf 16644186232) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 130857454854342)) (node (node (lf 47832446984211) (lf 3375445) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 14227767360) (lf 1499191) (lf 1499191)) (lf 6107586579) (lf 139104396091597)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919622172) (lf 136354877866086) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 53332555817045) (lf 811091)) (node (node (lf 1026919682631049348) (lf 1187975) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042086981) (lf 9371954918371161194654) (lf 1157564758855909600)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035927981531652230) (lf 15033491552) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 17046683688) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 12416458901) (lf 3277151) (lf 12416458901) (lf 12416458901)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (lf 6376054807) (lf 140203907735787)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 121510733455565) (lf 1925339))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 96218878664867) (lf 1187880) (lf 96218878664867) (lf 96218878664867)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645356941328) (lf 102266795671606) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3408231) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136351858475188) (lf 15705227350) (lf 136351858475188) (lf 136351858475188)) (lf 8120885321) (lf 9372026984762365821102)) (node (node (lf 2886000675) (lf 524293) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 1826911) (lf 1153060608667254972))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 128106595131529) (lf 57731273482279)) (node (node (lf 10182981046450943836164) (lf 3457353) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33538930286643) (lf 116560715481146) (lf 33538930286643) (lf 33538930286643)) (lf 132506252353741) (lf 13429734148748914294828)) (node (node (lf 6241361941) (lf 3441009) (lf 6241361941) (lf 6241361941)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (lf 12765570287955625001034) (lf 141303419363537)) (node (node (lf 55528894308389) (lf 1916933) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 123710025195679) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 17046839422) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 10256777044238822162438) (lf 3408215) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93694038668630720082395158) (lf 15301640256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5704933397) (lf 9298240007368016167116)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (node (lf 139100906021037) (lf 16644915320) (lf 139100906021037) (lf 139100906021037)) (lf 68725718605909) (lf 2039929)) (node (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 125907571876035) (lf 1843297) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 15436144742) (lf 31339370061861) (lf 31339370061861)) (lf 118210990497987) (lf 9445746397716005126304)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 101165137297544) (lf 3490145) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524816023607) (lf 123159530176596) (lf 66524816023607) (lf 66524816023607)) (lf 12617996332616565440534) (lf 132507192058063)) (node (node (lf 1318945) (lf 139269) (lf 1318945) (lf 1318945)) (lf 34638576148511) (lf 139103322218709) (lf 2072701))) (node (node (node (lf 1105927) (lf 3227927) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 12215001142) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120437257) (lf 13134568226422339960868)) (node (node (lf 3422773267) (lf 3547567) (lf 3422773267) (lf 3422773267)) (node (lf 131953275011216) (lf 117659958689846) (lf 131953275011216) (lf 131953275011216)) (lf 1712209) (lf 1117024664621465800)) (node (node (lf 120407194820755) (lf 3539303) (lf 120407194820755) (lf 120407194820755)) (node (lf 11584834534455804051498) (lf 139652339056726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8120967241) (lf 62129856946257)) (node (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 1144019321196232862) (lf 69825498701911) (lf 210015244632126))) (node (node (node (lf 368669) (lf 3227943) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 1044949476249747592) (lf 13208364209916567371846)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8855446076609906966672) (lf 132507057873101)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977645) (lf 126459138850916) (lf 35738221977645) (lf 35738221977645)) (lf 12765570287405265141786) (lf 141303419314385)) (node (node (lf 88255274414894044026257412) (lf 16643981317) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13624713411) (lf 140202833862863) (lf 141304358904033))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 524328) (lf 4228243499) (lf 4228243499)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 12282224791) (lf 3178841) (lf 12282224791) (lf 12282224791)) (node (lf 11437260579666835849238) (lf 16643981376) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241820741) (lf 1957999)) (node (node (lf 4228112411) (lf 3391869) (lf 4228112411) (lf 4228112411)) (node (lf 851282596235411612) (lf 138554572243056) (lf 851282596235411612) (lf 851282596235411612)) (lf 68725987057749) (lf 140754200363192)) (node (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 6510338129) (lf 3326211))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 8412670170696942895236) (lf 123710025212113)) (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 15033172008) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 62129454243881)) (node (node (lf 118209782210711) (lf 3391835) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (lf 14765695172) (lf 69826572574767)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 105180088500219139439820828) (lf 2089213))) (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 16643981319) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 401425) (lf 3277117) (lf 401425) (lf 401425)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (lf 14027448523) (lf 128108608659657)) (node (node (lf 32437673631771) (lf 3342691) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 122060220711062) (lf 131407411994831)) (node (node (lf 15100813471) (lf 1089576) (lf 15100813471) (lf 15100813471)) (lf 69823216672799) (lf 139103053717661) (lf 1711436585126035516))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 114912455614661) (lf 129757943210180)) (node (node (lf 10403111059) (lf 3227973) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 15704965174) (lf 3959873587) (lf 3959873587)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 1946378261) (lf 3162479) (lf 1946378261) (lf 1946378261)) (node (lf 12819341499) (lf 131956025983066) (lf 12819341499) (lf 12819341499)) (lf 1549304248956256328) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 11806208975238779568160) (lf 69825364451359) (lf 17249067231))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 16107044881) (lf 15906250925) (lf 15906250925)) (lf 1486237360290627659) (lf 131407277777063)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 5704933395) (lf 139104396091621)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (lf 14698504347) (lf 9445818464107209818288)) (node (node (lf 810742502000967812) (lf 17046741118) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042021443) (lf 140202699579599) (lf 1157564759124410608)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 14630469639) (lf 819750800901554310) (lf 819750800901554310)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 16107044904) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 12416376981) (lf 3277149) (lf 12416376981) (lf 12416376981)) (node (lf 855785096552431766) (lf 15705112648) (lf 855785096552431766) (lf 855785096552431766)) (lf 120960574849172) (lf 13503584177088541343790)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 123709890977997) (lf 2089195))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 17046683655) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (node (lf 91880723694654925561987088) (lf 136351522422836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893198023) (lf 136905372803301)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 123159664394326) (lf 136901614297269) (lf 136901614297269)) (lf 8120885333) (lf 140203773452463)) (node (node (lf 2885984291) (lf 12214902838) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 9298167940976811278492) (lf 17249050845))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 114912455614601) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 139650191573046) (lf 3959840787) (lf 3959840787)) (lf 123709085573321) (lf 68727060930605)) (node (node (lf 4093911069) (lf 3342703) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026781) (lf 125359358771296) (lf 35738222026781) (lf 35738222026781)) (lf 51133398278219) (lf 141303419363565)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 123710025195735) (lf 17114718431))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 8707709976289488486564) (lf 16912449553) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448843) (lf 130857454854310)) (node (node (lf 47832447049751) (lf 3391829) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680295) (lf 14362001472) (lf 34638307680295) (lf 34638307680295)) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 53332555817037) (lf 811059)) (node (node (lf 1368103) (lf 327687) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 9371954918371161129118) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 1153045214564942032)) (node (node (lf 1695879) (lf 3178809) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 12416360585) (lf 3318163) (lf 12416360585) (lf 12416360585)) (node (lf 31339772813353) (lf 139651399532616) (lf 31339772813353) (lf 31339772813353)) (lf 5839052823) (lf 132507192090831)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 139103053766869) (lf 1925307))) (node (node (node (lf 1220741) (lf 3293461) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 5436416071) (lf 13134568226422340206660)) (node (node (lf 3422724115) (lf 3440961) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 12214337590) (lf 132503030849709) (lf 132503030849709)) (lf 16040714439) (lf 1117024664621465828)) (node (node (lf 87421711769747) (lf 3424615) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 6510256201) (lf 9372022478413690945710)) (node (node (lf 3422871587) (lf 1089600) (lf 3422871587) (lf 3422871587)) (lf 860289795624386718) (lf 53332690034775) (lf 2089087))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 1044949476249747652) (lf 61029942616103)) (node (node (lf 10537312403) (lf 3162443) (lf 10537312403) (lf 10537312403)) (node (lf 29140480991253) (lf 117660227125306) (lf 29140480991253) (lf 29140480991253)) (lf 132506252353737) (lf 13429788193594314162220)) (node (node (lf 6241624093) (lf 3457393) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (lf 12765570287955625000986) (lf 141303419347177)) (node (node (lf 55528894341157) (lf 1917061) (lf 55528894341157) (lf 55528894341157)) (lf 6644392003) (lf 123710025162959) (lf 141304359002361))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228259887) (lf 12080021544) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 10671546515) (lf 3424599) (lf 10671546515) (lf 10671546515)) (node (lf 11437260579666835947558) (lf 15435874368) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 51132995625029) (lf 9298240007368016167084)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (node (lf 139100906021021) (lf 16913350780) (lf 139100906021021) (lf 139100906021021)) (lf 51133398294557) (lf 206716307046456)) (node (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 125907840311491) (lf 6510338141) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 1916935) (lf 57727649128485) (lf 57727649128485)) (lf 127007083520195) (lf 1153045214564843680)) (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695688749) (lf 116560312827956) (lf 62125695688749) (lf 62125695688749)) (lf 6375989319) (lf 62129453998121)) (node (node (lf 101165808402568) (lf 3514795) (lf 101165808402568) (lf 101165808402568)) (node (lf 66524279136297) (lf 125358553464916) (lf 66524279136297) (lf 66524279136297)) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 53330676293663) (lf 1187845) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705591) (lf 123709890928797) (lf 68726792364093))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 12482723857) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899512329) (lf 130307766132933)) (node (node (lf 5570256915) (lf 3391811) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (lf 53331750412365) (lf 1117024664621449416)) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051482) (lf 123159932829786) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1549291054145634376) (lf 62129856946225)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 1144019320927797406) (lf 69825498701903) (lf 210015244501054))) (node (node (node (lf 630813) (lf 3309863) (lf 630813) (lf 630813)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 1044949476249731208) (lf 13208364209916567371814)) (node (node (lf 117110136283283) (lf 3359055) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 126456320278586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8855446076609772716176) (lf 132507057873069)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 15705342052) (lf 35738221977629) (lf 35738221977629)) (lf 14967087323) (lf 141303419314353)) (node (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 140202833862815) (lf 141304224751857))) (node (node (node (lf 253959) (lf 3277107) (lf 253959) (lf 253959)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 14429708439) (lf 3227993) (lf 14429708439) (lf 14429708439)) (node (lf 11437260579116744491030) (lf 16912449600) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241820693) (lf 69826572574823)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (node (lf 1135011022429913260) (lf 139654083887216) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 68725987057741) (lf 17181909176)) (node (node (lf 56628540203047) (lf 524295) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 6510338081) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 15301640232) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 7896026205551422750854) (lf 3440987) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465954168998) (lf 123158724870216) (lf 104465954168998) (lf 104465954168998)) (lf 14765695124) (lf 69826438291535)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 105181121517887267174711324) (lf 2072811))) (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347790445215167578120) (lf 16644104312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 663569) (lf 3309885) (lf 663569) (lf 663569)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 136905372803303)) (node (node (lf 50029859676187) (lf 3375461) (lf 50029859676187) (lf 50029859676187)) (node (lf 11511308765289750364200) (lf 138552693194836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 122060220711062) (lf 131407411994799)) (node (node (lf 15100813469) (lf 12080021509) (lf 15100813469) (lf 15100813469)) (lf 96111964126363120197550110) (lf 9298167940976811344076) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 129757943210148)) (node (node (lf 84672462880915) (lf 3342661) (lf 84672462880915) (lf 84672462880915)) (node (lf 3691405347) (lf 131953610063926) (lf 3691405347) (lf 3691405347)) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 4093878299) (lf 3211631) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844155546) (lf 136354072559706) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794139) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 15033171973) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238779502624) (lf 69825364418639) (lf 17249067199))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 16107315312) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 7822230220957683957892) (lf 3227987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103366241058964) (lf 139650460008506) (lf 103366241058964) (lf 103366241058964)) (lf 6107619411) (lf 132507057823949)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 15705358438) (lf 68723570810909) (lf 68723570810909)) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 1026915284114751620) (lf 139271) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505183301) (lf 140202699579551) (lf 1157564759124410592)))) (node (node (node (node (lf 548883) (lf 3293449) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 14630838362) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630151028807) (lf 141302345490593)) (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 16643981352) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 12416458903) (lf 3342685) (lf 12416458903) (lf 12416458903)) (node (lf 104465886920854) (lf 131954818023496) (lf 104465886920854) (lf 104465886920854)) (lf 1761367) (lf 13503584176538181550126)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 139103322218715) (lf 2089179))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 59930430972003)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 91882494582086001678942224) (lf 138550545711156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14966972619) (lf 132506789388489)) (node (node (lf 50031738707987) (lf 3539301) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 125358687682646) (lf 16711622839) (lf 16711622839)) (lf 6510272585) (lf 9372026984762366017742)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 140200551866543) (lf 9298154428528259072156) (lf 141304224653533))) (node (node (node (lf 9740205138888510980100) (lf 3178789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 128106595147913) (lf 1892455)) (node (node (lf 46732801187861) (lf 3408201) (lf 46732801187861) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 12482773050) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 6241394717) (lf 3375473) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311931) (lf 126458870415456) (lf 68723839311931) (lf 68723839311931)) (lf 51133398278171) (lf 141303419363561)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 123710025195727) (lf 17114718399))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 16912621692) (lf 1433647) (lf 1433647)) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 10256632915856606773254) (lf 3424597) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 14630469696) (lf 30239992635415) (lf 30239992635415)) (lf 1744981) (lf 139104127590605)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 68725987057755) (lf 679987)) (node (node (lf 30239321546787) (lf 1105960) (lf 30239321546787) (lf 30239321546787)) (lf 97926681079912863791333380) (lf 9371954918370892693662) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 15301927012) (lf 31338833174565) (lf 31338833174565)) (lf 98530627489893313900199942) (lf 1013431976714698912)) (node (node (lf 1433759) (lf 3211577) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 57731139051561)) (node (node (lf 87970997764232) (lf 3342687) (lf 87970997764232) (lf 87970997764232)) (node (lf 66524279136309) (lf 117661971955796) (lf 66524279136309) (lf 66524279136309)) (lf 52232641470535) (lf 132507192090799)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 121510733455517) (lf 1794235))) (node (node (node (lf 1351813) (lf 3162391) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453641) (lf 13134568226422340206628)) (node (node (lf 5570207763) (lf 3473729) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 109963377180726) (lf 97318457409680) (lf 97318457409680)) (lf 16040845519) (lf 1080992019110461640)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064487963) (lf 136353804124246) (lf 33539064487963) (lf 33539064487963)) (lf 8120967253) (lf 1974385)) (node (node (lf 6644097059) (lf 13422362629) (lf 6644097059) (lf 6644097059)) (lf 1144019321196298414) (lf 69825498701915) (lf 69826438225983))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 936859236700815496) (lf 61029808365607)) (node (node (lf 12147925139) (lf 3195211) (lf 12147925139) (lf 12147925139)) (node (lf 11363464596172608782372) (lf 119859250413626) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (lf 12765570287955624935450) (lf 132507057856721)) (node (node (lf 88253503491431971867082756) (lf 16107044869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97322144410151951708749891) (lf 140202833862871) (lf 141304358969585))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 12214255656) (lf 7449485359) (lf 7449485359)) (lf 7315529805) (lf 1908841)) (node (node (lf 12282159251) (lf 3473751) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579666835947542) (lf 1916992) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 51132995624981) (lf 9298240007368015970476)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (node (lf 139100905971885) (lf 17047568510) (lf 139100905971885) (lf 139100905971885)) (lf 68725718605901) (lf 141303956185273)) (node (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (lf 125908377182403) (lf 53332690051153) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 1917063) (lf 57728185999397) (lf 57728185999397)) (lf 118211393167559) (lf 1153045214430625952)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 117659824472116) (lf 35737416622121) (lf 35737416622121)) (lf 7449731143) (lf 66527500509225)) (node (node (lf 101165808386184) (lf 3162467) (lf 101165808386184) (lf 101165808386184)) (node (lf 35737953542185) (lf 126458065109076) (lf 35737953542185) (lf 35737953542185)) (lf 14899929286) (lf 140203907735759)) (node (node (lf 53330676293661) (lf 1089553) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 139103322218701) (lf 208915598770268))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 12483436602) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5436416009) (lf 130307766132901)) (node (node (lf 82814444134824463330082835) (lf 3457347) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (lf 62127843434569) (lf 16040960235)) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455803985946) (lf 125358956118106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1549304248956272724) (lf 62129856913457)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 69825498701855) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3326247) (lf 630829) (lf 630829)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 50033081294923) (lf 13208337187768711561254)) (node (node (lf 12147990677) (lf 3178833) (lf 12147990677) (lf 12147990677)) (node (lf 11363464596172608667668) (lf 15704997946) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5839167571) (lf 139104127639781)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 131956697071716) (lf 68723839311925) (lf 68723839311925)) (lf 14832853147) (lf 9445818464107210014928)) (node (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (lf 111063963566275) (lf 122610245099727) (lf 141304224751841))) (node (node (node (lf 385031) (lf 3375413) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 14227767336) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 14429905047) (lf 3277145) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 17046683712) (lf 105015777091751) (lf 105015777091751)) (lf 5704818709) (lf 62129856897103)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (node (lf 1135011022429913244) (lf 138555109113976) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 68725987057693) (lf 16712007864)) (node (node (lf 88858040197222780681601030) (lf 1105984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377247941) (lf 6510321697) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 14362001415) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172896167501956) (lf 123710025212065)) (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 15435874344) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 10805764245) (lf 3178845) (lf 10805764245) (lf 10805764245)) (node (lf 104465954168982) (lf 125357748158536) (lf 104465954168982) (lf 104465954168982)) (lf 14295793812) (lf 69826438291503)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 105181121531399715324264476) (lf 2072795))) (node (node (node (lf 1089541) (lf 3424531) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 1187977) (lf 3211583) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 15704948788) (lf 62126769446957) (lf 62126769446957)) (lf 14966989007) (lf 132506789404873)) (node (node (lf 50029725442067) (lf 3391845) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308769138242404392) (lf 139652204838996) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 6510272597) (lf 140203773485231)) (node (node (lf 1008894837821505680) (lf 12080685108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309487) (lf 8265136760400524181660) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 127558718357668)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 136351656640566) (lf 3691405331) (lf 3691405331)) (lf 101553310987325458780586000) (lf 62129722662957)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (lf 52233044189267) (lf 13577312605488242360368)) (node (node (lf 55528088969251) (lf 15033475168) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238511067168) (lf 69825364418591) (lf 141304358887647))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 15906218149) (lf 16643981329) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 1237015) (lf 3277139) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 13422362688) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586627) (lf 132507057823917)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (node (lf 95507501207548606221221916) (lf 131956831289446) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1810525) (lf 9445818463007429755056)) (node (node (lf 1026919682161262724) (lf 1105937) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042054213) (lf 9371954918371161194702) (lf 1157564759124345056)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 15033171975) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 16912449576) (lf 16040452267) (lf 16040452267)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 10805747849) (lf 3211615) (lf 10805747849) (lf 10805747849)) (node (lf 1515577) (lf 136352864600136) (lf 1515577) (lf 1515577)) (lf 6376054855) (lf 132507192090855)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 123709890977949) (lf 2089147))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 1342097980676988962) (lf 327697) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3375425) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 139650057355316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16040714443) (lf 136904835899593)) (node (node (lf 10404224882845128286226) (lf 3359079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 126458199326806) (lf 16711622837) (lf 16711622837)) (lf 8120967255) (lf 9372026984762366017710)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 140200551833775) (lf 9298167940976408625308) (lf 141304224522429))) (node (node (node (lf 900799099506311300) (lf 3195173) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 61029942616163)) (node (node (lf 10182836931262867980292) (lf 3424585) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 109963645616186) (lf 1482805) (lf 1482805)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 4093878293) (lf 3408241) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 15705309280) (lf 33539064504365) (lf 33539064504365)) (lf 52232909905947) (lf 132507192074449)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 140202833862875) (lf 17114587327))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 3288719403) (lf 17046683665) (lf 3288719403) (lf 3288719403)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 10256777031044682629126) (lf 3359063) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 15033172032) (lf 34638307581975) (lf 34638307581975)) (lf 5704933445) (lf 139104127590573)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (node (lf 139100906021045) (lf 16108044400) (lf 139100906021045) (lf 139100906021045)) (lf 53332555816989) (lf 203416228479026)) (node (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 117111478853827) (lf 9371950412022486253726) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 15435874311) (lf 57727112241189) (lf 57727112241189)) (lf 98531217785703672605851654) (lf 1153045214564941984)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 12080119860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 101165808402580) (lf 3473761) (lf 101165808402580) (lf 101165808402580)) (node (lf 35737953558569) (lf 119860995244116) (lf 35737953558569) (lf 35737953558569)) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148527) (lf 123709890928845) (lf 1144052859522465978))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 5436416069) (lf 13134550210374361710628)) (node (node (lf 1812127763) (lf 3522881) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027600) (lf 116560447045686) (lf 131953275027600) (lf 131953275027600)) (lf 8781650092566125297862) (lf 1117020816129425608)) (node (node (lf 102815008776339) (lf 3506535) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576115739) (lf 138552827412566) (lf 34638576115739) (lf 34638576115739)) (lf 8120868937) (lf 62129856946281)) (node (node (lf 3422904355) (lf 13422862408) (lf 3422904355) (lf 3422904355)) (lf 1144019321196298398) (lf 53332690034719) (lf 210015244632158))) (node (node (node (lf 237573) (lf 3211559) (lf 237573) (lf 237573)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 1044945627757707400) (lf 61029808136231)) (node (node (lf 14295408787) (lf 3244363) (lf 14295408787) (lf 14295408787)) (node (lf 11363464596172608782356) (lf 123157785346106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 10805813403) (lf 3539313) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (lf 12765561280206010400794) (lf 141303419347153)) (node (node (lf 88255274378863047984037892) (lf 16107217008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 123710025162911) (lf 141304358969569))) (node (node (node (lf 385041) (lf 3260721) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 12482723880) (lf 3154468903) (lf 3154468903)) (lf 6241755205) (lf 62129454243941)) (node (node (lf 14429642899) (lf 3490135) (lf 14429642899) (lf 14429642899)) (node (lf 11437233557518980268054) (lf 16107044928) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (node (lf 139100905971869) (lf 136355548954736) (lf 139100905971869) (lf 139100905971869)) (lf 68725718605853) (lf 17181909224)) (node (node (lf 56628003266595) (lf 12482723847) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 53332690051105) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 16107044871) (lf 57728186064937) (lf 57728186064937)) (lf 127007486189767) (lf 6913040483)) (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 7449862223) (lf 132506789404901)) (node (node (lf 1269787) (lf 3260771) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 15705210964) (lf 66524816023605) (lf 66524816023605)) (lf 14899929238) (lf 140203907735727)) (node (node (lf 10625612834976808796176) (lf 1187973) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823216705567) (lf 139103322218653) (lf 208915598770236))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 524305) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7047028745) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 11584825526706189451290) (lf 126458467762266) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1549304248285167688) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 1916945) (lf 11879686309) (lf 11879686309)) (lf 50032947060803) (lf 13208364209916567142438)) (node (node (lf 14295474325) (lf 3211601) (lf 14295474325) (lf 14295474325)) (node (lf 103366442524836) (lf 131953878499386) (lf 103366442524836) (lf 103366442524836)) (lf 6107603027) (lf 130307900350669)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311917) (lf 136354743648356) (lf 68723839311917) (lf 68723839311917)) (lf 14967070923) (lf 9445818464107210014896)) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 140202699612375) (lf 141304224686305))) (node (node (node (lf 647175) (lf 3391797) (lf 647175) (lf 647175)) (node (lf 7449468967) (lf 14362001448) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 66528037642343)) (node (node (lf 118208171532435) (lf 3293529) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 116561655005256) (lf 105015777091735) (lf 105015777091735)) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (node (lf 1135011022429847708) (lf 139654620758136) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 68725718556749) (lf 140754200363192)) (node (node (lf 88859811084653856798556166) (lf 13422362631) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 6510223393) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27143be852d136a1aa443189a1139a07ac0fa8c0b135133e6197877a98bf015c19780e719f226a46058c5f0efa07ac4e288630a5a26d267cc0570a2200b401483910f762614403885f19be19d44d08c85990a089a66fc32f0ef9323601680290d060aa4115405780ae26c263dcbfd1249015e4de832f0efa1dec073899b0002264c64689a901e231cc6058835070607ac3f6884710c626d466f805713c22fd467c8c7a99bf0cbc3bd87dd17ee31ee4e289998a6626e2431c6750d5e1aa466f8c7a80af1ecc33a8057133200b401489a1044e218443187fd0ffe249c4598cf713aa1f9c15485f1078e05c40d04cf78cea1a943558cf599ea2732646c32f0efa19d43bd80e7133600b40148c8d13c22fd44e28cf9137214cc4da8c8b0d5e1aa467b89a099f30cbc5fa80e10a3e045c28285e502c6069a5fbc32f0ef603845fb8504991b0e4433a802d005231743ed87dd13aa27144d082a90456217c43188070ffe261445987bb0bf60f1a62ec3910f6619d4073899b132a00b40148027134232344ea87e7055208ac42f8863100e1ffc4c288b318ba0f1c02781990235323633a802d0052323435286ab19ef089c66fc9cd19be272267acc25139122a604383a51042251c4544cf383d6197a450c975114133c6207865899df0d744ee4ced8daa191260ac6870d3a3052657c493195d33ae210845899d320144b84c15982a2732412c9150ff7021c3fd8824998b0d4c19d4c5f8fae27843f089d50fba2774017802d005231cc605832b0efa0e0c0f586751342089c62f8861139a1ff435089271989339e65389c099cb0f5c2144ce385760b62670c32b0ef9337e65f8c2499bb1b940394867900a219a66dc6d50ec1336638287b699af25ac4314cd5832a0a441dc4cd385ba334666687a0999f16ec3df4c25805e00b461246eb87f6190a374c6e90dd533365d3888099971bec664c61f0cb1331e30f865c998b272436186389987187c37d86770cb533062dc87ba997f32944304cbd884219a265dc48f08c132e6148809a996f1aac3bb4cb58d4a1dda659c32b0ef532c665588b0995f12543db4cad913e0da263dc02d005219d463d4cab92f621fa64acc950f6d32a626289d4994f172c28f4ca592f6249a375c6eb00e5328e5e0885e99432e8c37d8c32993f1ac43bb4c9d87f6191a62ecc5d0f7627342d88c9b8842148a64cc3f70a05221e4438987115d322e0f58c051915325e3ff8968992b30c45d14c9390e620f64b9883c99231f2428f4c8f92d225ac4594c8d8d4a322e4e681f51341322621081f51399321e3dd849f0f7120760438131103a20fe4ba883e990b19d4016802903ea08ac4e682a90d4a2752641c6c30cee2fe263ecc7d10f9320661887ba98ff1c043db4c7d900e26143dd4c7b844e268263cc02d00560d7416e887d10fe220440387fd0ffe2614458897d0f720f0439d879e98ef25b449a865a98eb0ff40394c7386560c1a638c34d0f4131be400886498db1dbc43e898712b131ae377807298d3108c2924c678f4231964b38c6392f625e2630cc2f10f9317e016802906561df43bd867518ba089c5f3cbe7130931763f087b90df6275262dc5d70a3d31662d887ba98af1f543bb4c55805a00ac15d82d905e6314e5e0887c98a31ff44984c4f8b6a1eea626c4d30c35312e2ea851e9847308c4324c498bc21492623c6f90cd531161a48338988720144424c41900e26143dc4c3f8f76278261ec96712f621fc16c4c3b8fba1dea61cc97b11d530de5ed8882986b16642814c338f7230c64b28c2f930e2612616cbfd12c930ae3fb8130985315b43d04c27881a1962612c61f0c6d308e4aa896c98431fb4434822e90b3258c42c4c1f8672225e4038896983b0c3460dc99b132a0ea41d3809a98330af460bc02d00560b6260ac9b5182710842904c1187f6116a607c6a10eed23264b188c8981b021c40e87f18fe221ac1174be397c621fa437c4df13711fde42187f710de08ba605c32b061130263528c078fc21dda602c4210d5219ba601c94710dd300615e835305a92ffe15d831303ea0b6432e887d17fb261c4974bfb87ce18da5fcc61f0c692fde070832f0f5e0b825fac7d70ef52fce323864509161b9c0394bf18c8e191424583fe97d712cc5f54bef8e32026a5f6c1c305c92fae14a809a97d324bc5f3c98710bd2f964938be392f6259a5f0c88d126b255449a4bdf838619225eec52916092f6e400892a97b307d41794bd78a3a2e0a5eac1e30c912f4e33a877697a30f7c2834bcf818e141a5e6c81d1797017c408c7f110212f263f680cb0fd71fac0084bc78022017c3f58973101d2f161798bc392ca2f064c38886977f1a2c31a4bbb9776206a5dec8d3177725cc46e4bb987361ee25dbc6c3176b0d743cf4bb3884214725d8c3e716092ebe0fc81fb175b004404387ef12ea20725d5c81d010d2ea63ce8ba78ffe25f25d2c0fd0a412e8e33f877297431a2c3b94b9f87f62c125cec0e10a0d2e6e552867f15512e6618f8ab2972f2acc5cac32314e92e4e58e867f16412e465c88b2b0a722c025c8c52f0a622c125c7cab50a622ae25c6cb8b15660c7c5494b8b862a0c6454b4b8997122d7c5b4867716ed2e265c48b590cfe2d725c4c6790d162d9a5c3cb2d0a5e2d2a5c1cb83170a2c542978b18970b14d42958b2a97072c8c59a852716a5) (ReplayFast.packedGroup 6 0x121c2418642991b1c6c102866a9833109460c4c8b891a01cc2cf86f6991312241ff4c418046108c334866f0e36082a60ac6890d0619f45ae84d3160d2fde2448404924f249c5fb8a7b0d1e2c1a5fbc69b0d1a2a125f7c71b0ec926665968677165d249e5ae8b0d0d2a2a2a475c87f16121a54543487f8cf619f453d48658f061e1c5bf85b51689133638e84cd0ec9111e20f866885df26c400082ef136a3224013899513360bbc02789b51342000419180e70a6e14e44dc89c50a42147c2588927134a0384282860702290bbe0008447137a0bbc4d289a1064614ac2978511137227145fb89d510fe00044cd80270cea1a4c4e483fb0c8e190c13386e500e6200606f859b0a15111e00082ef134a268419180e70a42107449342ef800223ac4de82ef13420c8c22380e70a5614bc4dc89c501c2322c62081a313320c8c4cd8995005a00a45fb877313aa25b435384d31002219411582990eca1c6c5f74999934200040738995139a32344d4830706120b8c14881bb041923ae177800113420c8c0738c1511d62662648c6a70cd523ae4d0800101ce00b40148c910ee626a44b68801197e0c22177c00113420c8c19489a9195226f429589b901c214bc4e28cd3191a27342888447005a00a45fb88eb0ee627544b2896d09a6201c400898510ca089c11582ef05321d9437c87170f7e2782669c99b004e19d43498699139227541fd86470c86142c0f086e50b3601ca65fc86503d6089a654c001065226a44d0832301ce30544cc8c9180022684646c02d005207d41138865100225b43b94c15934200040738c149917038408b4c898a6226f2442c88519d21dca642c76705121d7263cc52b137123464aa88d0987f174c60ec41d0a45111e223800113420c8c4d84c198e3219a2223c001183a26f429889b50a5626e42888447134a009c4d0887f0cea1a1c3498699139a27244ea83fb0c8e190c3a586e70cd606ec0f1487f8002039c016802b00521dcc4b2896712da201c3fe8801130a21fc43282d91832089c15d89ad03d626a41868383075630fa60ec447134a039c290851f09622684493c00101ce00b40158029182a1dcc4b3896d0ffa200443f886505b2306411382bb135a07ac60e89a891d719d400089b113422fdc3b989d512ce1ab435387fd139227344938c248ef30fec28544478ef200040738447137a14bc29589c51372038408b86110a09111e3bc800101ce268422389b90a6a14dc4e289b5194e270447589dd0fbe27545fb89b0888f039c4cd8995004e038408c85070a42111c027492b9256046a62ec3910f7131560f5866a8ef300044d889a1065226a45fb89d50ef226f429785310a5614444e289b513721f6407089e119fa261440389650ee6310634989c918370fec2834779800226c44d08bf713aa039c3bc89b90a6a14dc4e289b5194e1f7c4e088eb13b92fde01680290d320aa43b98c23045523ae26f800101ce00bc015857109fe23ac3fe89670ee61a1c4cccc1313991de6000832913522684073802d0052038460a85050a42147c3b9860512da2714400853910ca26d4644822680af0cbc3bc400193b2015c0008893861e1dea431c1eb0611000602b800113620c744d047ff864a1e7229ec30f0ef90c9661789768003269402b89d9000226c4187877d0cea039c4cd8995005a00a4013853d135231cc60581eb0ffe27544d082a9044a21843fe8927119a26d4027811901c214a44dc4001800226c2078c6fb188100064de89d900ae0c3c4d2877d0cea039c4cd8995005a00a40138001132614f44d480f118e6302c41a81eb0fda224c19287ff13aa0aa411288610ffa249c46689b5009e046c43189c51257183428f486390c62fdc4cc48cd8cea1abc3548cf490c717c40738c910fcd1ffe073899b132a009c3f086b1009e046c08c815f030e069a29ec3171341015e4ec853d00ae26943bd802d00560cb44d489b113420aec16c887f0ffa21843bb802d005219d464245df8c861eb4281453d93b2015c4d280e70a7a177c3ff89c50fba1f843eb89b113ba27544f08c7907060e4418389a88fff26c42ef852d136a1df433a86b10d5e1aa44d089d5139227346128cbf1919177e02b89a5005a00ac1968775135226c44d082bb05b221f443f88070ffa261443088b10bbe27841c88c550f7207ac0fa86f90cd627322efc02d00521f544ea82a904420bbc3e98cef078114fe2dc8cfc8a7b27644de8d0100ae2694073877d0a7a14fc4da8533138a1f744d889dd06ba334c2b88ce68a7f218c0f58c8b061226a229ec9d9137a34043be8001132614fc4e2853d17ea1f7447c89e113621fb462e883501e114fe4de80e713b2147c6808057134a1df429f85df136114fe4de80e713b2147c29084b1081219d401780290002264c4d480f1106a1fb447c853f0ffe21fc44187fd10022334495844119ee32a23ffcc19135a306c18345df805a00ac15d82d910fa220440387ff130a25f42ef4cd3805a00ac6694d0180ae2694073802d00560cb44d489b113420aec16c887d10fe220440387fd0ffe2614458897d1a0227143ee87e10fae27744ea89e106ba0aa41c883c09a03147c2efc5b119fa27843e985df13ba270467fc35d185133f61c887ba99f700b401481f50d12089a62fc96b11e523be4c388ee80af26c402b832f01ce33e462f89e117ea)) (q (ReplayFast.packedGroup 6 0x29c4f4808d08b2116c1f7842a9ae330c43db4d6f9b861eea69fc51d149934c66d1851e930b36ec45a47fd9a861ff236bc0ad01561b5a3fec7fd130a29a45208a31063a34be6ce8a34930b02a43fe830f014e04740708a35063e2902479c31f1a5a34ba3fec803015a02a403080650b56186c3fe8a510ace261469888f314d134c652c87e11a7e2994526868d0cee3602479c9850cea200c05680a900c201942d5861b14a229b43fe8a59014e159c69886911a0219e42808a4514ca297422c87d9081210845388a4d0b7e13946b5879d12fa25ac479851901ce04526b5c0ad01561b046d387609a7f29b452c87e10fae29945388a410d8616fc6b5879c930b200c05680a900c201942d5861b14da1ff452c8567130a29a43f087d714ca29c452086c30f3a25e44bd88b11aca28f41c5834d07820aa4518498594da159c3b9896712f625e46b847fd900602b4054806100ca159c6a18a6d0b5616b430d8dcb0ffa29c43eb87d90f1e29a45328a41147a3714696888b98e231943b947fd9a86018403285ab0b5a29b46e588030ace2614534888b14ba35f46b78a351a7e1ff26b7c567100635ba6bec6750d0a365a6b7c88b0a3a35bc1eb8b9c9adf27a4046842912d30fec5ce488b94d21ecc05680a90c3629b428e851f0842108c522888b146a25a434f87e29117147c0738d6f12fa25ac4458d3f148203f451c83911a1534fe6be8d3f147125a65368a69015a02ac0458063133e27a46e98a411a5a28c434e877312ce25a44bd896b12f2262c638879d0f4228f436083470f261d8432286f903be1ee4012823b0706030c1a24dd38f661f8a4c2c0ad0152186c3f0851f130a29026e8c3830609261653289851acd373e350866a930b039c1c58c7112fa25dc4b58987111626143dc86f90df62974350866b0efa07ac187830105f228e26e5c803015a02a403080651a8616ac30d85ad14da159c6e58a710fae1f643c78a6914ca290451e8dc518e225f44b589690ee60c7c6974dcb94a229342df8a411ad6372a6e6c7931479372e6a18a4114da159c6388d669b931abc6084dc78df629926e2c6750d2e365a6e1cc310ee5370629c8a689b7f14e452a4dbd931a1d1c6ddc95512a536e635186ea9a5f34bc51a4db78d5a1baa6dac7df0c3536ce37180ad01561f6c6d8c6ab0ecd36be1c587b89b5b1dac179481f903e021a6d5c46d08c136a634f864291a725cc46984608daf1be436b87629b4f1c3c5304919923624626d2c9671745368e07382f49b4316246cfc52b1491367605480a7065e35ea6cdc6c10c8936661a987a09b2f30445224d2f863234a451c80f501c234ba6caca550a5e29a2401c8031b271e2c5304d9183863462608c0ad014e30426c7c6fb0f6d34065d086c31a0136363db8d470cbd343e30f8d0e9b172ff44bb4d898f4207446c3c98318860b526c2c9851b07261c4a64d8194ba354c5224d7f815a029c33a869308b60fec52c4d7d8152029c1878315146a35ee070811c9af334b45204d77864a1e826bac79d1ae70c943db4d31815a029c33a86911a61201e68087729007200c5368a710b62159c40347fd8ee6259c3fe89791adf1e846b283531479201e6b78985100e25dc6b8c7a114c229043c9834d147935be3dd8d65147a0e2c5204d6d8d2e1dca6b5c977100e26143dd8d698716359e51e8d658f2629826b1c0a9014e358607e832d0235200e401808d0112164c2cc85ea9abf0aec16a4bd1818e2f42696c0a9014e0c3c18c8d2d1471357607083309ab707445fc4d5984261d026abc6c10c65355629a8a689aa702b405384210d5211626a8c1f50cb531460fa876f0cb631444ad4d4f872233f46a6c2f31a97262c6a4c96b1115351e4c58d4592d624ca6a1c78514c135060e882d5186e2fea21ec43d0e91200e5308785100534fe05480a7061e34b236bc6d714c134f606384fe9a5b03f408d48039006019403085af0b9616b2694c0a9014e0c3c08d48039492293469480a7100602a408d88030152029c030899f1a5a1814197811501ca00843bb8a49149a02b4053808d13d201944cf8d3d080a14a452286a90856115269ec6af1a5534ee0e882dc9a730e4417c4d3783ea34d615482289a5b29244478a4c900729345248803111f149c52a4803949229346948a490b6218146968a350152029c030899f100603d419680e50239200e0738a49149a137405680a9014e02244f48065133e28e408282bb004202fc08e830f148234d4447880311ee14642948409148a1164357840508a934d617a8391070a29c43c78a3c9a5b02a40538d2d1a6629a4197811c9a6714ac5264d3188b62912697c0a9014e02244f4810506520472696ca4d011227a405f8105196634a2695c529148934a62958a689a4f0aa43a04d2597ca18d2691c2070ce53486103866e9a3f0e2c62748b78786201640288b69a3b16e43db4d1b85860bd25d3cba71251346619582de9a2f131439f4d15898a1d22689c5670a1134461f286329a1f07d432e4d0d818e0b8a3f7c9750fdd2f365e680869a170aec17a4d0983360e3c1e34d0786920f0a682c1eb0cb5340e18f82bd06920b52407c80f00bd34065d489688fdb0f9c31947eb8fda1faa677c35d0f4133a604387091046244c4a44ce7986e18d2669c38b0f7932fe4b988d286fb0f6423f840486f70df4036837a9953) (ReplayFast.packedGroup 6 0x269c491491f939e248248ec9cb123d246e4d1891c922726bc48d49099386244a481c99f121122b64ce8902808700c40214039932e00e204dc0271159013e018804e809b027c01d804c803b007404d401b8036026a00cc01901350096510802492d728240124963940a00924b0c9fd0049257e4fa802492bb28a4012495b942200924acca25004925565168024928f2874012493d94020092491c9f10049248650c8024923f2854012491d93da009248dc9f90049244e5068024921327a4012490393ce0092048c0910049023e0478024809301240124047808e0092021c043004900e601c8024915b2654012409381260092022c0450049017e456805e802322b4008485d915a2172043c913010d23fe48988fe901b244c4064833922620ca414c947105120564a388148ff3251c3fc47f5928e1fd243bc94710ed208e4b188228fe7258c3f948fb92c623ea428c96310a120e64b18838905f258c417480b92c6202a480c975127923de4ba890891ab25d446a486b92ea21aa427c975109d20b64ba882c8c5325cc314486992e621a242ac97310a920d64b98834917b25ac45e40bd92d602f2473c97b12b520864bd882091cb25ec481489992f6226245dc987117512864c384a09173261c480489d917222720aac91b02a9206648d881891b7246c47b43d592aa0f523b7c9610edd22f64ae876e917725643b7487b92be1dba314c91d0c51211649186289053247c3144827924218a2275c8e709d5208e47284ea8943236c25043d5917a0f52410c8bb07a90b3643d82cc82ab21140aa40bd904e02f240cc8290179021e4118086902b2084043405f9032017a409c81300bd1fe640a805e80231fe400847f58fea00423f9c7f300213a0e33f8e818d0e2a2a6c5c6771b15350634a8d4098f7187c63d4c41803a31025d7c03f175d1fb634087ec9c27187c7094d5b8cfa356a077c03d01dd0abe05182ae855b028c15642b181460ac20cfc0a1033d068605081a081a300ac06842ab81460aaa0ecc02d03b1075601681d483af00b40eb41ff807e07fa0fec03f03f9080601f8200882b010420a44178082105a1f6c02f07d90fae01783ea898f0294263404d80520132264c0a50991033e01580ce9c9f1abc3be4e09815a382266dc69f19b533960248ce4991300dc6444bf7806e2fda213c049084d10a60248428880700dc201404f8086013a26dc0ad09b5135605684d489b302b426c44d7815a135a072c03301c90ad605582b4856f02ac15b42b981560ae25f5c04917d5084602382108417011c1054105808a04121ffc03707fd07a601a81e8834f02a40d3420f808e083a106c0470419101601b8404880300dc2004407806e101a0f2c03503c9079e01a81e683c700d40f14e118066393a234c47f08d1383e7088e0e86fb00dc1be4e7f8ed60b140ea86349cfb14b457f4e7b884a19ca73ccd850f7139de3af84a90ecd39d6217873e9cb3396457f4e73830a1492738c2d5110325ac4404e6f8b7e2c5a736c42108a539ae1fc864a9cd319d43be497992f2259a733c4e516291b6e36c86db00e5206e40d80869ccb15f4731c3650f413986140827f05e5397e1d18e5d8b7a1eea72dc15105ad205e02f8913102d39662988b149caf325c3b94e558d821922729caff0a722c624a9c56d162d245e4a98955122d1fbe3f7801090230aac02f881110e9230e4b188c29ca332f458e48c192ea2302727c0c102b20392726c56d0f3908ee3c9823a92f325ec4bc879e9c971be43344e4983f2189c32d4bbb89922eec0434e478f1e2c9a722c3df0c6d390e3c98b1e9c83106428e4e3f8d861e7a6c1c6c31c7524be6c1892e9c7b139458b4e3b8e821e7c71ccc63129d38de1fc864299bb1b043a446f38dce3372378c6f100e21bca71ac6350c7218841f5493392d624cc32d4e338d1e349a718c2c307360cea717cbb90f7238b61c58ab29c57081c18643b78322065428f43b5876e02541da4e298746389e2e387ba9c4b197c711c93312d6262c3dc4e2195062d445ab8ad705520e2c1e04e1f868a1e4c147823a9c3b2f8c16a459f8b461684039459d8b3a167c0394e1b80de01c41bc4e17865a03f470b811b1c3311342904e1782be069c0c4851e9c2b06541dc4e138cf21dcc616865c9c231e343ca8ae49c1f2d24706c78f15a9382e56e834d15e92fc65f880370c8d382624384d49c0f0c5c702c2c31c070e14179495b92b61dba700c7d5196932e60238cb89bff00cc01b85069bfb14cc5734dfb8a662b5a6fcc26106f137de15e82bb156137ce0e88df31ab537d630f8b64903725cc40d4df3986e0b52234c3d908d131ee32c8c7b0c6537c601980370a11250e4b9894281db021c0768821128e20ea6f7c2bd05a937b61d5830c88571ac42154deb898a1b046f4c2a90e91379e2b38c70975318cc494cba91251379633b86329bc71b545304de18a4e292266dc0ad01561c3c66d48ed92d623b26efc96b1251372e6e5898c9bbb0e446edc2bb19de0c446ea4dd98d561df26c5c6c31996362c3ce48cf92d6233a6ebc795147937564be8dd39a920bd2448c8b91121372e49a86589afb19e46be8a589b8b03f451c47ed8c3e1b0c3f64da78b4e1ff63c88a608f5714d452445a7900602b4054806100ca1ff42d385ad0f56186a6d1c5010229365e204851c9b03074416c442b815a))) (q (q (ReplayFast.packedGroup 6 0x2c1a7b4c9af065a2b2a7b3cca5195618dc5e882d89df73bec79a4f658c8a3d145774f6381fa147a77dcefb1e923d862da8ef29ebf139c4734f5383e607bc5d64efb9df63d267718b809e8b070c6814efb9df63cd676d8b549ae335c43b94efb9e6a3b1c77d8aad151e2df41908f4916d61a1c3b98965185e1edc37d8b7916e61b546db8f449e933d247af898b192e1dcc34e869916222de45d98c1318323d4a7afc7b70df232f47a24f498d463d1629c8b109df73bec775410987f6304c21085070212115a77dcf491df63d744c58c971df237fc7a283fb1822140c2cf86ef0c853d1674d86871e893d763dd8f4787163d5a77dcf491df6262c64b8ef90cea1dcc1908ee69df7193477d86ad1e8d3d5e3c28af49e933d247ab838b06921eec4c589911102325c4028f5d063e340c3b983c10386086c32383fb1d353d761a48a8d1e9a0c743718def1eb7070c3224f4386922da45438f43063e3d66681821b07813d5e7a48af31eaa3be429c8ae69eab2ecc6098cbd096a3d4e0c985ea9ea3191c3218f4f84ce078a7a6ca8d1e4a2dda7a5c2a907813d2678786a31e8f3c5429c8ef89e8b1dcc1908e9a9e872da454383210ee53d0607e83069e7f0d3c79ec1cd05a93cee11582290352080279ac7770ef61a8479a8b4716aa2ab45478b8116d616d4796832d15913cd679a8ee31de216d476d4f359dd61ddc35086ab0ef63cd45488f3796f62db41968acb1db22bf279ac77b0eee1e1479b8f349e7313a4273812b17593cde5448f2d065a2b0a79ac6a116c93cce5b784c516153c4e2828503018e18ec16b83470f613bee78987b69d8f3b1c77d8f31964a2d542938b369df73bd43c28b1f1dc3149c5a74e7d8416008c0dd8bf097bb39f45ee8b189cfb149c73e4ec79d8e3bec7708b55166e14b47938b109e5f20144c84f2d9be60e6c18981f51e593b867708b57167214b47938b129dc33abc1998ee114e62a8454e852d15321abc76e8781154a0c3c19689f903ea39fc7438f2d9a963ab2770cee11db53cae35586449dc33abc7708ef49e530e6c5ec4ee18a5a3b845818f278d5e1dda770c2bd09da1394770838b069233044c589891322220445e8899100a0ce419d81b9025204b47938781061e0f0416b826f048a3c1a793c6ab0d5e2c3453d8f2585520c741e04ee1857a3bb4770898b1a9229e45738e8715663b7418982f303ea2bca791c6a10d5e2c22790c2d706760f0c0a080b102de3c7e09880d11e3b20bc4204f1b87360bd278cc82b01a13c5e25984269e2b1e145854f139e1e1bec788c78516dd3c3e3c28b649e1b1a843344f0b87f62c4a784c29d1e0f0344610882a9e0b037c2854f038a5e3b6a763cec71e032d8477fc78516b53b1e7638efb9df62d545be852f166d3bee77d8ef49dfb0e7c1ce8bcc9df73b6c2978ef98f0a2dc2763ceaf1d8e3bde59b8ef58f0a2cc2763cec71de72d1c778c78516813bbe06887f510613b1e2728eef16aa2ab45c0852d057a2c447768edd15923b1c5b54eef89ca3bbc550852d15323b74552861f1dda2abc5498ee105863b0a777c4e51db614b47738ee3057a31f47768ee1131622f430f8af31dba2b9a770cee10f753bb6196877a9dd71e145534ee9825a2f1a773c78515113b9641788129dc71e145ba4ee187363b7e3c28ac29dbb1aa43bb4edb8f0a2d3a528ca51003a006400d89089db30d2476bc2a91329234e1f688d3117d3b5615e88e69da71e0c768c78b16e53b3e56b8ad10a4e2b4a766c5271539235e46b84609d9712645d544178c4e105a076c39d01d93b2641c881e9d8f187c762cdf31d87239c4c44ec1833e1fe44254ebf8a4e2ca275ec4610fe6235a75dc61f11cd3ae6424819e9d6b188475a4c7d871631f44e14eb7907e2eaa75ac62317593ace46a84609d633ac4191831f14e53ac653c8321152d270e1a489c29d5f3abc7588b3b0b7e2caa758c5b50b722ca2757cb57167216cc5a4486590ca2d4a756c2c305e53aae28383d70a413aa65a9856d16893a9e25384b108b13a961c2834d07813a8e53c868f15ed3a86541852f14fd3a7e26184bf17993a7656e8af5070a0cea74dca830a7229ea74ccb570ada2d2274bcb631d2b1a4c5484e938de601cc1fe86489d230a3c14981c09d1f08143394e8d8d4e19a2745c049008a1482742ce8515b93a265a7856d168139fe7168e7e9d0f0e2c1cd8ab29c5b1eec6f98e2c9d0b37cc5614e7f959a33f45584a25944a2dba6f9c39b0f75343e5b18a9116da343c56545e9806a00cc17145e78bd2025c2f34ccb83260412516c68f0d322d7a514c0a7009d28963618b5a94432a345708aab14122d7a50ecabf13ea2a4a50cc50702ce140a50ac101060d28464ac852f12c527a600f89e8941b2a8454e852f155528261a986c313ea33343cf4a0580de04ea500c049008e19ca4cfc1bd133d27f634c877293f30cb454949f583a230024f8c677150d27b61968abe93d3036c4f3c2e305c209940f249df8d521df24e1c2bd063a074416a49af870a0c5c1e0499f84b6078a4cac2c3070a0c5c0fa82f3130f221c1e0497b839e2fe248bc601122e1d224bac2bb1cfd25ce33e8df292d719dc665402593ae00924b1c9bf12d525864dd896292bf26cc4b0495d9356257a4adc9df12b925664e3895a92ab276c4ac494793c6255249ec9d3128d248e4db893c9243) (ReplayFast.packedGroup 6 0x36642bd83530f3e39941ce82bd0be6208c19f824b102e1fe4438822f0016003c2754823873a0e6c1cf80bb02622104421880b10b2208c40a87f9001e33640e68f3f04a208044418c6f087f088c110843f00991dfe65d877f16ae2a447bfcf7f20170c7457e4f7f8af236644be88810a6a27d47bf8b7e8eff32ec805877f18813b6644089f51db22d2a813c2bd06a61c0c383827b16a22d3419c86a51136227444089831bde27d43cf81c31b362d2a812c871045d408e15e897d12ee220445e889706760ce40dc822f00b20734098902181960b6a80cc2bd06a63e0c643898b1312220463188991f8a3cfc6cc833b0afe406441e880e9f070af41a988151036210c7c18d990f3e15fc2c0880f183f3cfc1258c1f10f93e0e15e897d12ee220444b9019067531063c88b4e8fef304c60c8f71197a03ec07b8c410e36006c022477f8a8a0af41a985791b3225f44bb8881112e30bc19d83390f721eec660827b0b6216f42dd8f830a661fdc51789eb14fe29ec40a88430a3a4064210830f150e1dfc37d86b115151fde4be854506a61fdc80fc313063a4076559901b9ec62baa3fbc27b11021fda7efc0cd05b51fde6f78f3f203207143fb4f838b7616f42d88f830af236644be888109da15141a98b830a6a288c5338bab107e40641898fdea0330af47e282d7019604c2805ccbb2026402a80bc93510f5405630f8d40a0273bb4743500ba0163e0c541500b873a0e6c1cf84ed0a8a402c4e28a53157a2d4c19090110ee62e0c29b8687160a3dc45a6501186420af41a9896718c632ac44c8d990f3e3e646f78fc505ae11ec0e280cb101e20f44348131201f08bc19f500d9ec62cd2805c38b0a6a2be2804caa90df62a92803c535154140163538cbca007188c31087eea0030c741a4838b057a21f46558897185e22c419d83390f721eec1e1817b04f6127c7ffc1411ffb206c7fdc84703413fe6764817f05e93fde27084e30fdd3fd62dc8d8e9fe73c342118bf09fe306fc11c40ed873e03b27f7c87d195630bc66087bb166e16c428f8fed01fa2b227f6c88913120bd47bd87ba9fd7202c0f7804d044d3fa657e838515953f9e7f282070a4a17747df4fe5840e10947df4fe3813e028c1154fe184ea09fc1114ec985ea398476480ee9fbf3d8c5634fdd87be19227edca391fb3358c5264fd78bf60f0a7eac3e70c713f4e37d8af29fa32bc47c486ab0df62bda7e7ceed15653f3636e89d29f971cfc10d87449f930d240cd83c29f8f137445e4fc5857a0d447e1c0cd05ad3ade4c88805131222644c58881057a0e2c1a4833b06720b5c1e080b1026209bc75b4cbb99763f063c38fb09f7f007400c80469f7b0b5c0a1833a9e9f191c32181bb1e9d3eee41f886b045e0cfc05881309f7321ac5d54fb78daa3eca7dac6e10c913ece34f86449f631e445b941098ee619d434986870d3a14bc5b08b6b1622042459b488583a21a4c4428dee9f5f074431c4fad93163eae4408fa985ae3e9e06385049e43264440289891132262c44082bd07160d247904fa584f6207278fc0b11e3d3bee2c9850499773bec65d8aaf153629cc5508fa50a6a2aaa7d2caa1153e16d454d88930a661ddc3bd8a9913f21aa41618aa5152e07d46a74cbb99763cd27d1c6250c4e2eb27d0c4210d4e3e7e38786689db31ddc3bd86a10d560cb45a68b5115de3b6455e4f9d8d421aac763cb4d0df62d4265dcefb19762c9c5a48ec70a6a2dfa7cdc6dd16e93b1e59384df15223b1c7bfcb631e6f1ddc3bd86a10d563cda763c2bd0eee1dec187832d15962bf41c289c3069221f465588bb1162187c1e08b6d05521a945bd4cbb9df63b1c7bf8f9719753e661908f3f857a3cfa7cbc5351f2513de16c876909ee18da7c9cf8516493e1e3b986750d261a1c34e869916362c7457f8b21084232f4371871b0cde19140dd8ba5041532ee7c38b25168e2df42da8cbb0f763e461c58afa997716d42b484df13ba289c15e898b1312263c4c888bd11ca246440285510aa604a4096812b19762d843bb877b1e5a1aac187838b06920f041548b789f0f3e1c7c885b5168a3e4c59e8f958eee1dec35086ab065a2cfc5a186fb1c5d3e4e2da85b1057a1dec28f830f065a039c55d8aed1d0e0bd4629cc5313853e463dd838b15f20ccc7768e7e9f0f3e1c77c4cbb87a631f431187ef0022212446c819f0c0211ac65d4f879f0e16d47784f879f0e3bc27c7c53316053e3627084e30fd53e1e7c38f8d1e5b1ddc7768f891e5a2aca7c6c991100a262447288991316220415e838b06920c7419d8def05ae0f0c19c83c1182e04a409681c5039a028414e822f10e221b4419881701a215ac26f8551117a0f4c3f98f8b8f0a286a7c4caf10d422bca7c3cc7d057a3e1c574861f15e63b746fe4f879312239c26f8f858f0a2c7a7bfca7d1efe3e0e29a8a8c9eff2a0453e856909be3dfc53c4f818a6629ea7bfc5b513d6268415e850d07160d243dd898b1312352445e889911ca0cec19c8551025a04ac0dc83d30fde20dc3bd80ef061e0cb47bec2f514e93bee77d8f349ef716c47bcc0e70a3d3bee77d8f779dd62ab2274c4e90fe53d861c583231add3bee7a48efb1ec23dca4a0c6d300be25027b0cf611e013dd61098eac9ec33d8463e8afb18fa3d5a7b9cee7151d3dc607e8c129edf296c50b8bcc9edb07447b34f6b8d3a)) (q (ReplayFast.packedGroup 6 0x21042da84df0f6e154445e849907a6412c4f2c46111b2017c4f28010a097015423586010a66067c423881b13e6284c4ff8e51865a393a420c5791b3225dc44b838b1416293c4208f2c8eff1dfc58b8b230ada16d46cc897d12ee325c61787730f6e14e45c186750d0e1be47288afe8eff0e741cf82bd06a615e46cc853512fa25dc5a289d91446299c44088b9185e16d426f8def05ae1edc2a888bd038a032c24c83d31759003e0078a9120161dfc0078a9114de27845ab8545057a32ec1a9904b1f7a3c2c5bf905710fa310c5e0889713060cec19c8d990f3e092c2bd87f9108605dc17a8eed159505de0bb80b70261415e5938f0b16fe3ef415e835305ae41544be89771a92225c19d80b101a23bb44158acb107a0bd40bb8130a0ab0d4c15e905385ae031c828cd99209f159c282504b8efe003c5ab8cbb15223c2c8258b7ea09b07d432f504b9dda3fa2824c52d1671411e30f867d0c6d41160bc84ea9e172c9c15e8353110a2d8c822897d11020b5c06385391e16141a822c353110a2d8c5938d990ace14e44068b12a08702c419f881d84f208ba007c77f0a8a32ec0078a83121a1fdc18e8aee8fef294c4e28a0f057a0d4c3fb8b53177625f44bb8881112e30bc16b833b0f721eec64381430162409c0bd881c9f5720fc0984bbb857a0d4c6cc879f08f6307c414814702a20cec5cfc2d71102226a3fbcb1914a6271415e83530fee2e7c4bb8897185e0cec0bd87ba973f0af41a98d990f3e159c23d8c1f1f5620a444d8147067524361c58aee9053160c3fc890a8fef2c6415e8353110a2d2c3fb897d1102325c16b8773018e1a745cf85068fef2c641a988851696294c4e282bd1b321e7c2b38fab11361fdc0a882d7188625c43b9869d101a2c123fbc47b057a0d4c2c18907121a242c41e805f1e7e092c43e8c43067e25c409887730016003405d8687105222ea007c77f0a8a32ec00787f717760c3c7589032a083006c48d50338ef62a325ddc9a1145e0af41a98fbd17761eec4c589891102318c44c8def05ae366419d8339048e06ac058857b102e1fe44388843206604c25ddcfbd13d628bc15e83530b7a16ec5dd897d12ee220444b8c2f05ae0cec19c87b901623e923fbc7f7061e0c8418e877b15f140fe05880d0a07b006c4aa503b8ef640368068ac68fef1fdc2a282bd06a63ef481d8fad857a0d4c6cc856717763eb43dd4fbd857a0d4c7de503b92fa25dc4408897185e37bc79f82d706760ce43dc87bb038a02c413d85bd185540ce040822e977717cc6cc47f78fee40cc1898bbaa0670af41a99033156e40e47dece6512fa25dc44088971f7940e652389b90a8a0af41a990390f76262c4c488811a92318c44c82f51b320cec0bb857b09d540e65018a471372151415e85b9206e2c5481acc631fd940ce2a29033198240d281bc5bb0b7a0af41a98d990f3e15ec60f8bcb102e2eac49f90370f72262c4c48881113213ac19d5037857a0d4c13d870306721b4444d888113e9307e15e8c1e9dcb3b94068503585d2151425d85b10f7640ce7908ae88fef291c4dc89bb14921514591832120621dcc29c8b830cea1a1c34c8aff163a1fdc5905031857a0d4c4b3896518c632ac44c8c2f1b32399419d87bb0af616f4275400f8716003c53c502f8356091c117502d9ec629fa815c52f1e8229fa007c77f1976003c187877b19761dfc0078321204940a640a88271062002c06850258f222dc2809c1cd05b540362d885b92019003e809800e97773bb455b4823838a08ba25dcab71ec62c52007c39b001e25f464b84bb14ce28dc3b9852f0a721a1c5258a431ee2296a25dc353057a003c4be888105ae37bc0e28f3f130224644bb8c2f112e325c1c5839d07360e7c2a28af90ee614bc29c84bb0d0e1a6402d857d0292050c19f88230a7240943008caf177540962dd8c0c9d7303f408c44bb92fa325c1cd87730a5e14e434384bb104727cc50389ff1ee2285a25dc35312fa22046f781c5057a0b5c79f8c17130224644bb8c2f112e0e741cf84bb0af6208a25dc38b073a0e7c25d8bcb10922eac0cf85bb144332bc30044bb87160e741cf82bd06a6210441384bb0c023eec75c4841873a0e7c15e83530b76209e7dd8baa801f0af41a98d991cca159c2bd8841001e220464b8c171bde3cfc16b89f5038a205c3fc80c710622114068800d016a209c45e48458a0a2c8a413c7730d0e209a420c35314ce291c4428a570a722034521482389d6205c812833e801f003c42088230a5e2762420c52f1445208e4c58d1d0df216e42868d990af6159c1a9879f1cca0e2c1ce839f06662e0c297852d161e20345af8a2103a227d43678883179631bc4048875175601341578cd9045608845b4867518a920361fd8502801f0e2c4d889fb001d10fe1fa8502801f262c44d8d990af60d4c3cf8e65073a0e7c2a282bd001e17cc3db843f067e092c5e58817175621c449f8701045e1b440dc8c6d13e910fe3db838b073a0e6c1cf82bd06a613ac441887d18de22ec41181cd0d9e09444208131001600348148cd9104e2114406885d040210fa814c087103e209c4058655087d210642088431016216440a8cd9087e06d410048239796205c3fc885710ea2eac49f884319b21c0409882af0da2002c0e8862d0402088a275c2bd1e7e0b5c3fc80b1108604c2007c98b1136) (ReplayFast.packedGroup 6 0x2c327f7c3531b3239943cf857b0d9e203a7c3c98b1312220463190529e87031c8274f078d421df275bcf7302120af40078f071f0e289c5358b2515f61f9c1c58349063a416c2da85bd0b7616e459b8fef1e863f145648eb717723fb444c8fa4a0b70c741c5834918fa1eec5b0898b13221aac4408d49100a37bc1e082131d5a2b2482cc32d0ef93f063548cbc9f0f0af43ed87871e223d5c1c58349063a0aa41e088b3116222bc4408899185e0b5c6f78f3f06761eec3dc8c87028607140bd85b50e06282c52788269e133ab45594f07857a13b47e08f07168e16d457d838b06920c743dd898b131226444408899100a37bc16b8f3f06720cec1e081c5025204b47844f0789da042400787db1f0e262c4c48991110220147838f5720270e2c792c3491e493c1e44c82bd15ee0e2c1a4831d07860f0416b8def06760ce479f819d053a02c47834f87801e04243ed82bd1f0e404c1c58349063a0aa43dd83c10b6216d475788b30a3e35247b180e705ea2aea809c00f02121f6c7c3833315da16d43dd87b71cfe0e0c37d832d15e63d044ef8aeb0a5a2b9a7c3cb431a3e2bda7b2c38b0f753d0e2d885b91e850d3e15e834f20253d762968b109eab0d1c16b4f439ec62cda79bd01b1c5d042600781090f321f92432c6d50c850426432898b1102325c0848b5515062d4c19087730cea1a4c34c8b4b16a21b8c7b241098212219482c8f370a6a2c9279bc98b192e3cdc19085351f0e2e0a084c10920b13c1e0e28f069b031a7c3718644906715bc82e45e7818e3602084c10910ca262c64b85e7151e0c843b9852f0a7219d43438b3716223d545b545e790ca0424276800f0bce2a047ae8991100a262444c898b11020af453c8eb107160d24681833b06720f0416b824d025204b413782ad01a220cc43c45e790ca262c64b8991100a220400783210ee614bc29c86750d261a1c2f3906120b62b041cd8f4315e5416e34c86870d2619d41908d4911020af4831905b1d0e0bd417980e7042e304c82f50639eaa2c32830c98b1102003c174905b0fd1179e19085e715d640cc7acc3491eb1416e82d86e30bbe19141fd81c320bf340c573410990ca262c64b8787151e2df419081089e430c74790486590ca3cd282ec1290aa5416677c8b7ca0ab11842ac4865801e21943f24f5d8e6a1fa2432c8651eb9067e0cf88151095414610486729e53080c18248659e5221945be503b913222c2794c5b90b6214e47948a8f166e2c441908f6317662b245b5839b206f1a1c0fa877317863ab2794c5390b6a3ca43c38a809e5316c41908f290ee61a1c3c38eaf16062ecc59f5033871640ca794c5b1057a25945e087871d5e2c0c7b18bb315763ca459f503395d63d8c7434e5b857a396a411c823067d243648687baa0631a8c65e502b9ec62af27d2c2bd05ae0cec19c80cb02f63e9272dc3511cb53e7623d8bca9e6f14d453e4cbb92da24d432f43d3800e08ba007ccbb001e2abc79b8aa1153e15b41e98aa1153e16d40764f9586aa1e7c12583389eff0e7c1ce8baa9e6f003c20b40ed81da1eea4bdc6cf12f53c6e1618f1a9d6b0e6c7f64bc58d0e07d45e28772866f25f44bb88b90aa61544096833709323ad445e43d39312318c1e94ea98b623d8a464c2c31fd91dfe51a8019003a006c49044178f222a9a1e9cc71152d03b61c58a96801f32ec00780ed1522402c54883531d3236641e98b2712fa325c4408b571bde27d40e18b63082e3cdc5bf445f88be154220bc7730a7219d464e8b1287a73dfc5ab40ed801e32ec3bf830f01da2a0c540905707060e6c53a903315060c3c81540ed8efe003c65d8313064203b420b905707a62d12076c77f06420c4c0768417957a3bb45a940ed8efe0c3c3bd80ec87a73bb455d40ed8efe0c3c18983211976003c81d839d073e0e0c15e8b451d5227645118a67158e36644be897718be22e461787b71e822cd4272852d117a15442a9849907a604b45d5881f01da1fbc46484170a31254e2bc89528eff003c65d877f15062a0482b8ed9871629e23bfc00f057a32ec1a9877f1676243476c887d1886225c617898306761eec2a48d989db324347ca8ed916320af41a982d713ea031c5a5905112ee30bc3dc8f9d0eed3b6659d85711b323b644be4f9596760af41a98b5320623e546cc905510fa225c81b4f9592fa25dc64b8c2f0ee61ee43dd86750d0e1a7437c8f951d5d410e4b38965113240de617833b0a921eea818cb53163215c46cc897d12ee325c6178b830ee61ee429b86750d0e1be47cacb05197a2d32796c89920851dfe0078cbb1e5a3ef482b89c11416293c8189059168a1dfc43e8c43185e260c81b87ba8eff415c3bf89f5167a415c7d68977185e3e5282cc7730a5e14e433a868716522c0c7aa8b3e9e5b0e2c7968c43130636642b68aec9e5b41741c590590b6a27d4796505d87160e6c3bf82bd06a641642b68d9912fa220464b82d713ea031c57c87730a5e14e4343905b0a0e0fec573505b957e2cb45838f7116b141661c58aec8eff0af41a9877f20ae27045058a4f162e15e46cc8977112e30bc19c87b90f76321c13d85bd1f05415e2b685b51b32210619287ba8eff0e2c3bf884115d1412e58e86fb164121061c5839d07360e7c15e83530af236644be89771302220445c8c2f1232305c6f78fc51e7e0b5c4fa81c50196)))) (q (q (q (ReplayFast.packedGroup 6 0x433e05280a30e8d43365858537163d432e1ce90c98e061ee2635c6ed18d5431e7f181d114ad43160af861ca1871b7401a80370c9143062988f149007430405480ad1006187285ac5311615425629b8b209e13003c84e8f09191f2de457d90950716323c8544f09a13a3c2484e90b516ee42cc57c50b5a13a42d47acd09d15ee0e2c7b087bb131626444408f589f9b00d401b8fcd0c91206626f82bd019604b440c50c1815202b430d50bf8b32141285ec04d0456089c13882aea1771e1c5a150b78a562c82858c4c700be238a7efc2bd06a23f7a5e4cbc9101d42b61f486c51f5d406e7888b789a6342c485b8d311446299c57c838b215934c62d882bd13fa25944b88bc1100a406c8548ae70a6234c457550b98a6e2ba2698cf631a622aca85bd09d057a2ddc50f8a6315ee2c341c583490d3a1dcc4b38965195622646178f3f203e340a858d09d216242d67ab90b3871642a479787baa1632ddc57b8b0d0d3a3d8284ec321063a2be2784d09d203616c485990b50df21bec858896512e22f0440290a915e62bac21086730a4607ac07e8f08a16b1ee44c58991192e20144fe8f4ca16716fc84f50b193fa3be2857c52b15d1406e2d8838b1d0e406c1c585bf0f0e2bb2856cf4d069242ae45988b1115e220444c8c2f1e7e37bc80fc33b203e0ce2854c3491e95429e2cc880ca14b2ba44e18b1aa1472bb4850c9c31679427e3c38ef0a13b0af42f88b77143e298c57b832107160d2484e877312ce25944b88cab113230bc40282d706760ce464387b9078605240bd827b1ff942765bb832115ee0d244428b5d071616c415e86750d0e2d9c84e8b33197a108437c85230f72039c07e898b1ba62b1284ec5bf0a562d0c84b8b209eb320147ac50978b1220327a6caf906923d327accb771eb22bda84acb7d16f20c844fe50819eae2bea007c00f155e2a848409095152e0e2c55090970f75426e352877ca13317f41e150979312318c638856d212542562da9093882e2a7a83fc703053e41fa848c57b0d921e72847c57d211b0d5c3d0508b86aa4226365879e9ab3330c3618d5917f1421e13a827f045142161aa879ea107252c3845081801e3dda83fcdbd0f71413e2048cf2a01707d475641ef8c4e07bc32d4f758a0612ee1ec847f0801013e4608bcb039e38d2007c00f02122a4425d900b009d3a662998b56809f2a440278b631d3227d2027c04f1d33310c4c18d991d323c2e3c88b74809f2a447858b7f06a62d5c15e8c0105ae031c7ba8b270af236644be89831a9220142998b131c9e0cb40278afc9eeb2a447858b7f18020d4c15e82d7018e1e6457e87e70d56413c6cc877d12fa260c1968d49100a013e565804f070a3dd283ecbcb03360a745d5507b9232180264ec6af19393c2e5ab83210a6a3c2a83cc5930a053da62998b12809f2a4453883c91ed2066408e8e4f009d3f760e18fdca0572f7c16c5027818e1422800c53916253e1e05780ee9c4309cc11447f78b26203225dcf4902130af400781090976283c4e28a53150638845aa835320f22bbc1c5831d0fee2c647c387bb190e1ee4813900112fa25dc4c18881112e20147e2833b078605ec7fe500194a60c741a98a0f0f3e1b0480089c318022d2c0e18f2a9f0f0c741a982bd131626244c8888118c622644028fc51b320cec1e185710afe05bc27547f7863a0e2c1a984ed1f0e16c43fb85451d5e147c5cf80e71bb640aa7c3c31d07160d4c15e8f870f7541e625d800f021238843f3507798822cea83ac1b9045d2e7e15e85670a92141419d80c7173d419e44082d6a0730e7c1ce881b11ba15fc2c08efd20d61b2c152869b098e1d12810c1d12042400a411c81710e20d4c15e8822a0470d4c43e8c43185e260c3db8d990f3e1c042bf85810d963bf2710ca8314a6283c15e83330fb62bbc1c58349063a388445988b1115e220444c8c2f1e7e37bc19d83390f76407e64387b9038a05ec13d8c0c9d6f3d8c53a44bb89763adc80f90571e3d407e25d8ed89e3f2a043c88a8889773adc084800f1e3e407c82b8353057a41d42d885bd0b7616e425d85791b3225f44bb8c631a9230bc3dc90231f7a292c83383131fd9408e01e803f140e0bec7b189f29f7b0af44bb8897067209ec19d897d110241a40438815175621c4421902309c63fdc09881c51fbd12ee83a85b90b62415c58b84bb06263ef481c50758f7626246318d990af2254c839c791163d411632286490d5e0ffa666cccd1b31407e3cc838b0fce2ba47438fef865a14cc5738fad8d621df2790cccd05ad208e600904510453c7e75b83530f32042415e800f09da1f9c79085b10b6a16f42dc9033203e3ef47d6897d12ee220444b82d71e3e0cea790c4ed06a60af47f790570f76262c4c48f211102318c6cc85671f5a141418780c705b607443be86ab15e13fbe1a982bd073e0e741c58e87136228fc4fd832d0efa19d435586a50d622bc45798ae703a2187c6e5881b1fde25f46ef88810c6e2f4416d4dcb8e0a10346e58cd8a0e30e2c837c79115e90d3e00580b1069e08ba836c2190e8d417636586c320ba2f2a835c2a50d961d02834c02b005a0b6a833ca371ec6292a832cf631589418e62f8518a0c31c0c1178871102e1e4452f4e9f814a3a7a82fc93f0da1050602c82bd0292050441182daa0bb272435089cca0b714b458350538a5a) (ReplayFast.packedGroup 6 0x42cc51f80c8843b1b0c3a440c989d642cc4fd821d019225dc61787b70e020af41a9897d110241a46ef839d073e2eac19b81d10d1e1b0c8108634866f08744bb8c2f0f6e1bec22f90b30a8503264bb8c2f0f6e1c0437d897f1b76117c1ce839b073e42cc1a985430d1e1b0c4fd80c9014a028c3a440c992fa377c34781d10c6a18843b48faf11020af416d906912ee22e444b897f1b762eac064882d11aa0cdc413847720a903266ef868f03a218d431086231f5e220415e82db20d2335c5d5881f1182400c42c80c9040240a402e82a507d61d2421c8224843b117c187839d21660d4c15e8d990f3e422c36486c313f626c451f821d0aee3c4c40b880f0e0221c43db8e690a86262c4c48d45113207bc117833f181b04b42a687eb11ff189445e421da1660d4c3cf86c3147e26c44fd86c92116366422f839d073e08742c08f5720461fe440b884310e21c043db898d1b76262444c898b1a8a0c3c85982bd1cd2150c0f7822f067e04c406582db042a086432f84910e8d08768598a3f136227ec18782bd0be220a40a881471cd2150c37d87b7131626244408d4511320b6c0f7833f043a30322a1c30f1e59087610c81c5043a1dc415e85f10e021edc4c4898d113236ec19f8747045e12f443888ff0a853cb67c4877c88bf0e741cf90b306a60af44fd89b1147e3cb44be89771102225c45c8c2f18020b5c79f87b7038a1c045d5886b045e0cfc0a180b117963eec3f785751e72117a796c3530f3e1b246cc908b216626c44fd839d057a3cec77e87f9102e1c0441888710f6e262c4c488811132300416b8823038a3cb42b880d09e770e741cd839f057a396c0a3888310fa31bc44b8c2f067e1edc37d87010e761cdc7a6822f10e221b479d80869e9b07140d8822289d70d4c15e89d514c642943dd898b1312318c44c8d990f3e3e5419d84eb11270c7457b44eb828e11ec40b893f110227d4368421781e2003c449821709d616c47a6831320c93d36836821709d6299c51189d906a60af47a685c10b8622744be89771102225c6178c011e7e0ce486581c5181922762e185c106a60af46cc908b0a9215d42bb833b179622745d5899121953d3610b84eb14ce288c4ec8353057a2d147a6897d12ee22047c182d71646031c86e4f4d842e13ac5338a2313b217c45dd8f83115e3d327c1c353057a225c617833b2196321c0bd8f82a0db085c27585b1073641965638f63166a16fc10b84eb204a2d12830cefd1fbe0874836500f873a0e7c40d88dd0a52131a7fcc83f057a016c23884ff01963eec09881b9067d087e39f821f0e891fc6361873e89d70d4c15e83210d3227f44b3896d12ca318c65588991b7630bc6cc879f211641a416a90cb1cb61b240e287f106720cec3dc904302f613ac8308a4e8fe3396c15e835320d21ed4867880f104621a42a4900e842f2ddc1908a6313aa287c1a982bd0be2429410b887d1886225c617898306720cec3dc8d9904f605ec2a490191775085e5bb90a506420d4c4428b5d14c6287c2d882bd05ae031c3f88b210a562ccc832832106a60af416a821706a614ac19082bd05ae032c3dc8c8721b636644be8d491ff1436e19090d7857a0d4c855c4fb05ad1fc619087f0a14b0e2c57b4893912603c282fce5b1f7311ec7acc81720bd224e84e8f592166224c57c8a3f13fa259461787bb1f721eda7accf5916ed428e40787f910d220c4117808109d615c44134fb98e021bec79f82bd182e0e741cd83530d3227f44b3896d18c631bc6cc879f1cb61b2439d88131dfa3cee42c803b1e753d5e2c0857f1df93c4e2ba85771df9395e4bb88b90aa1374e2958a02991f22744c1489386a621f46218c2f130625c43dd87b71b321e7c84589fd0e022dc436489d91446299c77e85770f222d12413c12d0252034210bc98b1a92325c75682170ee51fc628285070ace0fec6cc8b0d12fa1a7472b40f19ee6323c15e800f21b603c45138a6b16f22bec1c58349063a42aa078c7f10fba1e1c44980f1195622c47ab85e7871642a2078c8270fba0af407885c10b863c4c2f390a509be374c1c58349138642a416b8a1314ae22cc45780cb1a9230bc77687b91d922afa6e9c2bd182e28fc4fd8af103a21a3c86b82d9106e2eac7bf80cb01de432c776898b1ba62aca2f3c2bd0bce0d2416b80c7217d179e57885e7217d3c4e2e185c11e7e1f7415e8c0f1eae0e2c1a490a91bde22c445781c5113230bc19c90cb0f721bec1178a1714b63ee2078caed21460e2c8548c0f115e03c459f4827857a171c2e285bf15da282c527838b06920c7485488b3116222bc4408899185e37bc16b8f3f0676432c0e28143104d1fc657b831d06920e2c5318a1f057a1e1c5a185c10b863c4c43e8cab112e30bc458833906761ee41e0854f04f60a8c45d8bab03721fc2789c7dd0eee0c741a48a6313aa287c15e89c31bde0b5c5ae81c5181e3c4c5b38b2109be032c7768ac5132a07d414e8ead175622243f7862511cd437e22283d7080141fe5d58f7f20fd43762c48504904b20942e450dba1b62de48598afaa1b73c447ab90b3863a42ca789c5991e2543663db86fb16c9323e6478f729e1323742634d318bae174c7df4c8f9e124274647909d057a34c2855d0ab2151435e0e882bd1e7e3f1416c8bcb019642b480190d597b621ea869c03b007e284c868c1d1044d)) (q (ReplayFast.packedGroup 6 0xf7c52385670a053ce637d86770d8609f41398cc3125e1d0279bc49b1e5b06045d54ed985ea09f417b4c758a0a141c0b48c749cf31a4c3b94e698b32184a60fc01b003a0112325c5c119b11506325838b15f20e2c2a086298a6e2b9a2a0c3210c520e2c1ce839f1d0e307c2b88d9912fa325c2a04c1f936228fc19090110a831dcc343852b0a8122161908884981b1c3c335464b8c520d4c1c580f10e6a003c84e89b3148228fc57c8ae913622214578864b15ce2f8c4b38c63195636643cf8f3f20bd192e35683fb101a159c2cd8d990de625f43258881038630025f1c69d0ee52eee3c884690ac92e7e29089158962339247cc6870ee522761ef850291270b6461b9046909f0ff46d448238b7e2cb2314c38b1e8e2bea2f3c38b15e915065758f7115e50d3e26f8552842f259c3b9414181be1412078c00f01e200345458ed9028106e68178338828327ac4d08a2f06a60af40dc8217151a0d3c3dd90cb0f72321c37d8a89150e05044be89771102225c19c833b02f620540438bab108621c48178c0105b63f7c18780cb0262137c45e90031e0e2a121a7c98918c636642b88f1e842f06e44f58a2f06a60af41a7821712fa25dc4408c97112e30bc19c833b2196321c0bd8bab109e3ac42a042178b6227ac4d08a2f06a60af46cc908b0afe16045e585e7110242ac10b8b8c8bcf226c4c5833b2196321c0bd8baa8a872f8c16b434f837226845178353057a1eec4c589891102325c63188991b32422c19c85710afe1604540881710a615045c6852b038906e64f589a1145e0d4c15e85f103720d3c4c490cb190e2a240a0897d12ee220444b8339067605ec40a8087106221c481782db0162050c068414193d62684517889d028106e64d08a2f06a60af40dc87ba8a832e8416a81ab048e075a0dcc98b1312220463188991b321e7c845833906761b2436181470ff2205c414883110a6153445e81b903ae209c16d443d8a5629f219bc68b1509085e295902c838b29fc0d7c5cb1ec505560d781d682831e4454040c98a5629fa006c0f1001e085c06483370282055418e89b1147e0554187831d038a0d4c15e800d03a21a3c361879f12fa377c440863909fa0b6a1e9d021175500360aa830f063a0c4c0e2877106a60af42f889fb001a25f44bf897719ae36ec44b8c2f06720cec86587b9190e05ec37d8fbd1756206c40f85bf09be21ac47c8859117a06e41178201039a1b2c15285410d3610f4112400d82aa0c7418989fb061e07142d88353057a17c46cc908b113a15fc2c087f900be2f2c407884311c640742e385c509ba2eac381829f2196262c4c4898d1a8a22f444c8dbb06720cec2a182770262003431486830e8e197c20784c6838b26c451f89fb06a60af42f8834f1312432c3dc8c87038a074434786c30f3e25f44bb8ddf1102225c31a82db06720cec0dc862102f602c45d6434f86a60af463188991b321e7c845889d06761b2410cc147105107167e8877c82ab08640aa834f06a60af42f381c502aa0d3c1e9887d10450f4e6cc8581211615fc40b887106a615c415e8897185e3e0c19c90cb07a5208e0aa90d71b31179e041807f010a170480c4155869e08640aa434f857a305c65589b11162179a10cca0906a6295c10c8a5b0d4228fc2f388b3116222046318c010f3e087e0e18d9a84331a0c37d8e79219d05561a982bd0be2055410c81c592fa25dc4c18881112e30bc4028c011e7e0ce419d90cb0bce07140bd822f10e227ec043421986a636645dd889d173e280a0aac5c1190e0c945dd414181920cdc1a782bd06a630344be888120d225dc617889712fe36ec4c0882307160e743b885f113f628fc10c86c90d96224c10f85c11efe3bf443580cd028204a40aa421f8be21dc44118c0d12fa25fc6dd8977112e30bc1c589fb147e086436586c9057a0d4c44090690f6a16c481985c5122a418210cc2bd06a6220483487b5073a0e7c10f8caf1efe206c46e88f9122a16fc60f84c70d3638ec83582191fbe2f2a60fc4c10a8124561cf839d0ff6245415e8353110241a43da90391efe23b42e484dd117a403c02e8ff890471ed41c5839d0ee20d4c15e85f1136227ec51f8c0d12fa25fc4bb88811b76225c6178fc518020b5c79f81c5183e3f2c3648efd0b82208a60fc39d073e32bc7bf881b1dfa23e426085410b7e3eea606cd99112715c41c584eb95ea1e44576434f87160cdc0648a3f071627ec3da85b1069e25dc6178f370b7e13aa1a7c38b13620d4c2f88d990f3e422c364834f0aee13ae8388aec869f20a42e08efc866f03248528a6313aa287c19b889306a60af41a78353057a36643cf857f0b02307c40b8bcb127e1b444fa887d112e30bc19c833b0f72321c0bd845f84f62eaa19bc89314c6287c1a982bd0be20cdc1a7c97d12ee220444b8c2f18023cfc80f43379642298c4ea83531b322e7c5dd40c986a60af42f884eb216603243dd898b131222046a28c63113241a46cc879f21160ce419d86c90d86051c51f87f9102e2f2c4078337108621c446f89fb08be15c41a78543045e3e34040870304ee22f4098800d0c521a0c32f907f0866131a2a1c881038a06e416d84f511790d3e0418085069e04c222fd0b313f6051c51f880f1a8a0af42f8854310521a0c37d81ef18190cde44082bd06a60b5c60081c5028e41a485140c989d6) (ReplayFast.packedGroup 6 0xc3c2f450e380ce269c019803521c622444b8913d225a276a89fc037006a44ee3558646a1c7005c00a801321c622cc64b913b12aa44f600b80150026246c3b98693222e272a89dc067134e44e60198035225b0cbc17151298ae21e82890c7db1969438e4d582f500ce269c4d98033006a0b941a390e2a1b7019c4d389b3135600cc00b8015002600d4172834712360f040fa82a9139e30244eb4f3d931614fa6ffc2a9098a1d1a4dfc3591e790f4e1ac82d5049b09341e040678026005c00a90db00ce26fc1e98527138d019e1e98dff01f6019c019803121f70454814851ea1e315e46774dff8026005400b8dff12b626cc4d590fb13c60e441e989c700ce069c15d8311006600c408a80e705ea35244c587bb0b6a1e1c4844dff936626ac87d89e307220f4c1ae90e70f42376c4c188051bfd42ae42881d6a0bb126c32c4dff936626ac18890e287a741744f18dff13560aec4d983110026005400b90f112b60d741e9896320ba278c62580e705ea376c4448567195637c485589baa23f22c46318ceea0bb26cc0098015002e43c44ad835d07a626ac15d8311133a265c01980310722417417a80e7022a06641e188b3115e220461782d70f72321c88980af1d9141761ae899d132e009c4448d4918c632ac459898b176a33bc16a912f07861eec3dc8c8704aa11ec0a6827502ea2f32665c85903fd0f4e1e989e30f060f4c4f18017002a004c4ad8ccb1bff26cc89089aa999726cc1ae912d07a6278c3eb8017002a004c286891b1bfe26ac15d8311006600c482e83c3033204540738ccb1bb6159c30b505d86ba005c0358035116622c44408c6305aa2ed40e886c1208a272a1e9d11f002e0054009912d123637fc4dd84dd13560aec4d98311072243c44ad91370f72321c71483d320ba0bca1e9c99d132e2eac480835d004e22246a48c631956239c4598bb50f420b541e9912f0e7609542bf86d0a0bb005c00a8013123626ac0fa89cf03d626744cb89b3072244dc6438e29010e25245d587b90df20d7415d8311006600c4894811503320f0c45988b11102318c7e18709176a19ac364905ca26f0d741c882bb0622262c4c888811a92201416a82f3226b084c89751338ae216fc4208ceea23f005c00a8013123626ac15d89b306220e3414e81f105e63524459911f078144c62df8d4ea25f0d741e0512d9bfe26ec00b8015002614ac4aa512b85760c441c780eb05e93f0e1ad8fc29a0f0c441c28d06a25326ac15d89b30622005c00a801301ce0bd4893c3850722244c3c789e2a24b061408251238f76321c41251218026005c00a838521fd447e00b801500260d7488ec34912b61e24489511b9e421e7a88cc20b0ce5445e01b80350cea191a88ac4990ab1444e1d182f5222305fc3dd510f8d9a3ebc886c4770f39442e058812ea2130d8c84450e7a1ce271a451c3690ff2228a883c0150026005c86d51058afe1e72881c1ed045d44067d28828a1ff1e3c48950fd8ff2228c1b350fb8f16274a87cc8bb12c931de0fa831b18ee27f287bc5e9134d3f261c48fc8a1eb0e7c72e4ccf8e02333a871d0e3078543ce1e3814b078143c63c289d2a1df1c042dd87b6a1db1be43df50eb854239843a05033806e00d481950e9874239843dc50e7802e005400985670af237c44b050e594222552871c19901ce00cc0188114a1c30e441794d258d2607446928772a1b737fc4b050d78daa192286ac0fb034d42ce31086230fd5224e0e88892a14b07d411150a38cea005c00a80130fc226cc01286c3176a25f47bf891aa0ff1bec71d4eb9806600c475c507183321852836c2a9135d41a60e8868f05523cfc45983c0a0cb16fc67e5061823a04640c281a6a0bf1b0c0125055819a40e61f483e3178d40ce36086c30c92272a816c8bb12ed40a60c481a6a04716e473f50218d9e0d7c3d3501f8dc21b7c039501d865e406607082e0a02310442098bac86ef0dd41bb8072a01f22443b74ff98daa1d727efc4d308b13f2e37c875e9f7b07445484fbb869a3b5a7c4c1830c293e0e15486990e8d3dfe1ae831d03a23cfa6eac391057637545da4f579c663d36652894e809f131c02788de9e8f1e7c3ce836106be11cc8584f3f9bbe220479dc6351e731dac16a4f3787ce137c86a86329b17295400d801912b1309631182bf117923061b186cf0f3d1fb631182bf11cd0f96361861f0cee1bec3f687b707ca196463d8d8b126235140178477194a318c4a88bf90f3e433c39f815304a6017c65785f511c610dc26343e58df61fb43db86770c3e1b0c1f2849b184a25444a78ddf18c618cc3ce83cd1182231c2878414918311dc46084f907d539d619583049ab3010479b4c258df61fb43db849b07ca01043dc8f39030219dc30f86c3219e1cfc40d87fb11ba232c612863317b625fc3ce84730bea131a612c49b079a11c420a85b9098d1fb637d86770c3e1b0c4c58989131a377c6a28c631b762fe43198c25198635643ce879f219e1d0412981a908ee09c40a98bcb102e21d442982ab176a07521f2c6fb0cee187c36183e50f6e262c4c68ddf1b7639d431943e58df61fb437d86770d860f94219873e87cb010437d86770c3e1b0c4a8894f129a377c6318c2f17f218cc612879d0f3e1ee412983e502a63ce479bcbcb1e6d1fb633b861f0d86433c4a8894f1bbe318c31987ed0f3a))) (q (q (ReplayFast.packedGroup 6 0x1e7a8a4c493093e1cfa8a3c38b1901451615483c89b8b02b40548dc50c29450e34c8d269b8b172c6bf8a4c9a530c646948dc51499450612883c0982330443d54ba98d862ea289fc5710f3944f672a83c2a2771f743eb8a6d07ca29c26d0c5331491367e2728ec3136d35fe6cf8a5d0a5614bc2988a4914aa291489d8a591b4e36846bf8a30a2771a8c60850978152029c194811a859b1fd41664efb823a046c05f810499b7299466d8a609b3f1ecc28680ad01520224046852b0a5e14c45248a55148a367c52c90970bde169c30a4da18a1a36842958a491df628d489cc0e10a093bee52087b3011a022405480ad0c2a17bc4b38cab194a0c7c89e8a6d1df6140c06383df1bae07445184dd78c6e1dac16c4da18152029c0458089011a1dcc187852b227229226cfcda12276367a6d0cdd71b42169a6ebc965185e1ecc520850d015a02a4044808d0c2a16c42f787bb0716375a89ec96718c629043d980ad015202240468cef0ace298430a87910bdd44ee33c80a9014e022c044808d0ee60c3c89cc11d1482038418f877ea25b0d345584ce78d2a074467389c2a24f20141e05117861201a4183503b870a0b0c4d7903b0671432617182df02ca4322883c2df21ff0dac1b68072a1ef0b8c16f86450c8e059424590c984d201ca851c7fb1295407e13990c8a0171e743d086c906ae203a7f3c62f0da13f96246816900e513a627384e89ce715943ca818302ae04ea736c4d30d4e28e42108e6d1fce402c7f2901f080a0df424590a321ee3a4c2eb8e730c2943de38c85d3096d428e38d86718ce20a143b0501f94721a9c2108fe52016304c5d981930ba63a4c646895d017e1412805cfe714721a9c21084d31cda3f942448bf70b36304c5d98073032618142e98e9305662fba7f3c6a7084240c460c871b1d26175c07d85229fcb008c334851d0cde1c6c6354fd78f62142432082e49f7f377c4408f390c6d3cb626986129a231b346884e939472006c00c801d12b93a2e74585f30f413a2e4c188051fad38763dc8c8706de09d45d54e0395f62b8c7018ac89bdb00bc01686389a630aec18882f2991729cc5528a9315522a5c76b8a9498eb2cbc8058ad286ef0a9c5e6401380260dda635c0131a61307e0098c1e97e7004c6354bd58026407a500c01318e9273e0098fe49397004c7df49c780263f9a4d9c0131d2502460098090811f004c047404580260112049c0130125011e0098046934f004c7454049802601224d1c0131401167e009859e8de7004c379459d8026167236dc0130db525560098c8a8dd3004c374492180262fca3d3c01317a901ce00980728c1716fc3db425b88fe119a0adc15b027508e612d823880cf0c5415d8e1d0ee500de2498f2c806b0794172403386ba1e9a018c1f31fc2196a013c1cf038e2f1a00bc013008e011415d82bd12ba37b4489401583960afc16c401380ce004c4d3832921ee004e00989b3063a268a009c067006e00cc0188017002a004c883892112aa14dc29a852b1246271c4b180fd022a009c4e784210a46182c22a4027806a272c00b8015002624844aa910712361a4c0e889b30ee6259c652802709fa411a490d1071242428c4e3492180ce005c00a80130a4e258c1968920a14743fc01a89cb002e0054009877d0ef61f74851895aa1ff0cb40334ccd999a3002873c5bf1ec1438e3ee8776a1b70d640e982dca1af178428f4027806a272c0e88ca51956356c82382dd05b2095c1ad8026933b0d2415e8972932f0d842bb87a0804f00d44e5899d004e11e41f18997101d430e2e187ba9f9b040c1864eb98b8a33624f1c3e50049276e14c876093af0f843108636932f265c01382c1057e1faa431c0e710c5274e1ca8bcc936f16fc3dd49219d72019a1b7c17302ea1eea01acfcd006901a6148820c806b00540098017136e276c89c8921006e00d403489e306de246c006891313a61922034c9b713b600dc01a80692276275a034c735006e00d4034864880d70aa41ae8e3a80d301a4035878b0de940ce15483c10f3e395663188b092f325e43b949d380d201ac3c987890de926de01b80351caa005c00a80131236445c819877312ce318c4db893d21861e7c4ad49b79366005c00a8013006600d44db436f86de274a819c30f064243da4dbc34705ca24841ae89b6982b09f460a4df1836606a416a4c1584e20f024dbcfcd12b526ae16384e311cd17a60578bc686df00dc01a90d680cf004c00a801700ce269c4d590e30586244c1b7895b0bd200cc01a89b705c60b9487383470f4225f464b913d065e276a4ddc0cf09fd26de0098015002e019c4d389ab21c60b0c489836f12b600cc01a82e5068e26dc01289bb20661e7a4ddc9b3135643fc4f183910bd2260c40283c10552268a4dbc067134e00cc01a82e5068e26cc4d590ff13c60e440098015002e438c161891306de256c16282c70ed617a44ce8997004e26ec3d0897d12ee260c6a28c97185e201489e8c870f721eec1e183c113b609d42d8817503321f8465a913f21b62eac30d891b123e1fbc60a84d30cba102c4db49bb80ce269c4d58013002a005c87182c312260dbc4ad85671be226ec2b88909002e004c00a89ab05861e5448950ff8026005400b89ab21c60b0c87f436f806600d41b782e4a1c7005c00a801321c626ac89389b2a1c7438c2f4c067134e) (ReplayFast.packedGroup 6 0x25dc6178983100a28c4631808b011202344798a4d22f229c46b3839114a21e544648a3ca2f3018c52c878f147a45bc53291778d56315a479c7fd11e545d60308a550ffa027452451738ffa2924520917314d20c8c51851739482018452a8a31062e3f6a8b8c353223545be1a6906c9fb7149c7ed516d8b7633626c3c35d1b0d44ee1a9879e9b7f01846df4cdb8a0a02fc28f47fd80c6296451887fd227629748b68a690d32336a8b6ca310ffa44ec52e806314b23724522869b19b545ae1c88d30a277018c52c86870d1229a46e48a449a53094c12782228ffb44ec53487fd1a5229023fec06114aa022c044808d12ce318c3ce856d0ffa29428b4c56d147a459e3ca8a50a27744ec518516583d6311a89dcda700c629640458089011a36743bf916514ca1aac5208bb506ba0c744be88810efa0cb451c8505057644ea8b2c08d011602246ce877f00c629646e48a4500c229542628a411bd2456c4a75163869a452c72a906ca2c30c4c0e88faf186e37ba8afc06114aa14d46d391391491457607082e4a2b7318c5da515987be409a7bfc35d1efe454e4be879ea147007c0724d1b870a346a79dcca519563cea84bc3c3079209cc1564995869a26527ecc2bb05ed018e0318d9314e1371e2bc8ba89b2b1f4c3bb4d6b8c4606a431a4d69a1461c32648c7171921354e38387b904fa350a651c2f71946089a696cd470f7d200e030853314a910ae6bb87b880c7018c520409d8af21e72031c063100610ac04e499b99560b72215c06114aa3f64286852d0a4e2914524832d13be29742158dc6813b200c031806114aa29a46a98a5d0df614bc5268d2d01fa0272054c25104ae0f2204ec6791a52259c6558ca50c3e02a4053809d011602244cd808d022a425c063877f21b628c40e88d25208e0b7423c835b06ba25026a9ca6900c6354c526806114aa14e47b88a449ac7093c1564d5380c23652447c8090099200e4478d6900c6223c6a98a4d00c229542dc867501160224046880314621a3c5328ce10efe1edc890898914da318c6b58bb49007018452a888f1aa6293452e86770cf6200c5324d539aa6297433e8a309aa7358c5348d5314621a545224d6994d2358e3498a309a87187c32d488f9ad2018452a8d4314ba187c8a98a691ac629342dc87bf1316377c6a2852d0cb210245228a4d14ba187c05680a7111e292422a83df146218dc0e88d2e9ac7454c5348d6300c5350e6a18a309a5301846948a54a2a7018452a87b91316325c694c7730a5e34a26a1c0630f72262c4c4898d192e318c6dd8d7d14d2350c5368d6b176a38cc51a8a651b9b0cac84d4d6b8d8629943528d6a9b8b06ec0f24d7d864639e237bc6c7101d1b5e1c8861f0cfa07d4711865a80c7350c03140658df629943ed86d680c728e451883170722018452a87b3015a02ac0458089011a29b403180650d86299453091530ec21d8c3f286a50eea29740fa86f71316359c6be46f7872202a40538d4905f2039c08d406594c20224045808d00c229546e68a3880c729b4315806300ca1bdc51c8089011602340308a550d8237128a9c6f90e1e1ee452e898b0c3e19f46f0c1f5126537365368dc59af235f63c88a509af315b43ff8d678b6a33f2479ca49111f01844474803948a10ac6f045a78e061d1a030c061149202a42d380ad11e6291430a88031ace29a43eb808d0112350c5368dc914b229c43f08a6507ca29746a987fd0bdd359e05485a7015a1854044808d1b9a29c46e285ef1af2018452488f3148a169c05480ad0c2a3734046808914e237142f7880d14b216c45208d670812146c2108a5d1afa384c3b981eb12ca30bc67e87bb14720e0c1864d67948223cc52285a7015202b430a8dcd14e216c405384590cea28c47b08d6697bf1b045ef4dcd900602a42d380ad0f8618526b2c14d078523ce5208d65147a200c2d380ad015218542d888f313163d943e18a7091e729046e68a6911e6325c3b9869d146144ee06382d701c228d26e6cd65147a290440187d714e20e2c05485a7015a018452486150b621f8453287bb132220145188f251a5d23ce03088f3149135fe1ae8d3385760b5a695c5770aea2f2a2d3c061149216242d3406180c22902675c361047716043d04061a2a629c46958a691a8629b427680ad0152029c045808900c601840468d7f149a369c6e2861514a216c42b884df1a6633ac67e87bb14720e0c1c580fd065228f408a83811c2203941a2801f047533ae8a98a711a5629a46bf8a4d1a5a262c64b8ceb0ee629743438a309a6716c46bf8a4d015a02a4053811d0236031c07e851b147214dc67e8a451316115447683df09fd34ae8a98a71015a02a4044808d1b4e18546958391071628e451e8d630f2a17ba695c0a91a8629b4276915314e2369c05686150b62373419788030fc229943dd89891a6629346958a5d0a5244ec5228e4f14b134ce6318d3314c137360458089011a1dfc6e6832d147228c489b8cfc9b9b02a40538061023a046c05f80e49a570cbc4ef8d2a9a6702a46d380ad0c2a350c536808b011202342e58a510ae231c46e64ceb9a6602b40538d2d0a6e1dcc522867519d5455e18c82f886ef0a841bb51558d960a9c3a0515390061f5c534852b015a02a45268da70baa18526f1cde314b1454638183a10f71453e0ef82e4a29b1c1c3dc514b869a)) (q (ReplayFast.packedGroup 6 0x29fc1918aea99d31ee46438ce8a283095c8a0424d84a609328d7c317058a07b487051ad8ee630c46d751ab861e0b8c5c64fe59fca2a143438b589fcb19e43498a8680c301847f250c980c24322883c061220d43de03090f6802701840094c6b80c231aa5f9c06117e52f560308bd49403018450049cf80c2273a4e3c061138d26ce03089b28037018400d401980c2006200ec0610039385e0308e168b3f01842cf46f380c21bca2cec0610b391b6e03086da92ab01844aa46e980c21ba2490c06112412fae0308bea80e7018403951a984ae43f25d7c4e109c62eba8d3c6a70e32107c33651a5968e26dc5c051a380c2018c00c801d0036012433651a18c3e19e431945a58c0a16922c8c0610b2a1644039519f82c240628cec31f174543e615e831f21f22e8a8cdc329231303848c451998f061e1c5a4519784ce0b9281ec061003a40f28cac4b1096a348a8c9c52b167146465bd839115ed463e55e81f51699308618c8c20a31b185c30d848509ad30866108772a3171f8464f50ff80c243fa8c4d01905c6461e132918582d20dfa8c1c26904ce0b9a8c0ce55229541064168848995b018400e9040948b0184184866f148a19aa127ce390e7d05f618981f50cfa187c0e88637124a24b45fe8bc110ce310c6a1865d05e60bdc018822305aa0b6424e817d049e0ef40a7881b195945fe149820aa2fb01842cb859b00e545ee6a38d429a5b1bec6968cc2a2f3018400d8019003a244a8b4c82d106d459e03083fb101a190c3238a19091a099c039515f83ea1a2432e510b89560f6c23350ad82020c32538c18b14e11d5e30b87570c2942a634f866aa0eb1a8c33550698cf22a9282bc2870ec140462e98ff3883a14727f8c29921e5215642a884c9fb72a642988a9c9edf0d7c15383c0984325c440289651782259c44c8c63069a0b0c638914b21163ab419d833908f6051c4078c15036230827a9c5570aa205ec88542b385661d8a6f2c1a30c35378e12282ac9bab0b0c4738fec9b9326245dc42fb87360b0c17d40f381e6023a6e0c00f152936fe3ce832519f936ce1f28aa89b63096415a4da7817204ba6d0c19b1d3d36766d783252295364e104866a9abf12c403241b7836e08ba6aad14b1a7f0c947b24d25985e22e43dd87b70aa20a0424c8ce898f7103c33d8c7a99b72a541618a92997340b43ce4c8b95b2074453b4a1d943a29d263bc311063a29d260fca97152a0d346454c1195be1b0c56c4a71818604ea536c0610032307a532c61f14c929a630f8de494cb196433e8677151529764a98b190ae22cea52cc0fb0a3d29564e18cb121512936030801b003a00644ad4a4988ae11642418404948b06445f54a418526018a51cc1030a3d018e0308062923f254c3ce4541859e1502078c7b301e1042616781088e5f1a8448f472d80c2056403945a98e5a026439745a58b4a01bc2d4404f814a013a518c31d20d100363d9800c804f00b401349cb8d0e31da4dfc041202103c616780f082131ecc084499d807e3d4a4bdc3111ba9257e1908d24833f02840cf491fa0623fca481c9cd1edd23ce18e899c909f0c744df47fd8dca213a3d5c68f2159111e33e897a806f029401b4239849641d2056c28b1fe102ae0de8238814f018400d8019003a247a046c0610036006400e895e8117111c044c0610032007400d89a280cb018465c40638036272a030c06114aa018c52c80ab148a01943578a6919b61eaa032c06511e6357c534406580c229540328a69015629140318c1114b1019651c806114aa29040318a59011229b46d98a65015629146e48a49015a029c2938459149a10242108a5d1e4e1f4c5188a710d0607d41c880651c490226520808d01160224481877f00c629640308a550ffa0d743608d3f0c8a29240e185791aaa28e46688a3c9aab1ff43608d3f1492018452a8d551abf02ac52280631ca2296269fc0ab148a018c3758a5891e723cc0318a59015629140308a550c860fec3d54cdb9b4e02ac5228063101a296251ac39b1d59240e0558a4500c629648af8a6910070cbc72740ab80c629644018dbf14d21aac66d8a390156338451a40ab9b7e29a4401806314b21aac29e80ab1482240c536835d1b7e29a44018de300c6296435586450386018452a808b011202344c589891102318c6f7916919dd336e6df8a691006378c0318a590d5619140e1890314da29040458089011a02ac4c5888119b61dfc697c35d1479336e0308a551b4236fc6ce8a68947b0c446af40ab9b7e29a44018de31b621f5453880ab015a018c52c86ab0ec21be40308a551482022c044808d1b5e1edc51e85b522cd29862b68c709207200c0318a5900c229546d98dc090073f6c216806114aa02240468d931b7e29a44818ce5100629b43c385eb0a5a34fa401cd9314e236fc534880300c22954520808b0112023453087910f26294451e838b20ae34ba481c06314b23f6c40183f51b2623cc2168061011602240468da70d4219148bc87e70f0a1e1c39885eb1e1a19ac21381bb19b6240a8bcc063181e29626d8c06314b202b40558db0a2eb0b5416e82c101a1169e80f85a691e729840318a590d821b74479517381fa0ca41844de380c6378a401c80314913f6e0308a551b4e140c6d048f394da1ff63fe8a4900c229546aa806114aa1ff45248fdb00c22954520917322ea) (ReplayFast.packedGroup 6 0x270c5474a058806101c0108a04a55b113c2418406a5572c6c954c5351695473e14a87870f1a0a1c04a837d21b20e0c954806f00e2120c95187630fca4aac8e78564a55704ec0608034a5531e1c3c6837d080a101c010844f0ec61f948e792a79ce618528e7c6750f1a2dc45ba85b10f76172c4c58c97239e4a5c952c52b163d4a8e037807106fd4a8622283d7080543663ca90d8a52b2dcc946ca2516ea1eec4c589891bbe318c319879f24bf2bc41ae8aa2a1b3497c5dd801b051a019486c863f03812eee0ca818d177543663c890d8a5130aa4578523385fe1f9c3bd50d9a1b20254148828d0382007c92f8469251248cc3c683df25294a269448564a48f2c4c2988b38a4670a5491984451d1d48ce92f84690f1a0a5404a8023003e0e0c1ef8675080201bc241928d0276070c2b287870b623a3c21385cb248e1a945ba929d2465491e3c386bb050e0a5492350d98f2a436294fc5b1247a2dd45ad87bb1316377c319929d944a2dca94dc3e516dd4a663f18612a4eb49d458f529794fe35f45755293952235f457e50d9a4be436431f928d0f2211a2948c7bb0f72490c37d9244a1b3497c948844f088a008c1ef840506fa4a3c037928d00e2007c09d85650f224a4c86c524da47a0e0c926525da4ba262a86cc5b100360a540e183830cea3a3c91e92970d622dbc5ad8637124a30bc86c8b74a52f006c747923d038619d45b88b5b0b6218dc4928c2f0f760e661cc8b26a52b070c1c186750b6248f4926d24d124a30bc3dd8b74a527007c09d856500360a1c14a87c90ec63a3c0f48cf90d654a46011840307fe18fc23f928da51a4a3e0ca818d0ac94a3600d8065051a0702945c09701320ee2944d2830a094a1e93f9285801e2b9456c8adb07ca2b7a941c15902754a063c89268a4ff003c571527d97222c3c59a852d16a5465604c8097003e1e4410381c1232a08f4036813b0aca12ac2578d22a4f70af4662516186a6458293cd04524ef147493852758a562dc2939c32905bd49c658f8b7124df14ac598526d8232046c0af80e4a4d72c8426e8b32a31f463c5415269801e2b72933c4dd1661499656984dd15a1498e011801f0aca04ec03783ff24c3111428e525f8f2a026404b878d077148b6319879d245a2c6a92ecddf2499496e3dd898b24b3377c92bcb5b24ab48f4929c637154e49460e88a88a49f2e343b9524d8c6e2d6a90fd21f164d492e59b852f16a9492615a92478fca1d8a91dd23d144a2dbc5ba923b21b105f615d817ca46349141f29231165949165a685b9165d490e5bd8b330b722d42920c40f161548fe5b3840f161948f66fa8b5aa4671eec4c58ddf246548ee4c592399bbe256291bcb350b722d4a91acb8716bd48ce31c8b5aa46316e45a5522f8bba17345c1522d8af22d2a915c31f24530aec5e249638cca07024acc63316b5244e5da879d15d215e4577490989060ffa00bc0c7008a011c18683830122024c047877f2452244c4b38965195630bc00b91fb127a012402287bb0b6214943c88963136e2422489c04300921dcc33a891312c214d429b89591fbe248a489c6750086012448d869d12460fec22b4017811e024c048801707560b5c4898349011948a6187831506123a4a913c4731051278e4f1891ca44b2dac2b88b3ea44728a408e522183a20c741134c2d8cf2350c6168772a43f14d45ab43998a6a14ac5ab85cb16710e5e1cb8399175547ee00d91faa43b120c244861ca437120c26b5219859622ea90bc51d0a3e109490ac0fb14d936866d083c69dd304a4774521386463d2a908c2910415483e2f285e300c548360b98ffca4171a8c8b34fcd8bca178c3e787cb1f9a0222904ca830d322d427e6c209061a3f3428d8e8ea40f323c19d52058c0a140a8ffc423009142b600e893c9f9b3f3418690ad10aa47fc0224fcd87623f32901c35d078548065148114a3ff108c33951fd89ae18728fdc019003a251a8fcc7250e4629b28fbc7190e3629b28fac7650eba098c15a51f38f162bd28f8c851102547be6378228a3db179408186670a4947ae3798760a3d31e2c5a05127a24e260a8f3c2a91c75479600e80190036258a8f1c209139e14928f0c699150d477e03983fd0a05477626b8614a3b7318c72651d98cd6082404551d7a2fa14128eac1df05c5474e6328c7090ab1ca43958a6c84ef0f7c5d4424783c2432432441a9835209dc1238854a3a3037417051cf8ee62a141918af0a39b30fc03251cb8ae2155a8e4c75b0ea609aa8e3c1eb03ea45cc55f4f9d86ba30541e082d507a6084c42ac1ff10aa075a2f4c3910caa18942f4425186ba22cc4be898b225e0f0c5da8cef04a238740a68f9ca38b0f0465882d4a3871ac462b45e986ba0c4415d87b9131626244c888811a92318c40282f305ea33bc5da83d305ae37c40a8847b0bd1470612e823ca37f04b480151bd98c631c2636c9c30c3e31b278bc66b1e2e19ba8ddc1df0c913c4e1a6838b18e2452c1e183c10aea15dc8a08bcb1c3934ae4b3896518c630bc8658d2b1e261c042e087b69e270e7c8458f131036402a695c965185e432c4b38c6321161eec64385c310362eac695900a98430e146104237846e006a8dcc0991d2219cc33586a3084d46de10386b8a36b18543acc7590c2d0dce351808a86e30dcc1b880729abb0b7c6ae82e4a36729fc3498b2ca363))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b45695329a62a436429592efa5de2ce2993cc1f15592eee18d8bc485ff2eec2ad82fea64714cc567531f87ea0fc498f52798b1e01ca933cc7115d516be59284dd166d0ed62e593190b5d0bfe17f863f17760f7c93c83d707e20fd43c6878726464c7c1da851d262a4b949778529159e03c454c43b58ace0ed4195927305c60d1c7b18b87818e2e1c4be88ed163e499c27f53258a522a62991d27905fe0fd41f886ab263d4c862948ad2a63f43345b8531d964a2c4498dc529166d4c660b3816905c949e65dd92790f1a0ed42c492690b26466a98bc51d24f949e617f863f177632242229278a62b2b4459380f1153549e62449278a6270ca417142ff8f220bfa0c6c191031a0314047529186a60d3454b503795c62b245b58b7d206e2a3a420cad918e22bc217fcbbb0ab61e345dd88410b26162494882ff0d6249a41da930b8fce32ca17fd29105fe2eec24490df10821e342c985890802008c98583b9076a1f9c04b877b0e620bf433986b4a6171a9403483b9076a06446059268a523210494884510f1a2eec17f8501077206440c38114a5232eec24490df108214742c4927c970f1e845b942ff977621042ca878d0a02162404a8b8707de0ed40d382fe970f2eec420858901324b1c24490df0f1a14742c885930ace0f7c33a8401170e1ac435483b5247a0a1c14683830fce2dd4659929106f64a144c5826b16c2377c0e18636970f19d45c3522f969e16e45984b87850e0a4414a87e50ec648bc5c35277a53a1e7491c897d1162377c3198ad9157e2bc45ae916f150924f600e801b127948be339923c970f4a749178b870c662f6c4bf879d249548e694e930aa45f2d7c5be8ba916ed21063c38bbb0912101c2288bf7255a159c1ef86750f1a49dc0ca8841003a48e491748418ace19d491c8b73050e0a5404c81950b62159c1c193130bda18143b1929d0f3a21045ba53138b620e0c33a85cb0b5e059c0b19283061e047293bc3df1776122495084070ace19d493b92398d621aa491c5311a4de2c7a987ce0b0f4148e65b9929d247a48e2986cb25166e14ac5be52398f3a48e44be530b98c61e745b94bbb8f222eea984d0ff05c94c1e5628a8b15ee44dc554530586321dca95ccb5f16fe2df495c8b6897771e545dd53039be23e72980cb650df62dba97fcb750f76262463192fd969e2dcc3d092fb8af22c7a97cd2d716e9493e92790d8a5ef339428e4cc596e2493c4b38899154e37dc56e8cc516e54bd62958960a5771cc40444e59a5763962978d2f115c54b969728b26a51f11fc1ec83fea4672b6c37d8adea1b32b845bf80f1155531d655c8c7514fd2eee3c3928f0f1a0ee486c8287051a2eec31f923307ea0ff404892e18a0a4b6e06d80d906f609ac0395233a5b64a3c3c683b917764b8435586af24664bb2979cae317024bc60788aaca5df2b4c0788a9ca5db2c7c975cb0b25d314a459852e7966648fc28c52e5962614a459c523385220ed42e5923318164b62970d2db0b621e341c1867525c22dd45b887bb1316325c971ceb10ee54b863c692db21b24a3c1dc8291076a2eec31f867525c20ca417180d501220fc47b0cb71073316c41cc92bb15a22ba47b08a7ca327464c59352e1a2e60ed296dd28f0f1a0ee404c84690aca1e1c926850525b54a3e04b8469251d4b6e3c683b5177618fc86c83830772026414884690aca047c96d802101860c249709045181649a43ba84830c254b86187867506524b7e5ba8b710ee6259c64b889915ea2a9c96e89ad13ee28ec1288ae2a5bb0af41a4833aa5b70ee404c84690aca024473983f1249a0ed417fca29022a0bfc08e52d9a5a64b5e55380f115b94b4e0078ae497771e545dd52cf87de49f25ddc78717754b366458a94a52b2b7489c800ea39f007400c89a697771e348e78bbb21b20e0c1ef867507720ed404c829505224b3c2d892cd25a6172c96a8673247a44e494a52d5888a4b2a969c0990bda4b4c35a844507de14840808090a5a71f9c9698cb324d14b4e33a85b10ce6146c184830f25054b365dd878d07724b3c2d88287052a02641da838307be19d496892cd0d4a1f84659925ba4b64af2966d1cf17761e341dc8295050e4b3c1c183b501324b442e585b10522436404c8675259a4a0c1878505061202fc04883ef0d6d4b3635392cca5a34b1c2f687630fca1ac43528ce517492eee04b8bbaa59f473c04c809508d24b269648564a59b19cc965c3d7084d4b26926850494630d7451852c7889e120c26a51cf8f2a473a962c1e704d54b0e00c8024a57f14cc5954b9997322b1c1888af897332e2c5cc52bb8a5614dc580528396ea1eec4c58c970ee62dc28e7d1cf25061e340c683b8a51b2b4429a8ad6a5071e348e7837d1c2a159249ec019127949360609282a39f473c95d878d076a4a8414882950ce648f43c392ad06fa0e0c1ef8675257a4afc2d887bb1312318c5b9928d258249341a38d90a58328943cf52bf8aca4afc30986150eea39cc0618308a57f1f9c5b98cb325094af63c68b74a577473c14882950f1a0a1c04a8099255a0df43588763140a1f843ba8565076a0c2407e85eca39f4a8414882950ce6473c35952b987ca2dda8e7d2a105220a5433991cf25694ade592853516a94ad633a83df24ad4ace59292b18a562cda92bcb711d621dcc4b38ca524ad4abe5718aad15f6) (ReplayFast.packedGroup 6 0xbfc11e89e90d7218fc17f89c7020201148ca846925763a44747851b2592498a4e3d357138e0c324f4c675088a1a8c9309353061e158e2d88b75260235c45b845618bce1ee226dd0af15d512de56f80f1155108f611f82ff0c7e1e343c88139047a3e241fe86b913d2136c25b8561232a02fc282456188d217b495d8565041246e4061c0c3008912de7159357056e4aec1208093061a4b6c3328663018a158c2b084b693d31e3411f82ff0c7e1e4409c823d1f120ff435c91c1249217348ca8093017e030c2b289e9095619cc18082e325f149263f1938f1f11470611f82ff0c7e1e343c88139047a3e241fe86b91c564d5c15b92bb04824b840494f898fc649f41ff848300de4a3c35c8f8914e215942e692d525760824339828f03824d727c4d357257633162e68612847b1e3409c823f0c7e0bfc22783fb04791d660078ad6847b1f8c5c186130c3a17349949313020e0ca406a830b008e080c0314139812a08fc11e869f0f1a1e4404b846912c61ab42148c490cea18fc7c487590e6604e42b285d1258e49243f2876304c235749964139812a084408f8139011e07048e08d5d198a1adc7f4cfe915c91d6604a869f012e11a44b182ff061a083400f86ad24fa174473987590ba24a9a7c4c09708d20ffc2418f88a72f2b8c56b857915a13e2604a8071012e1ccc92485d11f12159296fc5e725bd4e1e56d838b15e5258e0c98962847b08fc3c68791047a0fec04b846907fa135c3f1818324fa17842b2818b0a3d4d8e1c88acca46f48dc5bf49638316159211ec09708d218fc9b186b907fe120c04a8071047a1f8c0c18b830bc2159409c818b011e258c29241838ba2060c2b253638fc611149b18b830bc2147230cceb1001e28ec56b8a9515ca2ac4566938706ba0e447454183830618629cac0df23ad2f16161831b17894e4e557831f15f93f4e7e98af6a71f135c9c75391811a45e47b291faa71f141430e811101ae041c18591b7008d4e3601f865ea7170c542a15389855240ea9c3ce7f13c22b945bd938595fa30845655383867205e4098538195e64514543481d867e207419d537f86ba2b329becc1713494dee207915e98eb2b4c55c8aeb070a31d29bcc44f0c294dde5708a8d16d22ddc57c8fbb158d4dd6595857916294bf61a392fca6e747c40ea537195ee0e14562536ba6d62ada11fc787047d4a269448a84a6df0b0c5634e8f81123a3c4d145438a861dca05fc0bf00894dae1c28ae8847f1e4411f53698af22d329accad917722afa9a5d3310df62b146f98adea6632b6c6f98ac093c7006452680a70036278c8fd52b58d8644ea5f2cbe513f948be2e5851c8d672afc1f28ac48abf0f9457b455d956e14d455e423f847e0bfc3c693310d76113c22286b30cea15749a190dd0abe19cc4f492b50b624d648d5c30d02160c122afc6b30d7619d49b585b10ba2173495d820926b1157693486bb26620fdc22786b30aba4d0c86e80e301b601cc2af866313d24ad42e68731051e02440ed81c093d312bc234455f889e11149b4855f26d51576998855d0ab644e22aed3310d761114359867524c22dd489c85010b2215745b889e90df2198c87289e7061e48bc6b850e583b6070412e82e493d32dd433990e513d203141878301269543965b88b7521ca4dbc0ed91ab269748bc9a5536f9a46268a9b6c0f700894cc65fb86bb26624dac2e59270a6d71f8c25d536993463a3c95385d10b9a006a9b3d2a305c908fe3c8823ea6cb2b341c88ab0a6c7174425d536186a60cfa5e2c39b17894d7e36b8e92a6bb0c3407ac0f50089351e6a38daea6b74934172534f870a2b2266dcdf719b54d066178b31169e179c660423f8f0e08fa941c39b156d08fe3c682ff0cea08fc2d89341269e2dc49a18b750b624d6c94191391d614d6e5ba85b1080a01c49519283061e3ac41828dc505bd4a0e2f39282a6b32dd45b8934b22722e329abc20906194d4e2ee85e10a4228545368f29134d4d063c6823f0b6219d49a0844526a64d3e5ba8b71269e4d563b98ac306362a229a9c55b174a49a489c8b82a6a3179c3dd4b8b97162e64549534f92ca30bc742534d959e14e456b534b8d6e4a0a9a4cae307362b229a0c4030ab64a52892c11d13d2449408c52579e362b0a35bcac307362b7225dc44f0c250df69308b82847f0bfc9a0934307be19d435b84bb088a113c35386150c261d343ad9257041f10141be80710aca39cc25b8183003e0064107823f052d12ee9a184bb0802100c24192b58aca18540c192c88d6f19d41ef86b70d4e4ad492bd13924ad4d1e56c838b15e14ad635b86a7080a0df4037856514e20c1c19492b48d6f12ec200856500de120c538830d0d6e38ac33286630412011c25b813900314d063c683df0cea4d1c9a5934d0d4e40dc93493490ace4d045fb534da68e49f29a5c78d24d24d248cd8bf69f233e445715349a2724cc22f3c5e715b94d1e93084bb080201bc244856514e2147a9a2c1d115594d0e2c48bf6a68314049a0503795c62df45478ac915f60c6c1c29036a68348f4987897d1bbe325c91a863716e22a240e191ab1cf14cfe29a8b4e85ff1e5417f53358a3a4cd4290533d8d561ac4200533b8a6a2a0a99ccaf51afa2a2299bc5b9169d4cd62ee8a6ca6670644536533196e24cbe5a78535163d0bfe3c882fea65b003c995cad7159e)) (q (ReplayFast.packedGroup 6 0x32cc73a8c730e9a1d6c106896301324b4290dcb7524b2262c9a846b796ea48f45ad8e7f1316377c89c925287e71e441be87950d4a1f8435585b107be19d43bd8dc7065a0cbc35b925a86fb4afc98f937507e60df41f983d7262d0fce01083d91ce64de41ec85650f2a008473983f3271e025c90d861487e70f643c887950aca008473983f323ba18fc3c6937fa6b64be28eec09723b94dd695f931f26ea4dfc1bec3ef06f94dfe1ec879507ae4e142b2937f271f49342828a04a70b0f643c687910f2a15941eb80210c7e49a49ad937f92c6312493e535b82b64d6a9bad2bf00420f6498f8e7323694da61a48af4a63f1e443ca85b1257e4c7c6e3935116b6262c64b92a6a6a70c6c55b4e53a6a6394a9b3c47b0f3d4d7654d81d114f94d5e563839115f14d4e29a853716092e5e5cb934586320c6c53c44a7894e12d43b153438a4e2c8299ccdbd0f6d4cb65858b310a5a2d3a994d3010f6d42d685a8b30a5fb08cc0e052e18b6235c296fd345151d4b6e8c88ac4a58f2bcc1c88ac0a28b2dbc57a914515114afe3ca820ea57b2b0c1c88af4a5772b0c67e8af4a567070c31c52a7a6722dc2950cb1d253314ac59752819636493e2958b2ca4772c242988b2e841f1e1c107440393ee28ec56c8a7715b605f4558420f97ba005c10784030d4a101435492988807100c00b820f0f1a493c91d9280a52b003c92c8ad71e7b2b345588f3d15a548ee99e92a3203948c65ba8b7316de48c491d524596e64914921929507ca2cb294cc401091244e294ad2450b720f945a552778122024c04789e2a49f1e342018bdd250e1e3420187e7002e2f741ef867519664724927856724e61e4491e9276a4e72dac5b08b79151e2bec56492638df61b5a92bc3e515b1493e89c820ea39345845c04bf7a5ae2fda8e0c6a5080942be10483049b8f1e4495e4403802e083c86e8bdd2686100c99e87e109061874088877a9b8b3d9c4c44bf796c62b945c08b7b15222abc8578aca880710141078bdd268644e2107c20f002e2f7420186b1080b1e4496b92bc841f005c5ee84030d521ac43c68675041e0f7c20249a396c62e045b68b7b164e2d5c30f8dc6880b1f9c6598791247a2dcc58f89a324ed083e00b8bdd08061aa435892a1255a1e3417f867507be10146e28f0b00e20ae43c885a9041e1adc94f420f97ee083c30a4dc580e20cac73a8dc525460b7a5eec78717b9439653a8f2515652f7600b86ab0f1a43945ee91c1239149262968ad6a3a71bec89b8c5ca393162494051c18b1246e63f38cf8a2c738bc4c58d4924ad2f768b180170d421aac3c6879117ba466e5b9916115ba03c49488aa91e532a945398a971dae2a4a5eec0170d5643948b1863f07fa0dec17f850501be035c19691ab00e6011c79481bf17b9465657a8ac316ca3b5c5445163a27243928b0cae516da2dec5488afd1f762b2a872c0170c7e1e34822879121ca18fc9518088a1cb1aac97c50af8d8645827c4cb59150e2bcc4e18aa49d1f1b0c8b14bdd856e09aa5c5caf3070a2b024d1cb4f0af22dca330c2a91b050ed65ee8b01257e2c5211fd375166d03fe9b48b6a81130cbc16f40178f0e40943c6823f076a005c3518c890a0218fc17f869f0ace19d474785890b221a8c93e82e504c209742ad851f0a3a19943308425052e43944d180ff01110ed63c680170ace08fc31f8675076a1ab464485010b122e2c5708b6916a62a345bf8b7d15f231c469f897d1a9229c48064d3f9a7e31c25c5c58924fa16542b38f89001e2e2c571896718c6271a7c4c56705ca0b8c1a3830f0ee6259c63187a1233640da1dac3b520493d8663883251b5d0ed63c68017047e0ed435c4e078df636ba5c5c773061e2e2c07e8f632052045a1dac4890ace18fc33a844507f6381c1da851d0b62172c00792d314ee2b6c56f8a950df60c846b84e8f9d621dcc4b38c63138e4bca1dac3b524c1381e9598cc5978a136c8e9843c978b08f4568443d8ee60c8c21e4a7183ea381a4e3c7a125222a546778acc93674a449bf8a94887b10f453f40178f0e005a3f1cf2f1b5d11a6567853115a50e667b28fd30f6d08f62958ad2827336bc54b40178f1a08fc3c8823d0d3e005c5b88b7500df2d9456e8a89178a2b0a00bc78d047e08f434f86ad02721e4431f82ff002e01bc23492690f1a1e4411f823d0d5a1a7c00b82ff0c7e04e489c806f87fe01bc2e59269254649ca037c3ff00de4a3c931856514e2149418684290132083200bc23f047a1ab409c879105fe0e6493e8b7122720dec31f850501be035c4d980172356080c0df80632392133c66244a3829a0f221ccc23f047a1ab41ff928f0f1a04e43c8863f0cea0e645ba928f0cea2dc4758877312ca30bc25185b126a1128e33a8565023e4b7a1ccd367249a3d842b2423d82721e443c6823f047a0e6425184692529186625884288ac72c4c25dc53916ad11a62e592c908d212ac28e44a396e212ec8664399897619d41cc83fd16e249f42b184a30b6239fc4c58c972272493a251d29909ae128c964456394de27845728b7b270a2e021ccc3ff09062dc45c187e30732184a25dc9c70cea2dc45b987e30976158c9278c310c31158e4e387e309761a8c1fd8b750c7e19d493085b10ac639fc187898905be318c97e44bb8b9612ea4f4cbb91585271e1fd9270847b04e43c8878d047e) (ReplayFast.packedGroup 6 0x16c454486750a2e44045a785b9166246d493ac31b262d46d62d89101169e16e459891b5151219d493a93179ec62b0a93ac965178225b449a81f50cba0be420480e70a4546d63ca85e68a2f16c458f851706362b0c2958f631661145e57a8ca5163e4bfc4b689351aa625945e0844718c6274450d8a5f0a8a33ac8da8bcb190e2eac28b85c724ea2cc297fc3e90d9a18ca93acac3190e318c67589d11436297c5e58bab0b7a27a60d78b4e8a2f07d432e82f90a2e05fc4f451b5963e286c52f87b524ea46d296cc78725b14bee3ef87b0a5b32dcc037867516b62a9c54483210ee6259c65589f525a31e5456e52cf8a5e2d3a964c8c507d548c62c48f2ca36b1dcc4b28c2f12da24d46b886590f72126c0c089e98a6a20922c6ca851aa22afa037c79116ea1e440378b70887b4c4458f85cb267d091e038824680df01bc2c681c50cea1e543c889e9173a1e4457a87950f2246d43b9843d064629f429a81af150546d69808965185e46d22c6c06f038a1ab496486490dce1bcc918858ca5930784916858d8f224332037c7870f2a1e4433a92d70b1a1ab40378f909e6736ec5b78b4f1e661cfa09cc13915294afe5628a7524262aca956ca891a4e2bd294fc52b164d479e2c0857f101d43261a691e6a16f42dc599463d8c7a1b7c86452958c4a19624f4cadd13d24d52943cacf0a6e2b425efccab18c644ec5ef8c0093d34c044b28c2f13d14a161618bbaa463038c9184fb982a23ee293cc353057a0ce2710c1f31c4144062c491389d3714c459841c58c76005a037caa700de44043b9832114f63a6c29881c4a20315144b3896518c632ac44c8c2f15ba003c6cc913b0be211ec5448353057a15047cc83210f721eec6438c171cb6297c50d9100a4e32c442988b36a4c31eec3db92db0df64b1a92dd3010f7149369ab8b7ea48b0aec54c937b14e54906588840f166d48e61d483a700351ffe3ff87b8a4631644284522d8b22140a81ec019207948ae00d801d003247942988922a453162c93c51c183c24c22662c81b10e60aba5eec0350b531624281458d9d624b8c64b856595ea2a9c52f8a1b13a209445b9420f96d62a3c5be8afb159248ac556415b84ca0e0209dc31b245100d601a8489002e04ec35285a90b2616243c687950f2246e496c413b827600d43c88795041e0f5c28e815b24e1158689b853e880f2ae42958ab6802f1e1c3c68017006a12242c684070aca1e543c8856716ea4c0491c89890ac1101e33a858d002e00d42b384890276101c93087950f2233125c3caf906ba2aaa2c6c7870f1a163401a8489002e15943ca8bdd07ae18fc09d83df0a3a1e442b391c125f202241a3832b170e0b8a8e0d1c12391486e0c2918ca3832dcc987930112ee30bc2b051b59b5e2b722c6c017006a47042c68b830f2a2f7409d91b49d0f3a1c7f451c18f22005c3ca8bdd027600d433a8567198a46d61eb851ca2332dfc5708f6115f133169868cc516e139ce9808b749a0b318c5fb4c4994fa07d455b4bf7954e33bc57a47bda482197a00bc78d006a16242c9813b09120f7c33a80170f7a437c28e87912461005e00b80350b12140424486ab267a008c3c8879524d20cbc4f34a05a69e2b8a00bc0350276122400b87bd1347437c28e4963961614e45a747bd87ea4afa3a6c049008a148a00bc0350b121e5496780168bdb0d3457245a98d421aa420345658d561ac4203455b969e0fce2998b1e86fb149c59842ff959e29ec5848ab514e22b9a0c1cb090a6e2c720adc589259d04ee2ad803585fe0f7c33a92bf0042008c1ec83d706fa1e443c383f30aca1e543c681830276056c2f6874d0d5249842d489a3250e491401a809524591d363c68a05012e02544b187310d6a4b6463991188bdb0f5c1ec80210c7e0fc4934935b12c631241da415b8f1a1e542b28e730c2a113c24184d7255a025c31f937e8277060c1ec878d00461e541eb83f507de17b201ac13b249a056c03680348bdb1ad49648097012a258c398911918e610120c1c3d90f1a008c3ca856507ae0f7c33a86ab0d621a942f68a05080e4ab404a896300e2083462481e5061a2dd40c192a301124a520c1c7e1030517b635286ab07b21e340118795004239cc1eb83df0cea14748da8dc7259202544b1820d061a44e494a43f38f1a1e541f985b1257e1e441be82ff24b6026404a87bd0e9a17b49348bf706563d025fbcb7516e62b747438e0b25fd1d363de802307be2fdc8e086a9247a16c433a8dc70e9a2d9498093291316486c6a28d051ce9470620380710d6a0794951808923812fde3de83f10b964bb23ded25b0b620f5c1ef83f507de19d435a8bf704122dd43398e750df2486c2f387bc97ef44e45fb525b8b62496c94f92d1262e48b697d8b73004648b41da86a9041a39d494253178bba178400e52fb80461a84106922d1cea49a2968d25b07ae0fbc99685e126694a7e25a8730a4b717342e8801ca4b30f945ad5253a5f62d3a916c3d7004644645ba83df0cea4ca44c589891bbe318c5b99253253a48f4916525387e20ed290dd29d1316377c3adcb5b0d6f1adc553474d96ea2d9494f8b5b24e60f9496d46b79f5e2a221f9c787257e1e443ca83f306fa1ac435580230d6e101c03892a303ca1e3404492688d6f0df417f92bf00460f643c883f30f2a1a9435585b107be19d43c686b72436))) (q (q (ReplayFast.packedGroup 6 0x2ac2340d44f0d121a04545544f961a1a0c53d54458a4e3102a12c1df21ed466e123919b19c25094a19543f8d0636b60fa83171b5a3542a12d06f288a50fca128791289b2dd49808daf27b74f6c4c54fcb87160d34459897d13160f048a587b905321b047e5519b848e41643c8919aa89719140e18a3ca2c303c48b0519ba896466ca1f9444a8975094a22544984be1d9aa23c1df17e151161238cdf1d9e510e3c6800e9a8f2bec5c08b7926b2351c4b554418a522c42a1fc247287550f6560916f150d50ee3eb8776a8731e2c5b254378f162cc2a12c7e1284950d63c58b1e84333e5410c833aa7572d545a58b4d27562d5a9d2d3a5163550ce3c88adca86322f41285067a0ce0942a17c3111fd950b626e8f6528573b544c4542984ca01ca9edcd4927b5509e123877ca7e32b4458d8b150c3e4fc2a12c2470eed4f763448a84a64b4c9454e4cb199623e22629ca8b15be2d9c5ae8aa915ee314c9ee5423954629cc7198a96848f1e1c12354218202445aa0fcb05283b14a4595541b954603c45b153f7a7ee2b4aa0cc2bd154d505e3ee8cb2a82b2b6453b8ab124c62b32a09c2a92389091e12394118f222d92a07c5331611503625c9070848f1e341234987930e34c2a03ca6d003249b2123c247280d405e80b8cf0a81714b45aa54098a5a2d42a03c5650f224be2a02c4b716f54f460788aa2a6b32de437d8b80a5372d7437d8b62848f091c2b2879127a22dca2f0c04901261782916d35916c5091e94d806f065650140e282472459501694d85650f221bc401a8b9ca807083473a52c380364b0a94dc79116e61e442b2929b27a32dbc976d3d115b94a6e7b1879100de4a6c35792eca8030cbc06e81a524454ffe2998b50a7fb0f9c58953fb84be0984172529b9f621e443c68b5b0f22159494d8b74925f24bc6a8424f849e1e729fcd25715c94eee00c93baa7ef149c56b4d0d8386343292bd25715bd15963c88564a7eb14a459753f396263a64593512581c20cbc89253ef9a960be27b3cf6712614d060dd8046a4ab14a456747538a4e2c022b2cb6516e615943a9803500de1f843c686ab247a1ac492a85030ace2dd49f7930f268225da9f7c51d08122c2c7b193f28acb2d9403786b10d561e342b2923d265a14742048add001e32cc9f98b0aa4ab01bc3588b1f16161d562998b4e8acb15942c486130a061d5401a456596ca01bc355878d0d6219d49f78cb316ea1dec1878b1f0aca49545ad45659bbe179c2b253ef80de1aac35893ef0a3a1024585923d27e72b745448ac317c22bd29f7d3ef1661495658583e724a94a0e9418ad0a7df48f458f8b0b15ba13742078a8927de2b0a9e3cae316222a3c57d93c715914fc65748aff156e4f1c53e53ef8586405c8af53ed9a8a197a9f5c869205d481e161834d22960e149034fc79f8e2cd29f4c2a10dfe360a9f3c1e10c914f9656f8a771a4e2b329ecd3d915b94f8e4b28bc127c34f6c56e53df96ce4f7657b8ac514e22a2a9edcb6515ea2b0c5388a88a7b30e1456153d78efe0234681917898570f041e1826f02de30aa886c47722194f56551861f15494cee99d8ae8a7a72bdc1a48aa8a7a3382c8ca53cf8692150a9e6c9c914ae2d7456c8af118422afa9e5c1870322046a9e4c841277f1e743d08c110d860d3457b5215a42a147a82fc0190036417c48e526ba4d64efc56253c1a7822da29e3c40f17c329c45f0915e81ff2c7407f937ea78b4dac9e1cad118923ab455b53c194e22b1a9dfc2c311cd4ef619089f4a777006c00e891c85db197417688ba8767025c04c871d07661f429dcc5371621494e929930ea76f4a443cf4c938262324c1564d4395de31c456b474d8e9a03dc28f406f8f1a01ba138c9351b761bfc6a182710e814ed60b881a0a767037c86e53b195364ebe2958a9ca30714d459045e189b211522eecf6322e63d042ee85e100c916468c18590802f44e40708b9d002e16429d6c56722714eae1f28b50a7531e449604e0796f22bec7038ae2a74f057c0b082e0a74b2c841f28b24a7472ccc1f28b369a27344c6774017a306005a90ccf8d24321faa9d0d3a1162501be0378f0a9043104441053a18a6e2c9a61bc637186e28f26c5c01d1b1513de6528cab09ee239a9cfc349063e0f029cecad3057a2a729cdcad7057a2a829ccc14d212d03b60768a94a10b1b3c842538f95ba452c57a50b9a1722b9a9c2cdfb15a14dfe56d8c7115e54de6943853718e22b9a037c06f20494dd61b78600a6b725f412889d38726274a9abc705082619625d3c3a9074e40f204ec6cd25fe2e9c04e5355888e2e9c98b534f809a08aa99fc0a101460f1a656c01919594cf62488658a67714d45775335948e14ac5254fe19fc22c7298fd33b14f93f8629a8b4c84e73f843dc827304fa088a98bc6cf06be1e7a96cc5bb0b7a2eac5e592758afa0d843d051b583e61c1c6a1510d88f618ca6b2c971100a259c63183611aca1e8228bcc63194a1b3488691a0887b010401f865c80df1e44037423b86ca08ea037c06f0cea48f496c8b5b0a2e10f49538967194a2e746abc67507be355c00b443d95122d945ad923d0f0e10f44b28c2f163e46d45b9443d8ee610f493a9310a36b1eec3db870719b2274450d8a5f12ce3294631844725fe2bd44e9cceb13a5145e5b2806f16b64b6491e8787254e259c4b28c2f16e6) (ReplayFast.packedGroup 6 0x14cc9418ae914fa2adc18b93c2a8d72b5c5778abd14e22a0aa30cae315f62a3c5388ac89c331e5420285b1047e1e1c93f92d3001e3704a2f8a77156244dc73f423f847e3864a3753e18ece1d7414482b4a6970aec1ae839106223fb46318cab11ce51843d04d059a0a26223dfc6f30c851366a3587950f7e4d2a241c45908ae120c26c47bfa8d61e5420285b10f7e262c6a4879127c14f7e9ef8ade9a5b4a0c58d8c491a594d8e5788abf14e22a129a5c787239138b617a8f1b26c51efe9a58e2d26ca1efaa3bd40f163951d62998b0ca8e714cc58354718a662a62a35c23f0f0e1f9ca3780fd065a51ac290844d0f0151be514946b047d386607e832d0efa3864a355465a8ca302aa36cacf1bfe29daa35c5dd01fa0cb4a10926ca8cb0194639545f801e2b32a25d44b163d1a063408b67150e1a6c584544d86220c5c5394d0b8622342a9e3d2bd278d512e2998b0aa88b14cc55a54319aee4982a16c3a70752018c184542b80ca0c22a08c045008e0c2211fc795047d35366a687b89e433c843d053f1858e1fca9e3d3010f7d105e20b8b1c9c6f1b9471b53a580da078449053a3865e4e4687f910705c2078406e8072a52b192401a8644a4cb0e3415083c6a4af2c4c7288aca8823104494a51618d562192839c2bb0622495c3595025857622f27abca7d063a2adc62482bb21c100ce36484c30af61cfc71c803280631bec7ab86c70d8a0aa418e86770c3e377c66b8d450c6e00c44b5935703de0f341f588bf118a206c3f5805f072a0b041ad91c49eaf3d5c6ad4c858a4e2c7a359c2bb07220c44a1845d1865a3eb22e7d3a3165917363598ac8882f4e945934413a866105c20985cd0656393c8b090728b9b173420285cf0f22513457a45cd8fc21aac02b4413a822105c3c384050b9e16c42098b3915d62cb47b293a313161f846a48cb314fe29c455c441388261e4491e4413a04a137420285cf0b6217c42e685d10732262c4c688bd1b7614a416582c9190a27745138afb16c22de49ac8d470cee104c20887ef151e237c1548e3324ab1d1c36284c6990b0e644c48c63190a157e2af8af0990b0d349d445d1880a173c78545cda04a10142e785cd0ba216c43f08cb309ba495426e8ec515663a4c5648d550a521b046428ab4a4ab2bf456582c311ce22245388a90a04b1e1c20285d10b9a517c2e78b2715d216c459293a51aaa1f843608c8519664fc211fc23f17053b161618ec4847f3b3c3c68787080a16c48399445047e2cda7e5c7870fcd3d767ae8b54925f4f1c59b44e18cee24bc7194219a04a519427094330f0e08627cdcf9b16c508663b585cf0b9a17442f885b10a8a08647e589cd14b6029c5b68af316d609b49c38d3f1aaa1eec2bf85811312318c44c8f9524f2205c43882389f9715142d885f10b9e08647e591618f224baa7e5c61f0b62173c2e685d11f9603c45c08b631ca245827e5c61f059e1f84358878124aa3f2c93286c10daa2dcc6aa8af4a4cb1f8435884d3190a1d9c322801b04be078a7e5c30f0c3e1dac5b08af114ae27247e589ed1a92495e2f490e0a4ab47ec5b18b750daa3212270d02528ca173c2d884e1163a2cbc56d8b6d09ba3b544c48f6515e5138681294650b9e17342e885b109c22b4c932917915ca2b443c3925515c60b3c9c88adf24ae1bec35787b7131622f482c8cdaa7232b3457182cf0fc2321435886c10f022ed44be88bd065a336a270c787204a51942e785cd0ba216c415e85f10a8a08649c88a4b167226f45038aeb166e34fc1c583490afe16047b2898b1312220445e8c631132138c27084f51f2a0ce416d881303561fca9c8c4dd057a0b3ca1683531176239c4bb887d131214a49db93910d8251ac642942b16f62bf43618b631ca21abca258aca990b1f8435884d3190951ae5738f651625086615e8ae9148e26e45938b25069234fc1c58d551eca11ec4c48c6311320862a32d4651d9d51a63b28e099c121d7aa33c9891ec951963c69463859e003aa2fc019003a517aa15d42b0731518627a82d69247006400e801b1245517e00d89609ddf0c4451e82d703963bbaa2ec529156950b657d8b37285a2e02a2dc48709b108fe3cc823f167234fc5755025880a4092a2cc38925b9515e36381d317f1402e845900aa843007ca1054558be204228e5c4df239539ce39a8e729f4b127c7d2404f9bda013a7a3c0a51e8d17a601f85e8a8a71a4c7bf4e1d8146387271acded1c69261e18889868bc3010c2f052458ed649122a0c7b30a8125d66f68974a7d319dc9f442718cee09c2662c0a31989278e00e89e2a447393c91154518cf2354a006c2cf001907de31381f6a0bf007482f51b58cfa46d28b8c2bd22e1408e1999022828316540a045dd86521772739c64d1ce54d8615e93609d0f17547b149cf8412273a5ccc3331d0d0f661678b9884b70f6412d406184d20182a27c2bd0af240b46cc54278142028c1e441f78dfe07dc32d519b8dfa2eaa8b1c0b1103939de81689c6880b1e1c2024ddd8ece39dc26a4d4196b62c2c6a08a88880b091c8cd8ddd0a3a1e3420487770efa147c3f0830f01ce1014195879123924c048b18adb159a2b7c5588a77072207d43418e24880b091c6ee87770fc210126eed427065e091c3bb8ddd0f1a1f9a6eec2470eee1f5493f919b0a3e039c7b192d31b82003c9cb8acd1bba)) (q (ReplayFast.packedGroup 6 0x1e4c5a05181a3023a92acdcf0d22ff45fc33751f79826401407d91f698cf319c3b95599949e1e3453755978a0a141c1fe85aaab2b2b0456586fb0b6a1edaa6dd4db0b51564e8cf8591173a44e424485aaa2a73cfc8a94a318d8628c2397cf0d084640c4350872f0376078aac8c4d500e20ad2ac7cae52b1b1e4c5ba558b9cfe56263c992baab0f30bc67e48c998c62322ac2c5b51a7d560e4bb8c2f1cfd56065c085b5168d55fe6178d66aafb1e545a045ed8bda2bf2abdc0b71d9155e63c98b4eaa73352462a512d956644b45644e3d9c7a54e458a53658df2555a7f4cfe917324d92abbcb1107ce2d82abac571163d55ce55d839115d938f6a9c8e3caae32bec2b88ae8aadf2e647564befa95a2fbaab6c099056955ae1978f06aad31a9466f55678baa184aab2c32d28573d8c7a080fd174a12c41db942aaac72e049ac87b6aac3140c2228ba4881b07d420686fd0cbd557e87f83f7173946a63ce87a108de05148d454b599fa0e44a5a898aaabb2af42da8abaaab72bf45578acb1afe2e02aacc8af185e22cc6a48e7f1ef638b2aabce2f26ca1ee2aaad2db15ee2aa46858ac4973f2e7c28f5553812e064c97b55518fb61dda37bc6c50ded553ea748072aa9b2b2c5b681f51fb1552e0f08072aa9306ec78b554783a21a3c3618f3eaa8b102c2068bacaa872d445a68d8f16ad550652e8b4716aa15a4592553f889a28a29a1ccab11ce1fb416e82c10fd60d6c407506786ba419a829d05316de17c4776878b0fcd414e67c905326861ebe80e80e10f5e004ca9ec3f70a1554ee6938d851c5d54e626f84dd1651173e2e78b38aa6f54cc1fd8a18aa6b05a428255339452467e071832f233e0472a98c4df16910c9673f8325138d447e1ae82a9223e0f0289ac35d072233bc12889831102352440282d5226a4382a97cd4904a154b63ef8f2c82e305cc0b882f4a7fb2c9c9fe8b62aa5707445ad5529a1922a22a93c78b15b954960f08644a587007496151bd8ace46f27ffc16f1ffd548e2958ba3165d44163649104aa433d1c6f4551f83be1912a8ec2a903e23ff41e34c5598aa0bcaa8dd29115291e8e5928ad1156e2c8453e834d22de39543d142f1870a0c441784f1d9e3a033aa8cc6e70ec151ae5798b091bfe2a1a8f3d46b1699402e84591e7201506fe0df820aaa2f07d4114551585862b72a89c131067d36868798da0a9eb03e4a7a551183520ce2a87c52b140d540634b869914f528b619b8b772a022d7219bca2d066e2a325d8cb1917622d2aa86cb1d15d22adc58d867926093d167a28aa4972b0c645ca534f85524d3aa85c6a1095d54263488b58aa0f0d244424ea39d462bc2a79d4f316121a5c5b355059fca1dcaa81c6f31b6d431e51990c7145d4d8e9b18ad8aa031a4c5455197951e1b0c5454cc996c2411c547406180c2465a5c6cb6119922daa1ecc3d9171a2aaa61ecc3d0ee50a0e14180aaa9ff07847da54fd99ca190aa7dc76d067553e634294f78d0e29eaa7ac329060d53ce33f8685161942961de90a4a9e3159c98754ef95ce0c7c54c54eda9ae2ab2a75c21f180153a60ee8644a9cf19e43428b06a9cb19fca72537b96ca2cc4585937b1511539634b8b08a9c72d84556895f151d53863488b5aa9bf2de43458b60a9bb2de45478d2715f5536e31d8034a55f32ac631930f255e2d82a6ccae7156a41b453d54d795c64b7457d54d58d221a4c53d54d386ba150aa68c41b08a54b1601a87870de13cce799897e848309049624a5595f62a3c5b08ae314aa2ab2a67caa5154619dc9ea8ba9154551e61ae9478a99b377c64154cb834e057c0b185049ecf187c15d915f03a23d9aa64c1ab016230aaa63c68f175145e66568e931dae45e2a62c52d159d164689c80e1065e16441978b9d006a1df2a61c2f5110e480a497c92f16d553067c48adaa3471a948d154bf884e12ba0f1cbf11ea2078c03883fe89572b3c56f869b14ed0f6e25583db095d52f656f8ead158952eea5c83b4a3471c5c8d154b9865e277a9d3d3a7034d52de94483c0a96b35246854c8d991a006a6bbcd770f6d52ce57d8391159152c625884b50cd152be3d086c324bd52b614482850cd50a3e145828f0cd552ae89b87b8a9532bf47a58a9097d712bc0328beb0cd51cc614a8730808f011c024866ea94f109428e54a595460aec55f54a38cde19a41498730a9430e446a644af8cde290433444ab895e12ac334549f8cd612cc337549d865e2fd2202c4a50c35086607f82190b961e54202549b8d06349aa4cc1070c29525e5b68b7b15fa2b2c5578a9106ba0aa40fa8986a92b2dac5c08afb15922ab45479359289a0aeca49c1f51a995246341806a9d870aec761548f83ea4f7637d8d4c91d723ac58393dd16b152363dd948b864a1e7aa44c5291539521e13087668827008c7a8421981fe1dc43ca82190825521635a8776a883510459245cf8b9e2cba2afc55f15e5520e0868614a9030dbc1e1547f8c8e099c321547d95d651ee2948ae68b9b2b2c2e68ac0a8f30aec1888f2081ff1e3407f546f96f61b0c5b14db3954a2abc5568db3154538664e88a1b14be2f3237ac9c91426295c5e644d9891a1bd211fc0fd065a50ac7a040ff8f2a10142d884d91c321e1c11f80fea7e707d453c40ff99be1ac49f98e7f131626246a48c6305fe51bc07f8b6aa8df39fc4c58d4928d6) (ReplayFast.packedGroup 6 0x2ae248dc5bf2b1522b65b8878b16fd228e39d83c88eff0ec400c45e195da428454043bb9a9222f430f9362812702641dd409186560b82047c0930122023c00c45618d863932241ccdf030e03f4a9f8522849344145e540a785b20b540a782571145026e18d81f51469023666c87050936197a024c76b057e0b043f9899d103e1c1c32d40478aae11bc3ce4043863e094201cc3411c620924117402583ea1ee46a6801d93161dac6f0401b857a31b200cc01d003600640318025065a5042012c0472586006400d801d00c6269c8f2891b1d26023401291fb2346470c3ea8c5719f2029c49186ab195a1dfc0fa840f123a331c0e8861f126224e465288670c6e10ec91040258032006c00e8063004a269c8f28e93008e4b0c0248043011a120c197877f195a026c6c5852d0b72248c358845707be0fec48e8c7d0ac2011c9618063003a006c00c88ad0072256c0be9121014d026e749806309060cbc3bf82bb195a0c3c04683910032006c00e8047258622b404d80390fc232d405390ad03ea0bcc6a482510f0a256a241c08d1d26007400d801912c2256c3c290ac808f006400d801d00c6269c8f284831246011c2f0852d1b162fd43ee91fb149a02344ae8e9312c3009400e801b003222b4021809b007229b408c80e1018e24f43bf495d803a006c00c9410927b0e4418882bb20cd1786023877b00c5011e023848312461cd4012801d003600644d391e50a5a362c2f0895b0b3242fc2818111243a47f22f0c04700c6006400d801d011a32b4197877f061e1cd448d804906ba1784053950b123a417c0e891528bc31dfc031808d06ba32b41548eed1d2607d48bc898707221e3c8fd40478906248c00e801b0032269c8f2852d1b16018c3eb91fb0eea006c00e8019008e029c04687dd149a41641978e930efe474c65644838e6a0094031801b003a006402480430bc224f43ba84570906438c1fd87d7008e278a49ec95d0e6a018c793801d0036006476e92770f1624f24aec78300c63b740538cad003a006c00c8f27123a47ec37d8eed26be02322f0c08d003a006c00c85e1282225722f0c06313be029c6568317055207d40128063003a006c00c804314da046c08c819902be03840d3877f17ea0aec8fd90e10722352445983c6804b018c00d801d003201240218a6d12c2473c8f285270a52362c49185e1004a284408d940703325194a5c808d1d260864a4e8cad055229448fd83170b7e0e4467e8f2f078d284600d8019003a010c024806312c2473c8f285271b1614a449185e1004a246c187832d065e0234749877f195a0aec1548a110d5e1aa448e80a703a207d430f822309ee2182508c0630036007400c8961239e47941968e93065e1dfc15d8cad011a0c3c02180490a4e362c29489231492566c10c80a714a207d489891fb0fae3c9a2f0c6b11fbd0c2e06f81a50229018e00d8019003a269c81e8da30036006400e8bed004a47949158a110a56258418580630efd0c2e00e801b003244e407085670b32141c52683fb1a022472031c0631d26023481e91e50036007400c852b12c228449158da317da009448d82bb0ee6259c631830b123a178485f8bb714991786063854329a64472031c08d207a479400d801d003214ac4b0922b1b46246c0318329195a1dfc3b9896718c632ac185891d03a24f5c3c9893c8617007400d80190bc22034526856719dd018e81e91e50036007400c852b12c2368c48d804314da018c08d81190616066407083830efe1dcc4b888050786480c88e4da38036007400c8049008629b4187808d063e1dfc290811923ca038497a4beda07a006c00e801917da25842958da297db40f400d801d003201245368bed0a42569a5f6d3bb207a007400d801917da269c5084bed8036007400c804900862fb4ad489a7245556a626984549b47269c8f24bed814e56a41ef891b0036007400c8049008629b42b385990a02368c52681190a4632b4187922b011a1ab448e877318ce259c1a3835d194a1dfc5f69046ab530f7c00e801b003244e43bf91cf24561ab448e8cad064207448238bdb12da56a28e7c01b239d4eee81e801b003a00640248a6d277614849154da38c0e368a9ddd03d0036007400c8049008629b422c84d30a42284248dc01b003a006402480430cea56ac053891b207a19e4342867f2775246ead580a70036007400c95ad004a1a0c48d55ad8036007400c95ad2b56029c48e867d123556b6ad689230036007400c80490cea010c22c84d31b16115cad58a6d07f6315c10c89610bd6149c29191e4ab5b56ac053801d00360064344891aab570064031801b003a012433a866eab531dcc33a801b003a00640248043174619e434293bba5864eec491845708b20fec26989610a6a362aad3c01b003a006402480432456284426986a708b1178685385e0a67316fc37d93388bc30fec02480430bc21ab422b45e187f6140c2d085e0ab4b0cb477687c9060d568e3c98b729f633ec45a355a18a0e12242825591964e15e45c04e039c062b8c1618ac8a8d351a4ac891f4808b03ec07b8c8d008938265f794ad0e363822acfc51b032612ba9d3d4b1095e064c2904bc9863a0aa40e8839119fa0aec6a7898b238a07b46ef8881117a0d641ad87ab05b218845e450d5865e467c070811921aa04720c3c32f1ac23d040c393a6ab3b)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac451486a50cea5724af68ef5224a13947738b3d16062a0454f8abb167e14541898f66abdb5544ae487db19f21dec77385b10a3e147408585050a0e168486f55eb9572139455d5283a5062c9aaf3d23d11cd3b9eae48eff2aa21a943c18ee7154a2bcc5438b6d0f1231f456d47f5872214348d78d0b0fea576e41d80ee9dcf1e0caf395eb1dce29e455981f5062655bc3c48acc9dcf1e0caf395eb1dce1e24aed8ab09dcf554463b86a50f063b9c3c495ac9dcf0aec1c88bd91dcd57ae5398a93152e29c4af4c7891529579e77595510cea1ac478a95e72bc7223449a8c6f1112329430f8a79156607d48af81d10626578c11355e7911232acaa886b11e2a579c53a89c30f122ac2af3d5510cea3b9caf2c88d126a31bc4448ca50c3e07d48af81d12442578e2189046abc32abc5b18ae515fa2a4400d8b6cabbf2cb45698a9d15d629fc00d8b2eabbb2c1c54c8acf14f62b9c00d8b08abb72acc5498a7518fa2b2aaecc4e51681575e54f84df1535575604b80950e65574e576838b15a957464db8a9c818b031404755cf95ca0af45575531aa622c9aae6cac315ea2d3c6b38b40ab972cbc2df8b3e9047208c59e43bb99b622041dd94c0ab931f6c65b48558d5210845d984b527ad1f1e76e84210fce1f1c29180fb10a9449e51d89f7010d21065788ad9268e21041a69126ab8f1e2c5444e378d5a38daae2ca772b871e4c54455c181e229daadfc5bf1ec9477670a91dd07714bee2cc92faa2ff45fc33450b1891e42c2adec78b154d56ee3e98f269f371a6c7cd54478046511aaa5c25f056911560258454a68303749a044d18fbe16749f087b109a2004a9a0c32905c11bbe3779524921332a49f045db888624222ecc5d90bb537fe34d8dfea1b7552c16f4f2b8daa3caa7cdcdff1b0a36ba2edc5db00313c5e25881930031395672a83c88e2b18ac3bb87151f361b545ea86e101be14148be87e68e2b1c544a3c78517011c5632281c315222b9457e831d199a159c28280df01ae251a141c77d0ef61ac43f3425b8eba1d7c267825b05061afa209d49f0cde3c5c96584128cc7008c00f93410cc61912389c7130e2a006200ad0db05b2005416e82c106b640e27f5c67d10263fac81c5343863a074433e861f194a32ac6ad863721b60b6423c83e30eda4d0a66ac32d1e8245cc66a8482ab731f7477655b79cae1e7299ec6770dfa4cf439f4249916625f47b78ceb0491024e04b8092a01f0b0c8078eac9cf71c8c73d4ec39d8633f2a9ac0df2a69553e154868f04453af619780e1023125ae21294b10a39251e281843f07fa2f54aa789468367187c1f183e9005e351426f8cc30df625ac45e843d0f6e06cc4c488e5069e154405c84971d792fee5868b11160e0f9458442d39bbe23b445e8bfb05a613faadac6fb0c1556ce2da8d74ab63057403955afa3be141421f80d981b2023a91fc3e5247e331aab1d56316d556b65b68afd15962a445388ae4ab574c4c17089e703b60dfaa01c32b222e02540c89402ab5328a40c355a78d4210b451495a7030e2af2ad3cd4905d255e48f3559f8e0e0e743dc558b8ada395c72655398f22442c35f4f5f8c4a3d7aa69c41b07de114a88cd11916f90a5e00c8205046e1c9414b4e91840a3a4433554118846501e28e85d327af1484acf851ca3bf45f48ef41858bae147c0c28614a777191432181e107fa01ca9d3c0e30b3614129b1d3a70a394d7e35194b1095d473e8e78b3ca5eb16d46f952c3960a16d4589527796c62d2c2da8b3ca45737b44e4521d8e4647f63928018a3f716fc59b51e5a79601928e7c68b1685122e245848d0a053a164b28c2f1d0a2dd236cc96712ca318c617879d234a2cda23ec70f00e21b643b0847d0f26473c35f51d395fa2b2c3c2879317022b9475288872add473e0568c0ca3472c9c2b88b48a2f31c6c38c801898d731ac29251318b7e2d1a746c41f1d194486631869317561fec5e5894b0d9a145c384879d223b11cc6f450ad96c21a3c5474e9396361a2c5904b9986523d024cec5030a0a0fdc071807289d73f7c2758af7173226744fe8a78933b37842758af7147e27ec4d88af50f0a1e4457d8d2b15d913ae4ce84ea949b07ac6a6499d8e6a2e645598a3f13f62bd43c5879315fa2b347f482c3133a2b9c5268e930c9a1c3cab781eb21522bc4348877314f225940f88c2f222633a24cecaf5133a2bac8568fa115e542b65598af50f262b34161878b1fd242865dd8a78a0bf1f6462585d5020e185a81ecaf30d0e29e207bcc190a3a147c07b80fb191a47fa7efca1115993de63ec85d50fa13a4e5cc889112e23a4c3b94ee5985e2f046d1cda31be53a4e34e8a78933b13ac4ce8de1a3e62bf24ceca110b7e1ecc2728b9915662b3473f8ec51316352464b956f0ee6194433a8af3133a1c3c57a4da39ef63c6a6c5c6ad22cd32b628f861b030a0062636c1bb04152fb607090be97334d145594a6da31244e2528c2c317820bec32a81f909d222ea526caf30d0a2bf4559877312ca30bc5e08a4d15ea1eec4db87930b622bac5668f791e3529367f48a118f262bd24f1c1cb0016005416a814f1dc9269e07d8c12933b2b3457e876b1cfe2e645599539131517962f285e30031261e01e803f1fb227ca4b0c7b705021eea4aec6a501e1256e43587ef025a2072491c4c50ada093a48ecacb0c16) (ReplayFast.packedGroup 6 0x3db2662c67d03ea218444489311312088c88991b5011a331283ec1f5062619f48684d89862e362282ac61f03ea0c5c3d0897d1306377c6a28805088e354466383c3078212740ce907c9a6354bc6985053aabe4062811c31705764ffa629d05505b92f1e2a9855102860f3c5e34483ac12120a1a1c34305bd298619680fd1732445c1d59239187e0a0a241d02316f629841968c5315522fd45a89053166603f4ad2848298a72a2c56f902316f629847288b5d065a1e345a1901b15ee03a45b3831d0036074427284df199a2ccc59085672ac21df2530c0e920462dec5308b51293a50ec3578c5294c303a49ef888918c6408c5bd878d1686406c57b8a6115bd408e80d8af715be0d340749243166649ac9ef91531a96408a935cadf01e22aa419780e919c249ac5a18017802e0862935d01b0f32394456f80f1155233849218b33065e2bdc2df8d3f0ace15c459080e12b56142c228919ea487406c56f80f115520cbc3d98af7069a1e640748cdf050617c48a980fd22e60c1c61f911704063854a3285232a7e4f2a8a9cadf15ee0e2c5458b6714c6287c56293df05860c5c0fa8d4d111235243828707113222cc19d8fff0785091e1238b429e332dec5b38ac525b649846a58bd89193143457b80e916ce200c3c48cf916ba2b7c3e987dd0c3e2dec5a892431eca26243d7905324d503a64648b332c1a28f45bc87dd16a214b42938b0d1642277c8a9832d158a03a45ae8f059b720fec3d68f0517e528f6a4f8b7b147a23245998b210a522c348a982cf1e323524354905925b64c1caaa85110f75454ea5c8aa8947b5834a4f87990fce28f4514915315520cbc8c8cd7b0c2244e28a9d49f16f62bdc4648b33059e454c25b8b5d0f2a1a845a190590b7e583a51ed49f16f6232459986a92972416425b92db14793c665908af712fa2aa41ae91291e322d0a384c08101061c2278cd49f16f61e5425b4a3da60e1e544db8b4281d32324a4f960d22a62de43ee924316a22bdc545831d03a22dec5998a1f13aa0aec8c88a3d06b61e1c5a18d671b3e52d44c586210c4603a444087eb1e320b6251ec1d1147a561c43e515395ee2a2c18e81d1293e2dec16784b711922ccc1ae8795168616fc8a9960f958a4c1c67e51538c56416433a91530f262892b06ceed293e2dec5318a1f13aa2b1457b9191181e2d743bd830f065e2a2c55482bb03a239c480d53ff83a239c29dfc6a90f0136261ae82bb1b112326aff949f161a582c67c8a2927522c8446487dd27fd4ea6197913921aa18446bd48c9ac16337c3508b7915162dec50a8ac516422bdc8c88317119215c45a1879515be0b0c1a68fed18c64ea2464ca8b15ee0c5c5bc960916ba2b7c46493beac172decb0484b699a3334416a56098f262dba738c25106ba39c2b03ccef1e8624f2acdc0230846566a6c3cd8719dd527e3c58b6e8f8f1aa476e8cbd28761f4c3e351ff8d52108465e8a4d8cde1be45264a15865a3d8c5d2949f142a47faa4fcba5084a3d8c0ca823ea3c72faca4f94b10606478ab02c6651ce947fe8ff851b1c55580e0ca8beaac030cb44ef55ff8d522152afec0e120c157ee8bc866cabf32a5c1c88aaea1af03ec86b485590aa32f2a3acc2f2aad51ce5bd8ac5296a2aa2a22c4230cd14b0e5858dff15113e0614882109ed337f47b49475288a51cc7c094710be214cc4ff89b514862c0c9618bc89ed33da459355f788062d44adc8ac4abeb1cd4af880f103ea29daaf8c6fb294100963268a9714e62abc8048391004957b615d82e90c9a31dc1c894951a9a0d7462481f5085615c454055e9872225dc4c18c2f100a33f464387b9078e43cc2e187031ff9578e15d95e1863a44d2ae4c2bb07224712ab7c31d176e0d74aa3897caaa3157c57d551b9c0e2daa7c2c571223d3d5e45890128cc32aa4a8d8a730cc22a8a78ac6cb06be41fa773c1030a4514563c28adc880757d428a95510d6228a435295c908061e24af691252bba100caa895c90d6228a4af691251dce1a943c485150f0e19d477a87832bc216fc7c247db950216fc54844039e2a100caa886b10cea57243ed8b1b15fe29f455b8ae90f0633e45938a9b2bca3d5a78ac4032aa21a9458e95ed1e2a100caa886a5163a1e1c3588a292b924494ae58ee6a01f0e6c8074f158f062db277fc385201d100e3c184028feb30bc68f4403aaa21ac478a87f50805350627683b48feb1f6c67c44038fb63bb428a87872aa21a9433a95c91dce3e1420187892bc216fcaef4403ab92554433a86a50f0e3e1477385150f3235044e68aa516b2285c5608af3150e2db496382bb07ce1e240e885c308060eeca608349113621f461b833b1782188409687f49a83554433a95c90f32350457889fb147e29e45598a9707ce07d418995e32ade05f26a0d5c91dfe554435285152b921e641f38d4114ea2a4c3c4801b0805350630f8515289a35045578a73072207d480795e89a835544a26861f07ce1a9435895c90f320aec3c4840306921e146a04f85967a2a0455d8b3f16922bb454f82bb03ea57da28ac7872aa21ac435286752b921f6c3b685150f0654c47b395ef2be257ccafa8f8509be2aec0fa8cf915da575cafbc3172bca4382afac7db1dd93e1628a8f84abe72cfc26f8b1cabe32c0c26f8afeabdf2cf426f8b1a9ecf2a0426f8a7c8a2b1f6c77687872aa2)) (q (ReplayFast.packedGroup 6 0x1de26c3cb4915962c9c57e857105760c446c34fd9985e56d2703d5812ac520063c98ad08c7b0a7ca1e86d50dba1e2c09f86c10d021e4c31e8b6b26b2381c6c294dc8c7b1b543c8878b10021e4c09f863d0d8255949778fd90b7e483654f80f115a93f664d9948b07331edc1cc9232853f1b743c5863d0daa0a7c3c992f2853f04fc3c8863d0daa1b0414f8aa9153e2a948048a73153644fc4bf8dbb29362a5a14fc8011ca20a7a455c79315a90a7e09f86d50d821a0414f8b21163a29f437d806b15d10a7e36a8681145204fc40086dd0f221e2c5ea86c10c763f642b8913f12fa25fc4bb8d451b7630bc45580f101d20a7c89ac79314ed0a7e37d829e91572c240d28d6127e90a7e174806b219e1d0414f8af30c9603c43ff87b703020e94455808700824e327eccb4315022cfc37d806b15d918ee3f38eec827f200436e87910f1618f45ea813f0daa1b04728863b164e2d245c0857116262abc74c8b810f3a260c402897f1b762dec5b68a910d0629bc51585f115fa4b9c1ae806b063a0aa488f84950dfe48341e4463b97aa18ec7d1c7930e293e16540948f167d200636e878b0d821b543c8863d10021a047c287931fd13e16a4a94971f0a3f4c5798a9714f22acc15d831329253e1607494971f0a2a4c53a8ac10df601aa7c2d44d1f0a00945524f85976a25ec1ae897701ce523461785b10f72147c921442f8d0203a421794951f462abc5a48a9115962bf459383131f093e8ea4a8fa31fb22aec5498a75156e31dc7c24fd99f4651347ec90090df60aec50b8a5b139a2a1c93691349fb33e8ca2687ff24da57b40124fa39fa62bb4ab887fe885f51d47ec94911f464b1cab986fb24d62ba453c8ab315ce55c489f81f5049e25f421793ec9fb33f64a48d4b317013f66a3a8fa31fb24b1aa3ad5f915253f6637d957324d62ba44fd89b114f22acca8d9571227e1a0c1d082bb03ea0c4c6ba8cb9049e25f43138625006e23b46a487ef09fe02bc7ec526b8df60e44a488a749f4728ac4f08a6f16da2abc5a48a9115962bf4a988b270ae21a0c15d9479071e01ac1c68cb901961bf47d148018daa1b7431e878b17aa1b043c888010f2649aca02480187f63c9c40087e6a4d7472491f89b31fd24c543cf926b244a25dc37d9474aa372bb426f8ae8a93f0aa4a4f54d19306031c402922303320f22a4fce391a2951ce4be8cd71a69519668b8d2715cd50f63579166a853037c08a463d8f1618f2a10c59b2b5d1e8e3d18ae89f772ae459b8b2f15a629fc7dd8aeaa813536456753ffa3ce0bfe17f852d18e94f760ef81c0a60f16fc55c839115d54b9e3418de9049e3f4c57e4a518d0637a231ec7930c7a2f5436e86d5274e1f9c3bb863b8c76286231ec6dd0f221b543608a510c7a1df2528c30f06563fa48e4923f24d649b4528857116862a0434192e694a3312452852e796862a0456a8aed0df654ea936d225163949ae3ce87ff12fa260c7e98d49100a4f7c37d943d15b5490e37d95caa47f2daca308d4b2a35454e0078ab09e331e3478c90bb8fce3b7278cc78d21b12f3e248865e94a32b445908b2725062adc58e82c327b91c5638a8aae89e70fc4a6844838ed21e74279863281d33c44a4f80e8848f03f41968a292842061c93640e996f603a4123821916862c845bc857115ee2dbc2418d3f0f262b7a241c0e909062c341238b2104322d0c5bc857115ee2f3c5628b6f16ce2dec2948b3314c6287c4ea85b10b82170c28f80e70f262b7c7b08a510e0e207a528cc711ec229444bb4bcf89062c341238b210a522ccc5e78aa915ee2de465987e71d5203a42418b0d048e2c8410c8b4316f614a45998b990ae234fc56f83a9047e39a62e98f62979f2bdc5bd80e9048e08645a18b2116f215c426f848316ce298c50f89d519de25f46a48c5f20e62b141968bcf07060c1c7a080e7166616fc9734bcf93aa298c5bc8a1f15ee2dec1238b2101d208645a184df16ce15c4677897d1a9241cc5628977185e44cc3dd8ea91665091e1238ac501d22d9c8a98aa915ee2f3c5a1878d25b62dec1888a63143e27547348b791a6207d45454e69a1762f3e5e7949f16f52f3e5e79153048e120c0748af7158a1ecc5548311057639a459985bf1e322a2a734cac507221ecc55483110576298c50f89d5173e3fb40738c6328e6581c2d885b516f214745a88ce5094a1f747344bcfa0362f3c8a98aa9048e2b14545831301d20aec91f8af706ba0b5c43e8bc10f1e4f7a91fca1f048e2b148a98aa913aa298c5bd893d15ed454e2418247205144968cf8072a05303841978a29233e2e745fa912507fa4064a1482e297eb4ea467c4247848e2fd45ce8aa897eb091c5fa8b3314323bb49028f63090640a45148d6097eb454c196848317ea2c32123c32d09062c34074886316662fd4196877d048e18fc63d960aa2a72dec078960915bd31ee0709312848f03a4241886316660ba458682470a5a57da123c48301d20cb44318b33161a091c5facbf52811091e5ae80e90906218c59983df161a2d9c5bd8247253a4c0463d4247890603a4196877d15ee2dec5bc8b5d10c62ccc3c9824690c703f45cf424790c616c42df824690c72c345b3840f0cf62b7c1c5915309ca26dc4c58c5f1a8a1464431923ea0c7418c4c55205a40a3d8a8a9c791168543462b695b29edb0aec30f83130cfa) (ReplayFast.packedGroup 6 0x2b3456d87d715ca1bec53b86831d7a2a5403586c905523c5418e89b315ba18f42f889ad14762b3c15b8ad3081e218c79e929515aa13942df95b51aee262c4c8857718be20145e58519079221249da4f3d8c7e4162431c2b715a62b3c53b8acd1d7a2a5418e8bcd19161f7457189b308762b7431e8adb17a22b7c3eb8ae50df61a0c2d4864915aa070cada898b1102351479c8cf0856f322c5e6878110c6481211ac23504d6070414282b69d7b10ec5e68c8b0fae2b943c08bd115be2b6c4018ce1159e28a4a6d8ad51d7a4ea45694ebd881e13942df95b51316317c75e80e70a31322e776878097a31aac6034bcd959a2f4456b8bcd191628a4ac94c8b8f0210ec201878719161e0c5724bd1959a2f34514878114ee2a5418e8bd115be0aa479e8feb0f1a2b54931932b8f062b8a931cacd15ae26cc6148983100a0f24918c1991ac13fae5668bd10f0210ec572946d0c753cf65e6932a97a310ec35590590f012f363c08e5108752f1ea2d86ea8f031e0421d880320511e0656d8a7715621e0456f8a952a4e2b94566889d8df63faa3c0c43b0d56315c21d878107f656923c0c78120522a523c0c40315c62b6c53b8ab103ea2b9455889ad147627dc5668fe91a61144e2b3889c8a1f2e7c283443baa4e2b6c56c8a770cfa1e045e38ab127ee2b4c30f850f1316144c567840f22be24c449c9029194a219c54a92cd20fa10ec31b45139d862f3456b87e10f022f1c9fb8ad315ca3fa473f89b72461143e56d8ab103ea19f46a28cc70a1e144a5e6cbc715624fdc5698ad915b62b942dc8a770cfa07d45e68d45198e144e2899262979b2b949fb8f3d178f29dc9fb8ad315ca3b0c56d8eed0fc22b5c2dc8403159a2b8c56c867d26aa2f3456a8bc706560a0ca624bcd9d862b6c3c08ae527ee2b4c77687e115ae100c5718591159a2b649aa867d135a28ec4fb8a95259a26cc7bf831d0d9a2f344408fbf17a20b725e6c5b912fa262c7328eb91c4e25845e653f98f222b529fbcec308062b6ca198ad527ee4fe4a0ac7e11dd94fe653b8ae315ae2b942da8acd15b219f49aa8cd5178f2b8c56b856d159a2b6451d89f7152a4b344d989c71efe0c74668897d12ee1b343b682c1057e22047df88b9178e0b729fbcad915b629dc33e8ab128662b547618adb15ca2b640fa93f70b6216d428e851f15ae102407387e1198e1dec49c830f11223fa417c53f795b62ac40fa8ae515b2498c07385210812331c49a898d1cfd498e56d8ab103ea2b945668fe91cfe0c5c9f750158f0e2b52761cadb27f2232628a8ae28f03086480a8ae515a22b5426f8adb15b2187c566878111922b5c2da8ec314ee2a549318cdf0a662b7c3588ace91932b3456d861f135a28ec4fb8a7724c62b7c20187e115c633e43598a948f031e0480a8adb15620cb44648ae327f23bb47d687e1048d232656684032b72091c56b8cd5002a2a523c0d01515b62b445698529159e1e04558832d1f5a4fe457195b927ed1e0656d8ad915a2086456a901515ca14a456785bf159a137c30f82e91d862a54197878115c6100ca0a88c88f034fe429386b115ae1f843c050158f06405456c91c32b5540565689015159e14cc56b95b38d6a50ea80acacf15a22b6456d840315c61f543bd830f065e0cb453b8a951366336c80a54938b220862a36c787191656e456b4c8b95aa2b6c56f8a770d061bec645898d1b763944a364feb863a0aec1c89492802b2b7c2f882cf15b603fc56a878315ca322c4c5801515b229dc728831d1562336cafa4c8b8b6a0e6200acad1085a2b6c56f86770c3e18ac4d68a3b13ee377c66b8881026e29dc645831d0f5654ec31b8feb019a0052ad5cadb0c562b8ca9393f889ef072c27b87ec98bb175428e49078df631722c2c81b120e16129f2c49f04ea206a090cadf152a17c427693f719f20cbc66f94b91c9e19d456d821915b22b5430f84df0ad256ac3e98ae317520fa41f18ad515b2337c33a8a7719f22b7c2f889ad147627dcad587d315c630442b0958b12fa25fc4bb8ddf1b7622e4641844727ca154c0e386fd0dfe118446c805f002204843fd55ab95ca3354a0a55a5a2c22b72ac3d58723162b5aac3c5b523862b92ab2c5d701f6326a918cad50b6248c2aafc7072abd558e28b945117992efe363835903a63ce45df4e27872a389aab0c7032abf0e4c3dc5559863e55565d08c65176d54fe2b08adeaa770b0406582d889ef1da43b684f69b431a3c1548d0921e6368440d86f71bd154be5ea93baa987037c5f9864307fa0fd4a618072991f323c93c552d8f162dc2a8ec421280d53760c780c4a98753a406b54b38a0a10fc06b548f862e54725e3c02b178d3e967e28fa4a9170ba4aac4247942a091a698c3111a6150c63d99430a8af0aeca6153f58622572299ec61f2679138630f84e0a7db1a54af2511f863a447a9c6c7710a810bc615e82f0826f19dca2b40db8b3254b2047c0db011d04d609a808e826704cc0474101826e023a072c101011d034e069808e81af035c04740d581aa023a060c0c1011d008601080e4827b008409e401f803e04f2082c01f02094bbe1d88064a5cf2a042b88a7ca4d755c4576520f973203f48b983af241e147a921cba31d021dca919c63d0dba1b543608b7916fa2dac33f8afb24661dcc4b68dbb29ba1e2c9ac523386462a3a3bcc0df0b36))) (q (q (ReplayFast.packedGroup 6 0x37ee50d8a5f16ca2b74acf88249bd7539ca844dbd8f3231fc5448353057a36f45a0856d2a5633426dec2cf0be2510a6c8c7d5001d35ee00780149a1345e4a2280e4808b108c212804499b32d6c3678e18999f2d6c3678a5f2ac62d9263fca89061e4a7457a8323062e0c745b88ac3154e3eb45148b0b18fe2c7c645c0e11dda467c3f0906098ff4a7467c87e1030e4ba20c5cc7f0316007a63fc0c3031604f261dcb1f227e2d02613c4890801304666c870520b929165228304980b2a5400a8ae11562336c9c54bcd862a0aec88947458e0a309a397c391008515ae61889b68877170c1ca87ba88170d74894401d8fba3b7200ac015003a2ac4b008acf003a2ac421d8ad1002a2854990401d88762b4400a801d0d522b3c6fd8add0ad60ba4a938fe915ca17c428a8adf002a007453b8acd05520c5c21d8ad10d522b3c3508ad907ce19d42058a3b13ee4f245d48c1112fa25fc4bb89830ed636fc6a48dbb185e2014889914921c243cca47401d803a1d1400a95ff0e5e2b8c8718ad708762f323a2c72f15c6438c21d8ece8e5f145456f872f15b22b34ab78a768e5f0aec167840b159a26cc1888cd103861914360843b0816145416789b30f42260c402897f1b762b445669479019a0aec1888cd1002a2b7c4d68a3b13ee29dc0e695e3180a0aa488f8ae515ae34241c685271d3e2b4c3a287c7159d14562058015135a28ec4fb86a508062b8c566872f2ad62a5462b8ae50a2a578c53b472f802a1cbcab48a948e5f145456c8acd08062b8c2058d8914ed145600a86a520b22ac225fc72f1b9d12ae2d88bb2887710ec00a84ab065a3bb450a909b13be3c1c54a8ad9159e2b7c5698a77159a12fc3ee9248897f55bc57144ab94ee10ec54a840b1562336c18984ab159a12fc5718d8913662b6466881c3193912fe00a84ab159a3b7453b84030fba1f4c56f8ad715ca3fa4154851515b231fc34784bf0e0236f466745159e0a3b72255cacf002a29dc21d8a9515620c4c66d840b135a28ec4fb8acd18762b5c28a8ae31b1226ccaf18cd119de2b6457281c312fe1a8462b86451b762b7c2558dea98ff2ac41c88a7708062b7c154843b152a0c4c66d89ad147627dc56c92cd27ea0d643c38ad51ace16d44c689911a9e36ec40281f11b4130ee5668ab114ee10ec54a88c9180b102c00a89ad147627dc6c495e315b22b943eb8c0e8877005421d8781a97240a22fbd17d0a15161632293bb03c2077ca10443b802a069e19589df1dda038463d901d14520464132919f1af603e403981a70fba4a8a205c43b15a24eb4205456f9b2218e2205ca95081615bc566801518122b7c82c95b914ee1a84571956f15b115be205843b15a2159c4d68a3b13ee2ac42b787dd0fae2b8c5728acd0b0a2a547d3893c8b0b10ec9d68ad08adf005421d8ad11dba40a400a843b15a2102c3bb8a770ef60c3c6078ad90cea302456f8567152a336c96685050a06031c1ef82d911062f6c7d78add0d8615ae3c28ae2881715ac56f8ad708062b8c2b6840a8ad72b5c2fb8ae50ade16142bd8ae30ad640522b7c57d0ade405457147458d3637a22fbcad70f1a2b542b6932a8b0b2b343d9873515ae00543c08acf0d521ddc3f3801508762b444ef830f0f6652e41968a77152a336c5588fe9055230142c284bf0e02333c4c68dbb0e8e1d1434786c11b722b622c2c43b14ee0aa43cc89ad147627dc2c283c7078217dc1ac8bcb175607c46a74585916622bc6a48c2f21c2359c0f88584980b005468488b31a92438489581eb180a2b4a3c0cad708762b4400a842d145214b43c08ad3142a2fd45588cdb289a522a3c0c42d15ae1ecc21d8ad1002a17f42968ad314ee28a450a8bf505522ac47f4944d078d10ee28a8ae30ae2102e9fc8adc853f171463f406b884248ba00ac06b15a2086456a8781002904865ec876b1aa1005661d8a77159a102c21d8e5115621abc56d801528762b9444e801d99be2a5200ac015159a30ec53b82a9081610ec7288ab1062e1abc035821915aa2b5c2da85fb19be2b943c18ae3138e26cc72a4015881610ec7288ab1159a30ec39a8a77062e1abc0358ad1003a2b5c66f812119b6005457189b319a2070c56e829f0c890076205843b1ca22ac45668c3b14ee0c5c56d81f50d061abca1d8ae50df633f400e95f0987710ec205806b04322b545688adf0806561c57185711ca2470c57288030649102e035821915aa2b4420587818ae22322205cacf00d64e14205806b04322b545688c8b06561e047128347225230ec5714e258816322c1958acf00d62b4421d8d1903be445c07e93208f031e04a4e8ae48f0325dc617840b0f022b7c035821915aa2b6c37d95b50f722b4c1c18b9899171e0456f840b159a01ac10c8ad515b62a5428a8ae3136633bc4bb8983185e20147768a7714521f5c154831d15ca0f24ada81991ac22b4a3c0c43b0d561e046038ad6979b4c8c568440b88162b5c3c0c781159d102e5588acd14ee0c5c21d8adb17a22b7c2058a9519b657d4431d52715c9102e5668a7708762f4456f82a915620c5c56d81f5159e1a242f8806b04322b5456889ad147627dc67c949d0fba2b947f48ae30df657c4af48f151c4a0b1c1628ceb220a203c20587ea8f0301ac2998ad080d710ec56e863d00d60ade35786ea80d710ec3c08bcd17a22b7c64587dd15c6) (ReplayFast.packedGroup 6 0x156e89e87a0806b00d42168a250c622a9c67c90290fc2156a318c13300ae2d6c33d803515862bd491e891507be0f9c3188b1f1a5e141c4418a89018e31bc5ff843120f9245657a835d0266015c5ad867b006a2b0c91e9251186d22de48a8ba4806b00d4598842d047f3d8c19680fd174a28a408d84b1031208fa338c795002917762ee8aa6806b04cc02b923d081e19c45618c5516821e345ba92bd006a262c6a2915f151100d657a878d16ea015c10c86c10a7e1eec5a788b70b5200d43bb4c558ce22b0c099840f00ae48f451284e50a5a2d3c3f08a8922be24c447382bb149333e455349a7a57a26da45bca250faa1f8499b8b748ce328942969415169d14563c7801486170aec0e88f6d19890bae17588e684b3015c91e8133087a274466742418aee398a099c05716c9018e0c9830a80af018c5b88a2504821f845a7805716ea04cc57a8ac30d4a1df4544832f154e003c89b80151ace55f2120ca2500c632d45b84057944a018c5b886a50faa09045a7878f0a2a36f402b8aa68483289475e806382662b0c57a806316ea1e3c56e838515ea2894120806316ea1c5c3c78add02662b0c161831904b222cc6a48c97260a19d462a42598d82289457a8b4f0fb21e345a082590f1e2b7418c89d10cce4cfc8a08bcb109219c433a877312ce25946318bc1261e1e6c68d93b5078519c651287d90d821d7c14c8ea5053b1e3c56e4259863235941b08577260a1e8433a89830ebe20147f8406384822d3c57a813315860c6451286c1257a018c6b2930504b219d458584d30ce22cc42958b1f01061be43b0829921e622cc4578d49185e33f44db85111682342c8808aa681070d843dc842b1322053445b406382664af4031898b1322325c402825916160a7404146718ce2174c5d9429d810209044e88af502662b0c18c933f0cce45045e5884903420f1c14e8a8884b32bd40998ac329c24c12041ca2504b205b48bc808300f62bd409992bd15860c640318991100a4cfc4c58c97260a19d44c488e51a9209045a786c109a61d8414c83c71d4a0f040ba8fff02e22b743cd876d0aa655f212cc9d115ea04cc95e8ac30632018c4c88805267e199c8a08bcb10ea21244c58c970482289439a81a1078e0964156467189a610845d985d722f219c400c406382664af43338c8700c601d403b8cd880c704cc95e87b90df22bd45618cfd190e09045a783190cce28940318cd91c4e170c1b7817f16622d04a2b9005154e2c2c29b9101163d018e09992bd0f721be457a8ac319fa16c41208b4f13a22894136807d04fe34c4553806316164014598852b136e2c7c38cd1011681018e1208b4f0ee21c642988063294e2cc2120ca250a5e14e41208b311616269c8bc47198a622cc422cc5d714b1096673c8b5a84832894297853916624014585413384822cc4099845904b1199e3668b5a88b328940998241166214b46048b4e848309040998a2508b2199c5ba8f79169e1c64420c53916e11c663ea8fcd0fa1199e5d2842308b21c640818a891c56199c0998a1502060c1c1878b7117c6259c6318b99154e2bd41ae854115ba0404062879501ae2d048948b1e8e33116438c8ba48ccf11645d286670e33273c07e830c8ccf285422c810315120c1c187813316e22f8c4b28c2f0f7616c451c4459974a109422c8019032a28e222cc383048209b410483af074e2dd43358a2508b21a945b844598f3231fc5448af502662f8c4b3896512e235946318c2f100a4c3c643879b08f6520466c4303860619ca20fc5d30bae006217ec0e50a41090617e8a2522f20904598841f169e175c77342fd944a1c5c5ba82fd16e245e41208b3102061be4099866706120c3418783830f72262c64b94e10ee5107e17e8b710a7204ca17eca2522f2090459881031b9a2a9c62d8b4f1b7a00541d4830d0cce1482120c2fd144a09046e68aa70e2e2dd437c8b4f1b7a347400a898918c62fdc2b6957c85fb2894604824084b314c45b8424196e214c4099ca25161604cc38c8e8c82672c2c20f8a250d4e04cc20d8669095e1c5c1208dcd1e0a003c00a83a9065a0c1a120ce5516622dc42978b4f144a1a9c72a8b3109a6534c95241339616096451286a71a4204cc06a832913cd04ce512841f05fa1a9c6908e5516621e6463f8a890d822924183830d065a08241bd8b7100324b3c26981a308a611640898ecf12ce14ac73c8b1f07ee03140c781330c36185403987d90ace09045ba829910813b3e3cc92af0ace537430a4a49944a1a9c7f58a49076249a2524d17900ca19b217ec2fd285a0c1a17ec6a71a420bf4186820900320404062811301ae292217ec2fd075257ea12ccb0b083e2a2451286a70d823b3c2698f0516e23cf41948aa71fd638ac18682090cce00643b082b504b2098480a81010689405657a835d16b6221456e4feb944a3c145b884d30d4e1b047f5917920ae00627f5caf5154e0d743cc8c7f1512068c0ca86150ace319c3498b5a9e7b1e645128ecf1e0a2dc4269841f18fe2a2435386c1060e0c24333820700ca4bbc3b0960303460ea45ba82990c2a045c2b380d5108226cc3498c669e0b1f8419693be9d9f39545989601169e14bc5b84ebd98122dc220fca250d4e3af420f841b01f2323407a4ebd81f2289435391790cd139565128d098d4e10846908c1302063422712c31f15e9)) (q (ReplayFast.packedGroup 6 0x30063eb85dd287630042ea8c5d0e561ca4625921b003131763eb85dd287656cc600c5d50e3e1c743a78cac8bbb52742ee492f8d86452a479cb3f163a336457945dd9b0a1e3c00a8d2f1bf617745528b0915e61e0c5b5878b026648f46738a8690f71e2c91e45dd9a5e187c6fd8deb0f1e00542ee8a9315322a5c5398be10812103c62e8a9c8bbb34bc6fd87d70ef60c3ca1d8deb1b9a36143c780150f1a1ad4201887b0bba3de4625878b0706039c57a95e71112518401a88f31ef921ee3c687d70f1e0054497877b061e137c272887b0baa3de4625851d07660e0c0858ce50a0e4f0c7b38ab715d24fb457f492f96062aec5408aed27da29c243dcb0118ea2bac55c93ed14fd177630f86b5080624bc33a80152bbe22f443d88e71176577444d8bdb18de24d4444887d081e405c67b8d11218e10f42f08c0113ea28742ee81cb03a629e41c2912b25ba04a47748bcb07c23b2c1ea4dfb8f061e2ca1d86b10fae1dec18786751b0a1e3c00a8d2f247a4a745448aa703a218d44968c4318022dca00dd29d247a006a6f5c7d71dd9006e55395d900362d9445d892512ee18d46ad92df176e29e200dcaf71516006c5b34dcd8f161e3ca0c80149b7b1e2c5614d85ab8e1e0c60495bd1a5e1e2c0748b732ade2bd2697c78b16b534769658646995332a426b4cd98ae231c2667c413199e026404a8205297e542c1eb8f50999f39f42094c8f83d6373a63fc1f51dfd31563c98aa694732a8c55486c314724eda5ffca9f00d614dc54c4a3992fa325c5518aa914e61a3c51c92e3155528e64c18805155229cc51c8a9322de2a5a51cc7b3142a36ca330c7b3001d06de25b80150f664bcc9e886c3001e4edc2f88015096e4f440788a9d14e61a3c51989ef12ee260c6178897100a432c51289b30cc20e2c1548e270e020f1440d8bab1ffe211c435833b067a068402c81b6944b03c454b49e9991e36624cbcd27122b36143054513994a318c31985130f3918c63188ac291070cbc53a8f7f13f118c61968fad1452322c5538af5006a2d6c196877d0cea3dfc5444259960e29ec5738f7f153100d651280351616015c5b8863104b22dd45ad8a5f14362bd44e8839111062a9c8118a889107015c5b88035161628943588cde9083337c55346318d624164561425980ae2dc401a8b0b2386289202bc79900ae18c44b38c6304b22dd43c68b4111062c7c2b8884091071e6402b8af50c6225c4402896718c631fc12c8b75006a2c2c51286c111062d3c26987d9132e2a9c1ae8cef0ace184c30e85d903321c7c48a83c8932f4eb4070879904b22dd45128883169e1f6401a8b0b09a6015c318896d126a31bc7f28c7f151204cc91e86c118ce0d1c17288b703862b0c6a881f50df2088c48ac2990ec5220e3cc80570c62259c631825916ea1e345a0856d10831e3c98747198bca3fcc90a4667a6da43ea12ccaf50ee204cc02b923d0e32259c4b6896518c624d461786670cea01bc6088b410876265c12c4667806a2c2c5128667169e134c38c8971100a2594617896d126a259c57a813300ae48f4360879918fe3f944208c1104b20e541b787b9078e1be44ed48418e32259c6318af506c21e842bb8b4110820e2c96848418e322bd43cc8c7f1ac9199e0998af50e322594617955f12ce318c333916d0e8a49d466c4745872a397238cc0570f3218c663f95048943175c51c4387a2fa44e201acaf500ae10b401a8b711bd6128429b8b1f070e1dcc982888315850e1e01a8b710a6e2c7c29c8b4f070e2dd457a89d112ca325c3188c2f00ea01ec1ca80430f762a9c2e187188c6304cc57a803516e20e1c5ba8965185e557c21680571bd648f44b689350e8a10f44b38c63094214343338cd900a20d843d085770afa2d045a788250b963d8c95d4387806a2dc474d8631169e0e1c2168057006a2dc46f58af51d0e2b0c982878f12ce2b7416195e68c6300d44204387870e12822eec65d04fe19622a5c3952901128601a8e9b16e10e1e51285dd0ace0e1c2508b750f1a2d0426f856d163e2d3c82f850489432bd401a8b71085a015c6f58ac3260a25c44028965178230bc4b6893506321db4099923d0cce4af43a2911321d235948a08e18870f17741c38b1f09be15e44f48b40870f17743cd85670a1a1db42168057006a2dc46f58af50cce2894441877312ce259444c863115ba24545ba878d168215dc2a3856d0a9615345a7833b0baa1f641c18387071214743098f7919b2102425c86f90941245656e8af5006a2dc421680571bd61dcc4b88805284e48f4099896d126a10f44b28c2f12ce318c4e887451e264d441c58e8b290237ea318c42d00ae00d45b88deb11061dcc4b28c2f12da24d42ee8133247a1e3c5ba87452afa2bd433385770a8e25843dd839519b117762168057006a2dc46f58af50c622b0c2ee8b4109be2c7c4418c67068e0d7455388b786524062441c03516e210b457a8057063e2a9c7b188b7173917762168057006a2dc46f58af51106319c18f85dc91072bd41ae85dc8c631db42168057006a2dc46f58af5026648f44e893050632259c4b6896518ce24d46178bc106c210f43188b410f1a2dd46089113199d18c657a803516e210b402b8deb0632319c3b684df163e2bd41ae8aa7068e00d45b8842d00ae37ac982896d18de0c6409980e105ca2a240e190a51775) (ReplayFast.packedGroup 6 0x18369f78d66804b2a9453987b315521a0c012460795121a0c1548b0b2586345437e86ff0d921b2c70c4465ab464bca206c3e52ade2a1a1bfcb8115fa2d8c2068b7a823306145bd4089821a33e41978cdf011244e45ce80e10c2218142cb9223134502260868cdf0cea33e43ee832f01d2006c08c862b2ad6500451482190c1a005438e8fe9239248fc303863d125602240ef81e10c7e4db4039846507ba10241bf86f90df63f4435f8a8715820d34116938886ff48fcaab898b131226446a28c63100a23cc32f8c4906fe0d349f9912c86ff10ac89492e724d645bc55d408981d2043467c87dd023255aca0082191452183400a801b0e3a3fa48e4923f0c0e18f4044834706fe07847da825d251e1afc37c842b25ce49ac9368ed718011c7619780fd18e645cc94591e48c1b55ac67c832f01d2006c30680fd125518363c9860788be2dd228dd5751681117e56192bd2602496c4c58d491a8a2bd45b2943f151104660868cf90fba006c08c879316e62dd422f8a15021a337c08c8675065e03a410a8e430f2a146c2b8959c8a371b0c3ca879d12fa377c47686070a361f02303cae72a360f9c2d2cfd51a1a13fa28dc79d0be21e4c5448b4114be286c15483172bd1117e086834b8d6a337a10ac79316b504660868cdf0d6a00540868cf90fba03a400d8a15023206165c08afd16c62b2c7478a908233043466f8a29142a33e43ee80150cea0cbc074818515e22b9c53c8ab315f62ba436183e70696377c4768d49042a18cc78d876902310d2e57d897d0f3a41bc935421595d20f9c6ef88ed1a923f5431982150ed20bec08cc0e7194e04649358d3c830b006c50a8fe914521f7400a867501d214342f8818506962afc55a8a75225a28dc4f98ac9156e0aa449786c307ce360c4be897713061c043818ddf112e201431983c50ed63ffc19d434b862e2a1453d89a1145e27ac5478a7d232e24bc90383e71aaa36744be817b0e021c0c6ef8bab104a46fc3194185942a00543ee80e9003606149448b61157e3a941a588b2830b06141548a8f14ea24bc4be834b9a92117a0c2cfe90a1a17c40c2834d225a0d2c5138a6b08be3524459898b078e321c865836f1ff9117e78d80e7125506161e088b3116222bc6a48c63113230bc4978a2714d62b241618f1b1c62444c22f8bb8821b04340c284d98f121e1496b445f990e55ea0c2c01b1dc5043608680210d6a2854074801b030a00547f492f308be2bf45b18aaf14622a4222fc0f11471061608680210d6a285433a80e92b46117c26c8a11289a1e4c94e818489b32afc5598a7515261b0c7bf445f80360084ad180e915fa2d8c557840daade2a420c2c2b9154d0436010801b21c61df482c810d2b46006c01090e30efa41640868185081a249c187958d08be220c559445f98aa061450882b985760ae2206c30f16c627b45518af116c2529415cc391206a2ed20c2c7932539043618780e9002a336c7f492f3136604349db86c3283504364be898318c622044028a1d1fda52a2010c0e900421ddc82c840d280e50442128ca9021a0ae4302917d0a3e03ec0c2936c85731df4a089407084a141426c80df01ae175c8ef818580320774748410d80421df40749059081a5044a038425195204343bb90e31452006c0f18bf1133e07740dd82b91b9e117c0c28beb052e1e5c26c860d0a3604548518e1102ca0d1226cd4830a3d117e5f881dd0b4a322428f8a590c86317414b84d8821b172c653810d0216185486e9229191251fa206c77d061e438c00d8681081a121a010ca2901d200843ee8775125603f422f4025952e2a94549944d0049117e00d86a1080a10363c9840c885f5244a4a440d96ea2a9c5618a8916ca227457a4405802a472497980f125223ca2010c6a10cea28a400d877b1dda0c3c2028ca70a3e316c29085b10ba633942148023081a00840d281110c0e04f4283842f0c921e9c4cf82650f62121c3c9834516ea4f1c5538ac30706262c15d8a8916ca35245ec442f8d822fcc21740219dda1a8433a801b022a18742b381670042166424386a108bd121e38e801488bf1e4c5b98b751a0a4f1a206c4d7090e01c43d344058ef6043420685b1080910363bd830f1dda1a8433a801b08be006c07486750d423bb4073877b0f7a1e2418785f10f820aec3e58b8115fa2db45158a6f16262a44aa6835d292e0aa4444888d1a920e3c1c68cab126a22ccaad840d0792206c0a48ffa8f9749844c58d4905ee0bd41c893f3258d1f063c98ac28f7b006c3bd830f002a3fa438e878516ea4c043e0898b132235244028f1b21ca2a4a38ed1c901e2117e55280251525006e3eb801b17a250ec3bd86af08be312c086871c88bf50dc00d87d71dda303c3c58bd101d233e4a1d86af0cea1e345a08a8916ca2a9c3c7845e8e9f15dc409445f958607d415d8b0b081e2bd44e88a5f143600549ec834914e22f84444888d0c4a189c6558899126a213c74e83390f7a10344ad812b08bd1c762ea84058a3a10148c645dd8dfe466a00dc5dd0fae1f2ca1d801b0e3e1c743a78cad9bca006200dccad003656ca656c7d70bba1f2c00d87170e561ca48c681a30031300655d8571156d006e6008d2f0fae1e343c5878f0f0650ec64f8edd002a19d4a4e8b312832006a62ec295266530062ea851f180250ec3eb877b0baa1474224810d0c35)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf457e837f155e0d74548831d030a0aa4238813f046a070c0dd87932b9e472438a91c50eea3742238cb630d423e8a11acb750f26061408c8b630e6a2dd43c2837f06f608d41c4d39523bd0dfe0c2833d16ea04645b187850712077c322877523aa0b7c0708023208a1e4c9514185867a04645b1837f07120614a9b858523be1dd40f082e10c920fd4047438996ea04645b1956b027d0dfe5488afd05522dd408c8b630f0a2e040918b130d362abc1ae837f0d8204fc5ea86e10d4250840f18f511c760f5c725437f96ea04645b18785067a2a4457e82a9155e0c741bf879317022bf4557835d2b9e0e2432292950eea2d242388cef29a23c82238c5670ae22c9c1fa80d70a090e260e1863f238a41647f4437f8e6a048c08c8b6316ea1e145c0833d15fa2abc1ae8a91063a0aa4589869b1ea22274324877503861e4c00a95cf090e2f7c8e288610706088c0f58304867b3bb4091811916c606146078b6d16ea2a4456581f520522abc1898afd0552474a0c2c1230309087e04492e482332dd44a381230232061697287350246022208cd58d002a048c39a87990c560dfc08c8aaf19c2069c35a41238be22a4453789e1145610b40c28b6d18b62d8c10f87dd0fc22e0457e8b7b16ea1e4c15486c30cfa187c00a834d229643249f4897d12fe25dc37e8ddf1b76225c64184470c661d240e38471098e237446f886910362f2c117838902460cf210fcca9155e1ddc3588b750f0a32cc0c2821e9953316c3bb86b11951316e3578777030a1f743f08b751ca2087e3c991c8830b087c0c28c090d52438c1bf418598122dec35490e316ea2abc670818519cd087e10f8c5a99cf1e4c00a421f9ca21aa48718b8115fa0d74783830f152230245bd82a91596563415d80151fd2460410f91c499532dd43c2837e994f0e2c6d780f1132229cc4028f4a991f16fc6bb4915922a1d1a644c01501e20092642c79308bd1236038848d27c131f604c80950bdd31265e886af18ae2bf46248c5b90062aba624c6af18ae2d5c201831106ba2dd48b08f2b07f6070cac88cd09877159c4064c0196e62dd42608e5110062b0c57a92bd154e52ac5444be1857622ea4f6c77104321e54a5c8f1890831f9c79341138d5e0fec3be81130a0d13063aa84c107e70fcc4f68b3087e72bd45448b4f190a0fcc5b78c011082482ca5c8b5b2ade2a9a1f9c3f316e636545f04c01a65a27b64f683f30ef92f863aa8b7493db21045b7875507e62dd457a878d003628541978a89154e36545b98e890f1e4f6488f48418eaa2dbc4f6884107e636545b9484190822dbc1f9877d065a4bb2420cb6f0eaa1e3c4f6475596de1d545b98a8910822bd4ab78be116b521061f9884097c30fcc57a875516e6297c4e88a1b26021be4ab58dcf20b22a9c0f58ac3257a34c25e3c35f2111287634d82a50d9634523aac78716824c041f990e3169e16d457a87010e061be43be830f065a0cbc5448ac3154e2f8415d8b5b191e353a1f9caf5143a4c0454483f30f0e2d043508b5b0d521d545a787dd01121dec59885bf0f12005463e832f154d1d5650e9301178e1d541f986a9145217c43038a5897c30c740e885f10552297c4e88a1b2b9a2b0c95e898d13224fd46dd880506b236825e3c3f30f0e28745a093010d422d6c3548a290cea1da43b684df09ca2c7c5448b3101122bd43038a15154e573463b81d11b8929663c492d68eab2c7c52c8aa707e6287498086a9161633e43ee875494b3287498086a10d522c7c3d982cf07e61e1c57a8a59011228547b48b4e94b303a450e8b1f26021a845ad83f30f0e286c4e88a5f16822cc454485bf17922b0cadc8ee094732a9c1a491949463532c06b8114943b2dd43c183f29403416c596445583a20aa421bc34923890fce1f986a1086e1bc422a8a01169e2f7458f808925d5280621b8455161614cc58f878d16ea16443ca92d68983006c5ba443787e61a8422a86751402006c5ad929d16de2dcc5448b4115ea2dd4ab787010e062a9c21b879f18760d1c80e443796de006c5ba8b0b12fa25fc4bb8ddf1b7630bc45c8de9098210dc3198639039e28742bb843b1c312876310876914be274450d843b1c321fec5d588d9200611840938556886f10dc5854a0187e61a8494e84550cea2dbc5b98b5b16162a245a08af5169e527c2b04607865e467cafe43f388aa4c045b98b6f161627b43c6801b169e2d945148af51d12181c5538a0107e5181e54482a919de0d7418e897f130636ec40283c9033a066c3034a01865e54ccafe49ed9ce62db222acb6f0d5e4a743548b73247a4c0433a8b7516b62d94544878d00362d045a7856112fa377c31a8d5b03862a9c22a832b05c631ec58f85271c2e2cc222ac6a916ca2a243578b5b0f1a2d042b0897d12fe36ec6a28cd700363a2491e867517520f7c56181f50cba102457a831714a20aa411484b908a9268e5ee877c92b74d645b5492b95e6285c52d89cd15824b1c81148f38d42566a44ec6a10c8512961f1863685c30b8c0f08a0105c1116e068800b22c5115e1fd86af08b6115c2528bc691071c042e08d70851f0a3c6d887608f973d44323864303761d2c6e743758b3e0dd42cf81e10f960b923ebc3f50c911f2e2cf81e10b462fcc28086488e3b108438e47bd94ea2ad46ff8ab28e3b304c07d935f0a391bfe60787c30a3d) (ReplayFast.packedGroup 6 0x353c6e2cc6306a61e842bb913b08f6300c44c82bd1b8a37ea28dc78b0a35385e817927884f30d4c15e833b26c209e48174e1195d614c45734dfb9b2e239a6f2cde51b0e54b26f5c52b165137966558353057a318c6ec82d7018e1e343c587a10ace141428d4dd9859e3ac26e7cb1b0ae22cf26e6c61f16592eb651189d91759371e40b881310e220bc22d4dc58a9a13a40d593609b631e348f44d879b0e360c631913b1b431e2c01a4d9784aa47c40aa4d8788fa048a530cd8708fa318c1a98a61169244a45934a619b0e318c3cc801b14c1361e23e8dc69b0b52c4b014d839956318c6c1877d061e53ac89d4d8388fa318c1a986a1024601bc3d0801b0f163a2223ec0f1021211f46c18bd115e1360e084847d0fc232ac53c89f506263f3a6a7c45b05b5351e040813094c355046cc447d98c62ed46a3862b006a1e446318cef176a1b0444c838b24f208b45308d470c5600d423e927b0c5632ac15e82cf06661784a60854d1d7511f6352870f181a3e7ca9c807108fa0a1415a4d4794c21cd46318cef11320e2c93d8147176a11ec15e8f95180632ac6a38c171eb1351e530830f063a37645424a6198c633bc44c838b24f6051c5da847b24f20af47ca8c0319560d4c530802b0162205c409880f10e220bc41e80d119b213d409880810472239a530c2d705b60c7401681ab01d2205c5db8a60980732ac6318353057a300c5238a3f19de159c28280c705ae0c745174d2f9e563862688c0c705b6070c94a4d0d8a62292a601cc631b3215e42b88a532b32300c5338d0d14ae2f440784d0d995628bc4e18a3e9807300c51741558c5e0552601cc630ae2566489d877100ee01d4028889919560d4c15e83210a820b5c93c927b019613d409888e71086300c11c4d058aee319a034d17300d23d02654c567100d01be3c6812300dd329e0918a9106422dfa62dcf0b1691314e1e7846089772dec77184bb16262e045bf8b570a6a2c9c6298b6318b644e42b38d01061e414c8c44c5b95fa2abc9c9955498a72bf41fd920b101a2e745b68567155e4e4c33f835d18cd31261e783ec897712ec5bf4c018f623f5c0718bf2882b105424b849b0aa12fd631182c9859222ea530c85303ad296e36194528e2b205c40988a510164d3c1b4420981fa0c3410484a1003115ce132816500e51176310812d1dd2400c22e8baa824b04948dc4491ab064f22092d4b9024911ae3db87150f7104962f88405085a048c10c9551082e11ac5308a5b0f6e262c4c4898d1a8a318c4728dbb17ea27745138a6b151e2d845a38b6b215a2e341548d2710461d1c36286c70922131c46e88df10362f2c2b98125069d2fd667591051892295c59e8b59150a272494495ef0ae21a0c78a87472162154252dc41712b61becaf99225150e2cfc4e68a5b142e2d643618c011891298620b81232aa208645a18b790ae22de40918d3f1253582400a446b88d603a2411d1b50e0e0e4c711458d8d9a24a497f446b8b62101420b81232aa208642f8842d1046314c2c69225150e2cfc4e68a5b142e2d6434785c30b821b0c624897d12fe25dc4768dbb1172349c6f4870310362eac46e84c707d211ac8e595f317e9163620284170246554410c86fb07ca2cf454285710d0629842e68391062e07d43dc95f113161dac6a2858c94c355447b08a610029314e2028b6b18a6568c00a4c5396c2365c6a348238b9e208cae585bf07ca2d1a624c3e50d8648943ce4c378f3a3006adb89771172154c361879d12ee30bc4be88ed0f6e1eec4b0870102f22eac46a8bf508da0f8c2304bf5a98e13fc058900297c34eac93b8be10b6a56041f28b3e97c32d0c2da8b5097bf1e4c6bd49ed8ae216fc69f49af8b7e2cc238ad3072ae51bae7378b14880b200c20289df061e394436e8c0101d2048c3758dcf03d61e4c00a92f301e228949488a7315260aa44d788871c091bae20286dd1802277c18780e90df21e4c091801525e628949488ca6880b1b7460080e91ca21e4c20246dd8f12200c00a800f046b1abc871413f8eaa00549ed955682472dd43c28715046a2f7c09f81230dba2abc5ba86eb17021abc32281c31ca227b46c346dd846a1c545ef86af027e190c1fc8e5129724e8c8e4413f824608d438a8bdf16ea04fc36e90ba8dd71abc42086dd0dd52f7e38a8bdf155e200c11a4bdf88062e0438a8235085a495c15d8c488dfb1bf42b0494783a20c741ae8cef1efe33444be86cf05820afc4408c531f7d1c565ba81230e2a1e4c96947158e2a52e411a471595fa2d8c5b6861f046a048c5488715159607d418b8afd065e33e4a4982830f5e1e24a988eff00291c56195823502463b8c14146fda99a25f22c2c6a51819121e1478471856a01c4a9c443183ba01ca11ac12316ae2c4c11a904886ff0384170433d818e062408a4235824628a411a8b2717ea5634969410b8a0614140858b9e846b2c4c0918e98843f3db44984123824604645bd87e1043e08d46599028846b2abc10f811916f630245b68c070d562d8c30f8a9103a2048c589868908062e043f08eed15fa2b2c1ae8f6d186e2184498907d0862343a10fc11916f61f8465a821f155e0864a98811916f62db43f0812315222f445b193fd03a2187c82389251dda2f84565421f82322dec0c2c7e119f1046639a81190246087a08cc73516ea04645b187851702)) (q (ReplayFast.packedGroup 6 0x14f40f4868f0d36295c2028a4283d330245318a3f0f0a29ac6889427069a1d3a0f3c1e714661e2c3c98dc514dd079e0f381e91f6e295a336c78b14dd099e1908e7883d328cc3c28a6b03d207ac133886118061d3a133c1d10146027c49f822083d3102460641e79466102403c807700ea015402880530386267c35e86f503ce07a40dd807104ce1d0c531870f2a7219b23a1c78514d6102405180a50d861a3c6a78a670cd61be43a1894f1b0e1d3a6e3c6d508fe219235ec99f146610246e386bd10ca298a35eca33133e371c0e184091a9e299c44e8f4f0d7a19aa6e3c1c30c82102423f8a631a9e299c3c58793024637160788a3a9a9f0c84611447f8e1e1e4435f847f22163e7a611c699184627f26a3c7731847308c7f14d118812028c04f88b3116a335c6dd822922ca433a686c96d18de08a4653c1eb181932664b68e7888131e1420446658a4e291a204ca6b0cca1024533886d864628fa204c05300aa01d403b807900a2102437a8675014602943528a630d861d244a78c6310d924fe18e8a3e90db28fc8a5874f8f2628ea332c05300aa01d403b807900a2102437a867501460284052866514ce1a943548a63148628a43a7878514d61b0c422801b147e048c3a48951129e255c66b8c63100a3f8c3cf83c703860d1c1c88d19146d211652985332b26291a3a7c66514ce1a94531805300aa01d403b807900a2102437a8675218e335c4a8874f0f0a29aa3a7c0a3014a0872332c4090cea028c04f877110da25b463790c704523f8c3a781eb038628dc42286bb127e292c3329312927f10843398521112b040c8fc48458d4e2114521486d80a6015403a807700f201442048e790de91d3e2048675218e3f8c0e1874f0cea0b941a387930f1628ec3c8878514de0b0c5278a6b07361dcc8218c668e9f19d4051809f045207ac20490c70cca292c73d80e1148e14dc29a8a4314a61084ab291fd0ce5199629580e1148d102620486a30d42299c33a866514660c845218a670146027c29885391496294c28e85210bae47e43b9867312da07ac8f7466588121a8453386a3148614dc2988539148e292c529879301c244e485f851d1476159c53585b10baa29bc69f8a3e8813199420486a314861a7c350867514ce1d3c18d8321146e28cc422d1731a191d3e5318a670146027c0528be312da36ec63788d10e923f8c22086c11fb9166e505860b140d150680f82aa88b702041908216867f023c2824327864e15dc2ba8816864f1e843ce83610d9a205a16dc07322fa32620bcc79315c902d637986e7272902066c38de501022dfc6558353057a329c16b80b515223e649de802d04f2300c631913b1f721e8205dc59b1241020605d8c631b0e44ec1a987a108f602d412a802d04f2300c44c82bd15f20e2c93c927b0356051c40b893f02f2239c2a680808497273c335417984aa3f9a05dccab18c60d4c16787a101763ac472d40bb84960422040c0b518c644ec12a83530f4211ec601802d102e21c43fc884311320af440e80bb026202040bc8e1684970b3c16d8eb1057a300c05a802d18c60d4c3d0913b08f6365c4738255102e21c42f8889919560b5c27a882904961534003881c85b702d4631913b04aa0d4c3d0847b005a09e46018cab277a0c8472d8f58849702d4631913b04aa0d4c3d0847b005a300c6e2874e816b32ac15e835305b600ac13c8c0318c644ec3d0847b02a202d43158f5919560af41a982db18c61e8427d8cab06a637bc1678eb119560af41a982db1132318c89d824b067e02c47ca87a102a237bc6f28d8716fe0e6c1c580d1105a22542a08326816b32ac15e835305b6318c3d081510056116c27a80b501a2318c1a987a1227611ec6f28c0311320af44158831107a1fe4460824b1f2a2d8c19f839f0a9a04c222dc2bd19560d4c16d8def1b0e0b3c22d8eb116bd116e63183530f42054489d847b0056300c44c82bd11821fb43fc8817108620c4438845b103a15c46a3439d84f2379419982cf280909e660188991956318c1a982bd22761e84884847b073a13b4422857704f20b6c0158dc684f3211444c8c6306a6379439a91090f4244ec23d8c030aee00b440b887104f21534429839d0ace32ac15e88e702aa00346538fa8908b0e742768c6306a637943d0913b08f644246018cab059e21146fd802d10da0c840078e5b0be220a2436c8451bf6318c89d86c306a61e84884889910d921166318d8722761b0436183530f42159c1ce84ed19560af45a28b5f1a2221121cecc631806361c72a89d91bca1cd4591900b10d220f411d8b7f1a9e0d4c3d0913b113232ac15e800d1c460b6c27a80cb1a8e239c1ce833a9cab353c6318de50e6a44ec361910906a61e8444c8dfb1caa2c9c006886d9c46051c9b08279035642ac4364e23805a318c89d86c306a61e8423d91091806226415e87f9102e365c421885310e2239c0eb82790176388a72acdfb005a318c89d86c306a61e8423d91091806226465582bd0476402c40b883d10d2214c13c8d4705ae0c840eb800b1c4706ac9c14d4798c608ec1a987a12276226415e84f50196239c09881791a8d37ee1a98cab059e3ac46f7439d873a0e7c11c95129a8f49e493d8d470471353e63183531bca1cd43d0913b08f64424601889919560af48948577164e26e450187f9102e204c4188871001a) (ReplayFast.packedGroup 6 0x5e326803f008219d41ce8a230232284c30f8cc71262329400b8a1f0d6227fc2948a030dea282c6ab85a90e851bd61ce8a23002e287c35889ff008200fc33a81191426331c49b88db007a13942968519141e16fc00d8122802f010401f86750232284c663893711b60e74511803d0e9e010401f86750232284c6638935131a24dc46d86f513de0e74511864d007a210428c85b314160cbc00b484189ca282c3c68ff5145504661ce8a230d5e27fc08c87438a5a283a08cc39d14461abc4ff86ab143e19d401f803d0082006c08c86fb0cbe24dc46d85291406536c3a146f58cea00fc0208a13198e24e443386f48e9f283c00d8a2b07ca289c3c38743941613942df85188deb284c33a803f007612a64f5922113f50e7633a803f00821bd41ce8a13198e24d44b692e2873b14ac501853113fe1ab41fd839d09511bd633a803f00821bd45098cc7126a25b44f58d7d13f51bd62958a030a6225a44ff44a98c9a1dc435c83fb0a5e283c3bc84a90c910e7633a81c3073a2e744f7439d93d600fc01d8321073a089a254cbd51435114e2298a070a56482c50144538d46108465e845309524f5a35ec2c527e119961e78eb28c8f1a9c5f745e59686100c5a2421da2622cda0f3c8d908c10296050898918c6361c33880a324d62edc6e740a3a95e1e72050c46b0f2a555a04fc64707ae2fc203cc5e5242d01de3618b4a80eb0c44a2b405583461872029d17d1019014651780a514ce21b403a807700a601e4028805503ce240c05180a514ce1a1c3b98971100a028404f83c7147d027e03a807700a601e4028805503ce240c051809f014a299c343821d14d61dcc4b68c6f045207d451b81eb12e2201451f838310c228cc19483048a7b3aa46b8439d98de25b492142b79452181a110cf631ac20624a6540a5814a29ac10ec7850439029603a807700a601e4028805503ce240c1108a630d060e74519853d14961af4052801b14de0f944018a56814b298c3cc807500ee014c03c805100aa240c52980a5149e56643c683e51082295a052c0a3014202942b685b3122e1b043618a57056e199235ec53d14960e74519822114c601d403b805300f2014402a81e712061a0c3cc8a430d7a01d403b805300f2014402a8903081e028c04f80a5003629bc37d90cf122a254452788cf043216a41ef84408a7b0884531807500ee014c03c805100aa079c481853d19ae1d3c37a801b14de0f9452b8e4f01111bd629e8cd70e9e0e74519822114c601d403b805300f2014402a81e712061e6437a8a6f07ca295c72786bc8deb0e7451987990d7a294c3d995990ada14f466b874f0442298c03a807700a601e4028805503ce240c34180a51c9e1bd43618743049d1d3e1ce8a3300ea01dc029807900a201540f389030442298c34180a3013e0c3c195822903ea28da3a1c2210cdb1e2c260453d8442298c03a807700a601e4028805503ce240c34180a3014a14f21cec22114c601d403b805300f2014402a81e712061a0c05180a5073a14f64a8874709821bec336439d873a290c1108a6300ea01dc029807900a201540f389030d06335c3a18a370a7a291c3a78089048d14f61108a63108a295c03a807700a601e4028805503ce240c3418cd70e8628dc1ce832d0efa290c29e8a4b12ae14b452949578146029400d94db14de4ce4527453d80ea01dc029807900a201540f389030442298c3418cd70e8628dc11f839d8442298c4228a570d5e01d403b805300f2014402a81e712061a0c1ce81c30a7a255c4028e4f061e28fc430c35d284d14f653180a3014a366c3a4439d8442298c4228a570d5e01d403b805300f2014402a81e712061a0c05180a50a7a218466b839d12a228ec3a3893f8f26130229ec53d1fc5211603a807700a601e4028805503ce240c34180a3014a07443618c831e9a1d22110c221147d1d0e03a807700a601e4028805503ce240c051809f0626545a110c1e7014602843a18a3304420c3c18b8a371f5a290c5148c8b148e086452788452252260c40283c507062e643a74845862e28dc18781e7068e34642948a4b00d206ec8b942218e8628cc0f38221284e4cfc1a3834d070628ec09e8a3707221e3c537413d9a32024473a8c7303760834a0180bf05160d143ca8159027908863a18a3300ea01dc029807900a201540f389030146027c4598cd7108a19d433e8a57127e33840e18a3703ea088249fc07500ee014c03c805100aa34ba422ccd7146601d403b805300f2014402a81e71206028c04f8fe30452070c0f581f5146e0cac1718fad01c245cc5218a470e9f14a4525474380ea01dc029807900a201540f38903059e0c741ae94271166335c3a186f50cfa431a3a1ca5f06ba0c74a1388b118c622cc66b879900ea01dc029807900a201540f389031e56070c7f18689148633bc2b3918b101a0864aa041e780f201dc03a805500a2014c0f38e1888130fbc281421d80a601e402a807700a201d470c41e9aaca45e481841e7881228fc0f38a67064607a452b821d14c61b547d981c31a8e1a745218fa11b6e4cd210ec0a3014a1a6461189fd038625b43228dbb19b907a60f38a67147e1e1453580a3014a35f4349896d1b7607a410e8a6283d3028c51f81e714ce0c8c04f8693081234346be41e783d21e140f394b90d7b290c514884483d3102400d8c0914c6))) (q (q (ReplayFast.packedGroup 6 0x283c0028a1705521f9c3c68a0b1c9a25fc6dd8d271a2a1be47e089fe8013001450b87e10fba287c51389fb13d6002435480888013001c509956f19be27ba003c007000a285450b4007800a285c6078005142e1a840038a2721c6283c0048a0b13e600f43e98a2b13f6005c2da94b513dd001e0048a0b13e6001c187801713de261c4448c63195627ec677840b1afe159c7d38a02802f0cbc0034009800a285cab58787144e001c18789ef130e22246c38670800f00147838a16800b00140038bd3000a001c01f8041002e187c50d8a130012197c3c58a2b0df632dc50f4017807e00ec21e893910ce002450984a913de001c67c8004801324e44338005000e00fc01d87770ef61aac1878a1f13d634d44fd4005944616a400289f30012287c00b839c801300144f98009141e005c01f80411c26284c29a85391406362c4ff4009800a27cc03e800900f6001c01f803b008231bc49a8cc70cbe286c50986f90daa1d8c14c89eb063608a203ec00513e600fc01d80410972134c4ff868500fa31bc46889350882331c29b83df1436284c50186d5173a19244f781c3062a089c4f5407d93e601ee4b68773002f0c6c4f54005802e01ec0028a0f0a6a280c1fd8b9d13de04241684005800a281c00b807b00fe002475480071ae2286c37c86fb143e134c3568ff880f70014503864d13fe1a1429c8537141e280c7b18ba50942174c672807d173a140c4f785670b32289c633835305a1005e0028a07007e0104509801713fe14e45078f630942174c03e8e12802f00145038017061e3d8c5d2841d1e82065403d407f861e001450380fd000e30fc03e81a30bae046c30d844b0a4501f60028a0700f62e64758407b80ca27ec8b98118802f010401f8e12800f001c7c58a26800f27ec00b8a23007e0104003860d1c25001e4fd8017144618340038a03002e288c4fd807d0f1a01ec505857118ce0d343c789f680fb014412d89ef000e280c00b8a2313f600fc01d89931456159403e877312ce25b461c8c6318de24d4675843d0ed2286c3c88a0b13d615c4894913f044e34a41a38f5903860b9423c8d3c80fb005c0048a2280f7005c511867f143e1f642cd4007802e27ec3a780171446010401f8e1314260bec4b6893518de18f444d825b00fe01f401d800700f627ac3438229044e10f4151876b03b2286c42688530f161e4c4349127145640bc1c5834d06711d3e4fd860d144518f600b8a23007e01046a28c970c7a284c33c8cc68c7b005c51182fb0c1b0c8c4f542fb802e288c3b986750d0a0bea12dc25b0b5328ac3c58a1a8b3714d4507425b84b627ea168c2d113ed0bee8b389fe84b7005c511831f04b6283c2b28a1f0fbe0bec50d4565802e288c1cec03f008219fc37d8cbb17450bee00b8a23063e289c17d896701021e4c4fb42fb802e288c004877284b71ecc00b85f11f161f9200bc25b002e284c4fd803f007601042d48cc71272219c91089ea84b7096c00b8a13007e01044f7839d143e1f844fd8a0f14360bec2d48cc685f7100c515864d007e00f449c8935112226343c989f71eca347c17d85b1141627cc2b28ce0873b096c5158017142600fc1f286fb1986289c49a8789131a27ec6d789f684b7005c509803f00821e343e9801b0faa282c5138a0f143e19dc2b0897d1a8a331a00bc03f007627ac00b89ef04b628ac3c687d300361f545058a27141e287c4fd856d0d060c74a398cee84b7005c4f787b313d627ec18e825b143e1aac603800f00ad0b463c98a1a84b700fc01d80410df61a0c32f8be91a69005e00b8a2b0036283c0028a07100627fc51490d50a66280a00bc9eb000a281c01f803b0082005c50787e1143e27ec37d86830cbe24e449a8867131a34d43dc831707062e644f940178c9a005ca498a0a80af339c50d4017807e00f42da80170efa338418789f313f60e443064017807e010433a86ab143e1bec6c6400580ae0014515801704b61f5450f868313d5096e16880179446015c004c68713d5001602b8a1b000a288c33f86850cf2287c4ff8a130daa36dc6e9400580820e7450584e5007a16fc28c8c5f131623c44728c6300fe002400380051326005c5078d8f143e100c513856d0aa2154c12d8e4d0f421b3c366814513c9096e1ce8a0b09ca00f402085bf0a32317c4c58017141e363c50f8403144e23c44728c6313261c4200bc041073a282c272803d0b7e146462f898b0a1a166c1ce8a1b00ae005c32686f90df6287c12d8a130b5319f44f5425b8fc218f48b08f2b0f26096a02bc39d1416139400b864d007e00ec01e89930082015c51185a9144e1bd428c88f111ea318c47288d1126a331c32f8a130df2286c31e864307be1e2c51586fb143e1c4450787e10eba12e4269844113fd1c46028856d1c9a1e842a8855304ae11bc0a28f588deb16fc2d981230036283a2d4c057144616a42018a1f073a282c272850d007a01043ee87d314563abc83195b48b53015c51182d1802e1dda02bc39d1416139400b850d007a0104a878a030a6214bc4ff8a0f0b5224c449b8935194a236c4b685190b7e28ac37a8a130c3e015c8d083df186a289c6318773061e1e7c473834705a240644f7405780ae1e0c51340578d82284c3618057143e1c4426987d90eb91bd600b91668b53005c01f8041198e459c509439d8f22286a08cc31f13dd) (ReplayFast.packedGroup 6 0x274e00280512685273e00280512a8926fe00280512241012602880050091267602880051ad1010e02880050085264e0028051207124f600280511279261e002805120cd255e00280512bc1254602891a8814f0144053494180a200145e44939800a01447ff493780a24dca495c0512015245e0028eee90230144408491580a22502018c051000a00c2359c051000a1aca481c00500a241ca1bbc00500a20dda47ac005243123be02890fc91b70014028935a904b0144002882491a3001402889d2919f014400292d88bd301442f4489b80a20014674439780a200141cb4891800a0144774425180a20014128486d800a42ca433c0511841218602880051a5505f6028800502f9217e0288bae908b00140288d2489d300142744841800a3872013c00500a2009a01bc005006d20a602889be903f01446ac481b800a3fda40bc0051f1920560029002902701440028fa4901f01440028efc8ff70144414419f800a067a3fcc0051d3d1fce00280511d91004600280108fdf00143f747eb800a1fca3a7c0050fd51d0e002805117551bd60028051103d18f602880051035183600280510ff5174e00280511029021e0028051010d16a602887f88b37014440b405f80a2017a2b2c051102512a60288bca890301444074453931635149bd444b8d561bcc9dd44418d1233c221ec051000a26f454e8a7f15d62cdcaf18ab8883b01440028a99162226d453d8ae72bc62ad21cec051000a2a8c55f94a513922bc454295e116c10c6e5528a8712562daa17dc7bb14f20e4453a42cd800a0b3217bd4d51ed62a12168c6bf090254e212dcb95111508a6353951c844f45f44ce4225a6de2b820ecd33116d906be34c81778d0e2d9a099d1d100e500e6028800511320b0c5dc8df307363c6c8749113093e3b2404380b710e200e208dc7711cf248d201ec1190a5600f208cca7f0d322cca03fc793262101f619c8341028a05da01fc03f14fe27f4599403f8a561dcc01eca7d0d322c8201dc051000a15c426f86c3186d00262108672800f174ca53400593f627ac01d89f30012001c5118005142e00f444889711afa4c14509869d13fe0fec229403d800e288c01d89f3007e00f48ab83910b5100ee2d48007144627ac191807d140e01fc50784a113d6001450b8ba51cd200ec07e89cf003245cc18689ef23c60e9c34f80f113ed01fe0038a2300fa281c0028a170a723dc44ff407d800e288c4f58323000a285c004853113fe482c01dc009000e288c01f803b142639e4349896d18de434c11389ef038631ea03dc5d722f100264f580071446002434c8a1f0d3a27fc5018005142e01ec7d08a1a80f7001ca878a2280af45e48ec40099406001c511950f000e288c004832313f5005e7b88e528013001c51187731406001450b803f0076259c4b68c6318de089c0e1805713e600244f790d313f634d450f8d81144e43c42058a0f035e282a004c9fb001228ac03d89f7007600fc4b68c6f12ca30bc0028a171406001c5118d350716287c3dc86f9200a005a03dc05713e625b46378965185e00245158b99000a285c01f803b07060e9c1d489fb003234d42128a1f22f20c0c62c852480af00fc4b28bc1001228ac01e82f9072227ea004c009140e280c0038a23000a285c02b89ff0082166a03ac42120621a8c394866f23da12ba02bca03000e14dc51140418baa2eca00bc53713fd002650180070a56288a003c01711de001c503803d00820024515878d1416139437a8518801300244ff8005142e277c1878057141e005c4778bc10d52001c503803f007a01042dc85190eda0bdc82c89f280af005c5e08005142e00244ff86a9007e00f400d90e31456289c4ef8c09061e287c4fd8057142627acab789ef19c234e44f94057800a285c00489ff2416001c503801b1456001450b800913fe005c4778bc1007e00f40208a0309ba14642df8a0b29721e544f789fb13ee45ac4f98f0501e1005e4fd8977001227fc0038a07000a285c01f803d002e27cc02b8a0f297227bc15d831105ee35244c58edd00ea14fc51540758f1a1f4c5058cff144d015e00b89f3000a285c00489ff0d52001c2f8801b21c628ac5138057297227ba02bc0510722281c43e88af12ee00f44c994b519de2ed415d831106ba01d42df814d228211ec16b84fb1051005e0028a17001258044ff4009807e00ec004801700fa27ec4f582a900ae217c69a8225063a0c5c0e189ef18f627ca02bc007140e00240028a170a5a283c4fd807b145600fc5e080570b7e282c2c889ef22d627cc19695b913463c1c03f4057985e01ec51589fb1eca015a03fca13085a00240028a1713d6005c39a8a270de255bc4f790290f26069a03ec0170d3627aa03dc007140e006c3a14017800e281c0028a17143e30243a14009800e281c2948a02800f001450b80091dba27fc0038a13007e00ec01e8a1519f227cc4f782bb13d60c4c34a81d11945002600b80090f0e282a004c005142e01f400b89fb0fa628ac2018a1f0012283c0038a13000a285c01f803b0d1a28544f989eb062e359c5f38d34802f289c00b8a1f13d6001c5098005142e01ec34a807dabfe27fa03dc7d5145627ec0038a13000a285cab489ef00f6282c7bf8791026501ee0048a0f000a285c01e85b5296a28544f9401793d627ec0038a130d1e289c36187350012)) (q (ReplayFast.packedGroup 6 0xfec77a8b3714fe2ae457583190236259c6318c7119fd2f5677b8ab905760c545ea8a7f165a1a4c6864d138b3621e261ec69303a230f25eac3fb0a0e286406391670d5a29fc59989fd12ce32ac5ea902a8e2b1dc45c18b911a4a283438a8d8b14fe2cac68987830f122ce4a2a8ad29a272cb43498b371a1b116c67f4a5b86ba0b7479c80c70c6e0f7c6894715966629fc57583230ee22e445c18d25141a27f44b38cab023226f452d850714321c545968bd51a1a347a52dcb3314fe2bac191877117222e0c6928a0d13fa259c65583fb16622cb44e18a5a9a4b44e4194837f01c2406498989e70a0e05a40ed83f700e5347e59b827919fd34463c98b3097ab2f545984d0d8c92070c681878915a533fe5988a5b8f262b4a38acd7d12da31bc4b38cab194a0c8c3b88b91085a2e0c06380e1141a296c0e889c3177e0b6416e876b06b61c54362895e99e3280c1e34ce98d4e1c5c32391f499bb1e0c5a34ca3a3d21796ace801502462a045178b3d0ee2270465185e5168e2bb4ae98cdd153e074415e831d13dd33766018b3b194606145a14ca399461cd4ace8123145e2cf45a08785168e0f949068b3f198b52e465b4ca38e6a56746018b3b0246483467c87dd194525ce0e882bb06260b544b98cab0d9e27fa65ec6a50e1e1d7a65dc6c32065328e58b8c03167633e43f081250112328c5814c038be2567400a800f19762d0c04e8b170be20cbc6014cbb813a2c5c2f88123150228bc59e87351de22d1c1f28b3f15da1f9cab78edd056e2a7a65bc1a7205127963808742813b2d043c28123168e13b42f89541196e2aec5178b3d15022704576957313d62a7c65d9569167e187c33e809d13ca2d041a68ce6997713b40928f8e996f17c42768ebf196e2d1c0918a2f167a2854196877d167e0f945a186b1048d32de75f85f1196e1e2466a4cb78806048c3c4920c996745ec3dc4a2f897a2bb236ece511452088412344bd817a47a409140bd93821b745a38a81017a2d0c35584bd145e55ac54f8c8320b22aea651c5291651320e89b89f30f7207ac37c90a8945f02f45a186ab15021b745a38b3f19be41646518a9e897b4164ab940bd95021b743d98c830e6a1f9c25e8cbb167e1a0c05e830f063a393c54f8b03011230845178b28897b1b745a389c10df21bec59f86a12ad619ac82c8a9f03d62aecab989f2817b320c36e87b30e6a1f9c65b8d4519762cfc6598e51065a2c0c0448b29081e197c0f58dd10dba2d1c54082a919061ecc39a87e719762cfc65b8d451966394458180891652110478a840f0cbe07cc0f5876b0ed210440f785f113821ee44c689911b7620143a38d27225e0f041e390f308ea12f454f83471272120460580910e9e039c06380bc99772a0436e8b470d4255ac82c8a9f157655cca554cb793162d046d78ce699672cfc37d8a810d062aecab981f51f0a1af635e87b89947270455d957303ea27ca36ec789002a320c3ee87710bca1ecc54086dd1606322c7cd8b3a9917100c3c284c09907320c6078b3e99072a0457691e90246322c1c889c103ea320c5a389f319f22a7a641c64d15da2a0418b87710bca320c3c4801499172aec8f48123196e32ccace920c99070b0c1cd8f8490b31bd442c81fc98e755243224c598d3e371a61bca03090130d619581e1220d308e3f08cb2973f554c5cf4997952e265c54e47a78f4e3086197837e98073eb415b4bf1865e1df41fb845122492fa637d878302451ebe3d78cf897cf17ac97b4235880608d40894bd38f7a2b125e5c1f5175926165838af120da26146ff49f181320254a5f41138226115a347cbcb0d1e27c25e5ca8b0cfa2d9a5e4ca7f0d1e2cca5dbd3e11bba55b426a4bafa282284a344cb010d122cba5d6cd671a96438234dca7315321a6c5544301860203125d5c06d2a32097c49042e181c20ca4170477f875e1dfa537c939078529ae07193e700e5299e0738f1a94c730648bc8d93003103b60768aae82d7037c0b54a5f8046079252bc6fb12da25946dd8c2f203e1d02529c791149f13045b84a4b82a61fea523cfe5100d232e01a879c83972dfc5b18c2d16d9049e46588c7026e072c02f81270fdd125e5a98b35246e16cc3c68b4483cf239463195410f3a1e842a985510d961b240a283d1092e017c0f34a438fd61bd251fca9d09ca2a7a51dcdcd165d28de01d8b5882432ff45e0812092a324144be898b0aa615446f9895092070c441288d49120528ce3a78480945f14a458b4a2b8c7a1202513c199078d288e6e7839c86370c6c5ac4a1f8806288c50f821d0b7e270449e8a9e944726f459b893d1539287e1c88a1f0f7652d44c58a9f154a317c2728519081e462c54c4a1f8ee200041c884030f76262c6a28a1f127a2a7c55293d51b3e462c9224a1f96d62d845a38aad0c3e139481249338c3e367a35ec98b0ed624ca193ca8707ca2a12002c0050d7901460288326943701445d64a1780a2365a509c0511eb1283e0288ec08e2b014438a445d800a014422e472f800a01443974a0b80a2489a503c00500a2448a4a3c051000a251a185c0050615177600280510bb9280e028800527c927fe0028cc49153001402888a893f70144002956293ef0144002902293e700140288d3093df01440028e7093d7001402895e293cb014400290548def014437b49e380a2278a124c0510491) (ReplayFast.packedGroup 6 0x1f843528c0d03d602f45b081d106260aec7688b8121c222244468ca518de3ebc5b982230d820a6465e45858f5205f4564801515f602f45b081d106262c4434a8ed1170200c459295770692270c7df887d16e622cc5e09013146a2de40f5858491e702f45b081d100622c943b484df0c6e2d1c4968795188600544e18afa867b0cf40d047a980622c443d48aad02fa00c4ab48b11164a022498d417d959202f40188b252aee2c447688b6117022dac10c85e509be14cc2948b55166e2a3c0be8aad11c733e43f0808882fb07d430f8313201e05f20f8c70303e235322fbc86d0c6d10beaff8088867b174c425421f898e017c47140ff8c3e087c6a8403181fe3bb4217833d0f2a00c219eced125e61f8493f4031817a2d8421792df155a0cf457d80ff1dda0cb482c84ed285600c2232c4b10612065403240319da217945b58a8f017a2cdc0188b110d6a1f84a054031817a2d847688b8113ba10b43588b792b6a00c44c5442f867a2dac76880ff065a02f45c0859101c231ec2f289e703b606ec8b98c0b1cea2cdc10e80e7070613948d2898b18be1464920828317e217da19ec0ff1dda0cb482c8ed10d521a9450a8a290fce464405e8ed11702568c0db40ff867a03fc05e8ed1170210bc81486b124e510be57d8a8f15922dac0fa8ed1170202f45b08aad085e45ac35893ed16210cf63c080ff0d4a3b4423241e396e61e4c97840ff8efa0cbc7688b8115921ddc18780ff16f21f840078ae3151e2bec55682bb16aa078c3ca8b4683c72f2c5d68b6b194e2dca07fc0bd1da25244ad18a54817b02f476895a303c62f4461092f2817b03fc59b80bd1eb9078e07f8b37017a510207fc0ff13ea55ac55680bd14521aac6038b551da22e0450a877d196a2b241878afb0576078c60195811ace2eb4a5a898b03d6039c44090a922f21d2c7d981c305b20cf428f41e3942a23cc3558c192ad628a460390d727ae32340228a3103c527d654780ff0d56301c5aa8ed117022dac66f877d155a0c3c1968afb15920aec5e58fb082831f9c60740ff96f202f45888ed117022bec07f8b550fce303c4ad8a8f1f36568c57140ff811202f676880bd080901ae0358218817b39443578c071da22b24a488803155a0aec5478ed117022d5407f8afb0d5e1df4187800f15c61e5405e8bcb23fe2daa07fc14117a203fc79841419da2101207fd20b1ca22dac7688b811592200c7278a8f085e2ab457d830f03ea462c15d8b55175a2d1c07f81412a0522fe3c78ae2910f341c4438d1a837f0a2c0df47f78f262b8a106c1bb04190fce3c583f28f532d542998b248cc3198400a478790d61d0a3acc4510a151c5659586fd166516ce1a68514899716cc757878b099516e606580cd146516ce3c884ca889f2a0c2278a7e89972d3c598844f8b7216cc091878d1945110e3c58b4e821f519468b8a7a820f0c84087810702231e1485a410f82361e0c97d87870f0a1e245ba8b6f16b62e845988b410bce15aa083c7a90d820c8408d87830b321dc43c387850f12140c1ef8715020e113c265844329462e2491e877312ce25946528c2f16ea18cc9a3925a820f046c30e8613031216c463e80190222043c0838e151d4e0c1c33a8e850ee51c5626990c50dd10c8608d8785214e42d208dc77117222e0c38a852f1a1a28347508321023648245a8875916960fec45f85070ee6259461787f71676037c5f98db9169a56d43c18b56917f1dc45c18b910e2a14bc3ac8b4b02363a849048d0d141a0c84925845b0ee62b5c4b28c2f24162d3c3c787911a611d6638a852f02362d4475092090ee234345068321170607443ac88bf1a4a492c3618d01187a18e42b39158917f1dc438a852f02362d447508d0d141a0c843ac8b4f03a248243b586350d8634ba3accbe516a1046e3b88d0d141a3a8438a852f138a2e442168b8517061d641e583ef13ea36dc5a58507018e046a1f5c76b057e0b0431b80112591046e0e886930642046c61e89670ed60afc1608ca512be18dc3a78479117e0faa4fac77117061d645c883ef143232423acc77117061d644fa8bdb0ace2e445ea83fb14321bca5edc5a30dd12f5675087711a1a283438a852f169607443498735064227145c8842d2496319c403811b06ca0d8c1ae86cd12da166c2548c6f10f2202485e49f58e2a14bc5a787851d421dc46868a0d0e2a14bc5c18b9124960c846db8b4b17b627d45ea4bdb9956259c73c47598ee22e0c5ed875901ad324638a852f0db62d3a3acc7711706037c0638ea11a1a283438a852f17221d6455e82bb187a540c5a54c3d864230f23acc7711a1a283475083210e2a14bc5c88759169a1a1c0638c9127362b5c2a183531a3d32463c78d0d0e2a14bc0078cfe8eb3081c8d591a7192248e43ac4bdb8ee234345068ea106421c542978b831722142c1ef83fb16961a4c0e88bdb0c3e2d345a7870f0d4e046c4b38ca50c721b0423f8f9f08860a3a5edcea10ee2343450687150a5e2e0c5c8850b07f62d2c0e8869307be0c8431b8bdb193134c675795429a5f1e149254d2b822a055c0624d259e061c52686c7150a5e2a0c3b88b83172234943b88b8322721dc45c180e10a0e159c38a852f0ee22e445778b8307f6343468fcedb249534365a5869304b633fe5a78bd58f262b5a38ac77117062e4438a8bd5141a44e407085070ace)))) (q (q (q (ReplayFast.packedGroup 6 0x16d469f81b28b5f21144bb43edac020ed2192c09d09da08643ca95691af5079e002809d1fde017a0d9c5b509be15e4677835d12fa25dc6bb88ed185e22e44b0843b0aa2154c24c8743107e23542c284ff079e36aa0a0ce510a661d4a04ec05f00d71e6431d405f89da06cc002805f013a08643508795002a337c007405f83661e6402f85af0281017e002857902460c944c48c630f3a16d426f88e50aa211bc3d082570aa605140d9862b00d600bc1e7805f118a0fb2035c5af064a262c6a288ed1312001409185b509be1514035879909da15e427f853300562ad45848b0d14f61a0437d81e7209916be0d9806b024600142bc87990d5614cc66f841c864b0014035832487db14cc1f645858162050c0974443936a2c1c01d8a7a85cf13046b988ca836701ac00281230af206cc221809d0f2a0b9c7f48c63198214543ca8fe9002a048c55a8ae716020b0c7f6831714f514562998004826304c441f8742888706cc192c1230a662ad46b38ae6836715e44c48c6305ce06cc65142e789da1e8410c8795136655a49e441b38af2048c2da853315ce34fc173801480d7001403581b30d621cd409184ed0432328c2da8579088618ac66f83252b1216d426f898918c62394894851513621c4228ac5b506ba269438844bd952633bc5594443800a01ac0d986b10e6a048c276821919461e642bc8cdf0636288c221802b136226a4a3c89a48887187c2bc85b5064a137c17387bb28ea0e8c894897d117a0aec53a8ab30cfa251a1d1c61f06ba0d8c5598a7905760c4c0e888e713fd0b9e2bc898918c608763c988ca8367048c2768219194616d43cc8579080a04942e68db3057603a4193831303660f9437d81f5179635d44e48d770f6e353436586c906ca263c1d083a3141e1fe483d41b3939a28da0bec7930cc101aeaff800502461e64276857902fa0494035417d82461e642bc956900d7149c21e400580d605f40028443080900160be806b0f3200143548443275500160be8b4b09da1e640d98219169a4eac6518a5d09be087455e817d16a219dc30f86c300d610b44e28aef0f3a2ea465c897d12fe0f8c1f482c5058e00146ef8d451b761d3c470933d109a131c5288749054e25d210ec4ed14ba33840be8b510d862a8410e897d0f4a0d4c28a421d9542377c6ad8a82836705f40358799088642ea0bec06b0d62416403586b102fa337c550417d80d61ac40be8c5702462bbc55e83910efa0c3c4e282bb13e647fc8c7417d82fa2d5c8e1806a82fb13b40be821914ba01ac35889c520b23eb45778abd065e2a0c4f58aa082fb2cac03586b102fa328ca5c8aa115de315c09191330722580455e417d89da132c3c68795024655a400a8aa114c22624486413fa196281a035c4ed027e2a840358b5102fa507c70082470f1e00548f38a61111105f627681231a8205f41238abc82fb04fc5508aef138a0e4415d8311269627cc4f782b90bd218bc5a68b4b027e01ac5a88aa115de27140be81231a821b7455e8a830722320a0bec7d5181d04fe0be956b02fa13b410c8ca3027e2d443558cde82fb2bbc58284ed169605f410c8b4d1946187c26f941d048e2a0c5a78abd231e0c5c77f8ce682fb55a45a8813f1882328a035caef154205f45508aef00d612f43c687950246005413c88b120262a0a035c06b08862d5a09fcaef0ae2137c58284ed065e04fc5a58bb10d1a1b0c5d483b50f3a187c4be8983169a377c4768805142a2a0c514863909fe2af415481c3018e0c5c75282e720c20db400a413f80d62d5c2b88b0509da0ed466f95a712fa1e3c6a1406b80d62a84577857109da04fc0becb4b2ade2a0a09fcaef138a2a0c4f58abd0dba0ed2035c7990f661cd48dc401d8062007403540bd8f1200c2035c40300d61f74a4290e319f21e2400d8123002a2574775406b8fba56e400d840319f2048c3c48c0f1911007601884030f0a0074a0b801b14b2048a00ec01b003a048c20187890f0a04fa018c17d0062462c03582cf1da2568c93f406b82fa00c43588cdf155900c60be8031164a02f45b08ed117022de40358b5521762dac10c8e0717c219dc2f2954113162a3c09292df1bbe06cc823406b80622c94768821d02fa01ac2f284df16f202f45b08a8f024a42b4556858515920c4c15d85af16d6256c30f8c508b5f2b240be8ed1170252448ff4585843a05f4aff82e9006205f47688125155a02f45b092df16f242b45478b25043a01ac2f284df0be210b45c089dd16d6256c0788585194a1fb466481370f560f8c2dc89d315f5161630f8931129e262460891b50f6e1ee42e188a90c7a38cc15488dd24a90876018821d0f2a3b440be812525e508767688b81043a2cdc0be8031164a02f45b089dd15f616144c589891bbe16bc5b58a8f024a4b7c556904709fa274a2d7ced11702087459b85851316335c0be94b9155a1aa457d8ed1170200c42d78b79164a02f45b089dd151e4b7c4a0831d1592553c19681eb1489161657d8ed10bca2e047b2860b127e2b8a1acc43b12c21d0a0bec17d065a28a41ac80fd1e822e947b183092796357a1acc031263905f6547817d1da22e0456480bd00622c94abb8b1116c2277434a87a905760c4c0e888f30b0a1e542f28afb292214cc5aa8b73111a2de4154894103e24fd410e85c30b820d641ad8fed0e8632943d584a8911b) (ReplayFast.packedGroup 6 0x92402f879909da006c0918c09043223ac18d8a231946187c26f857107461e8420e897d07ce0b4a01dc24900be001400d812301d2022410287950076328a102c005014a006c0e340a5800a029402f8a9901125222052c00515262a5c12480a509da302410c8aa527aa29cca2695d718fe339a052caa70492017c3cc84ed000a006c0918205011203a43aa80a4840b0014124803500be1e64276801b0246302410c923d161623ac5118ca315ea3dfc1028f368493017c124800517a20222127c6c916dd09261278249194615c402f80050036048c3cc82710a521072138cca30ae21e64002801b087a048a127c05f049e4c94002801b20b21a8412786ab0cea0924651805f024603a4196947d081625dc6178271160256d47914271881625fc6dd897d1a8a15c42948a7f165e447c15486fb07061d1c182843319e5093e82c86ab00be0224002424989da08643509059000a017c27682190d420924603808884931a84667405f800a006c02f81e797a210120e7c79317ed049647488ed185e0924643956108761d0a02fc00523161e6427680050036049402f8015024626cc0e78db315462aa454b86a907161df41878cbb14e5073e002801b00be071e00a809d81e2048a02fc0050036048c3cc84ed231604943ca8ca30ae210b42f8809d1b66554402f80e8833f001400d81230f2a328c2b880a30b7e1e4c17340a381462a7204ec0050036048c3cc84ed013a462c0928795194603a4b00803a81472cb453f956f15d500ee2b884df014625f447681b312ee30bc3cc843d073a16fc01d82fa813b00148c5809c81730aec1c8942e813b1e64276800500221e546518571085a006c09185f10f2657fc3cc8db3006a55445ad805f0d1e3dfc545405f99de25dc617897f1b760c9c154840d223e2d6494d839507261a0ca4d864b0c7a1d1c3648f088023006c8c58124800b09c4074805f0f16071c02f91f303ce200c002857900be1e3465184df033e1e844be88ed036602e413881cf013a00420d9c02f005613fa008c5790f42260c402897f1b7617ec2fc8011157e4a24542831707910046361868f1bd200420cfc5b300bd004653a8011150d033e3c98b0a817302e43c7805e8023187c00840b9800a09c40f382cf00be1e346518579002a14cc05c86c30d961b2466f80cf19b24f244018ae6819f137c4be89771bbe23b445c81c90aa2154c419812d0b52159441888c3019e312427f40b980be1e34651801509be00142bc84ed123e25dc45c8553025604b44198981123225fc6dd897d11da377cac5853303ce0b3c66f867503920a6c12780b903661fc4300874906ee09d40cf424f8af20a6c23684c309fe093c3a480cf04ea20bc37a429b891e126412741c9919a26d205cc1e719be19d4197805f0f1a328c00284ed123e25f447682cf039e027426f8579017213fc067882b106220b431e85a905360d5471d82cd0bba2c220d9c0050bfe017c3c68ca309be562c24784c3002a15e4276891f12ee22e42a9812b025a20cc4be8ddf1bda06cc2408cbf10da314c5d441b380be1e34651800509da247c4be8ddf1bda18ac4c1880511da09c40f382cf039e027426f857906aa145441580cf09fe0f3c0e481b317f20ddc5c583c4839307243f588d68a2b37b44368ba90c6a0f3c0e4874e859b393c5788b59157e2654542427180be079c3ea8cf883cf079cade805e83cf079c02f9177059a073c02f878d1946001428a80e90d0209c42938311062629e2293c5790a4e33bc6fe45278576137c4be8cd7110222f49be86250c4e37f42bc947901961fbc404853314f6013469b4515859a079c04e805f000a15e4727830f07db1abc074878b09822b0c15d8af519de0d744bf8cd11b76070c3228a890d82526a166c1cf2872017a138c09d1b7a017a102c2bb14e9079e0f381cf013a017c43d82050f1e37da102c05f0f1a328c26f80050af222f44be878f002a0d4c6d087a483cf073c04e805f0f1a328c0028a93154a26949ea8aa300222aa43ea8c9f28e1004626f85790ac21b0c33b86fd12fa25fc65c8ba9035a35146dd8271058e0f8c1f480110fde4cf446c87430b6e1184ac541cf80be079c3548c570f8e00140e7805e83cf017c0f38e0101d1079e02f80050af213b41da81418f161cd403c81410e561ddc33594450f8608143a641cf8f160df20a0c6a10982232c71c86750d4205020e3c5151615050601a810e813b027450a84ed07d9049e21283030a4902e61e788d2813b02e402f809d03ce001409381410f1e26ca0a0c3470f1a328c2d98d19038606ca05cc0b9013a049e0a080048173001404e81e701d20c9402f878d1946027426584df000a15e40f3912912ee22e42a988bb0172049c2a8897d1bbe0ba47668ce10cea149c59789bd165a1c543618a6925fe29fc0e781c7079e2244166412780be1e34651809d0996137c00281e701d20c94a27801507560cb409343258a4e28ea093c4df0af244a44bb88b90aa615444be8d451bbe0c140f585330a4e28ec59789bd165a266466392ff0dfa0f44093841483cf017c3ea8eec83672bdc57886fd15e5027602f8eed0faa03a4196877d0dba1e2c02f87d50cea00142bc84c1119600d44bf8dbb2559017e02f879909da02741958283048e0ed204ec005013a017c0d985330ba22a620d9c0050af2048c0f383251946)) (q (ReplayFast.packedGroup 6 0xc3c55e87e70ada1e844be897f19ae36ec24784570096327490581c315821a0c115448f958a19b43de4443a986141221ec78d065e1e548a9427188062b2453a8abb13521df43bb8c5715660c3c19787e115962a4c55e955d0ada12f44be8977110230bc45c8271087a074455f443d83863cac561427186ba334466682dd0eda0afc2a985511aee050c24c8270808f24144be8046886721bc274441d83f60e34179417192e220144b28bc1071e05c41e144118e7617740b9c3c102e60f22206cdc70e1e0a3a140c3230d0e07d43b98bc322ad00a619189530d3227f4154896d12ca25c46dd8c6f185e201401483f307ce0a041e08f6f078e0d34254884903420dbc8d1840d0f1e2b42206c5711c190a0619182a913fa25c440283e70d3225b46dd83f318de00a44a9828120d6349c254879b10920f240b981a087cf0d8425142818d320c8c4fe896d1b760fcc1548c6f00520a041ca83e687e71b2488e4029805200b4115428185020c8c4fe896718c60fcc31e8bc709010fce38083e78a36468a1d1c739092a1e7c31e835f09010e760d083c886ef1b2c694879e83df15dc2ba95b50df6262c4c4898d1a8a318c44c88e51b7610440f7908b090222444348cbf0e9e1564165881d08c21e6c247873e85fb10843538d2128220bf218dcb4d10063084a3b430b86320e4418285f319f90c164c8880521310bee7878b6a814b029400e42f580362d3417a8b1d000a2dacadd940e85eb1e0c5798c21154a2a1c5b3801b169a1e3459f8b6b0ada33bc4bf8dbb287a2c241f98dfe85a72d640028b1d0ef618c41978a871b122a92166c2bb1db10a6e4b28bc1185e259c51a81ed007109c6677897711721eec1ca896106ba0d6437a883f09d2154c2c28f21058204ba0cfd1f30142048c084819e8493378457b879901421ecc3f38109002a3bb464240a18036048c05280a10491079e00d81e68143505400d8123014a2bcc0508ab314f20c4c138873517a22bc44b98363061509c6052801b02460926078819f94220052052c19f014a2d6400d8123049210348c58b66849302944e6819f0492006c09182cf0f22328c1388015270e361c4c489b7165e02243f0877b29820c3c440825084e31e4c12440a584e21f84776819f04e2462c47580a10fc21dec3bb82490036048c14d8ca3059a02942b3810a814b0d74167879919de10741ce897d18c6377c05c8cf714ea074405242cd8142092413882cf0536328c3f0877b061e067c8c588eb0036048c3cc82d305760e441668567073a24cc21e42d386ba2afc53a89a9156a2ae4af5861f26aa3dfc41181d10b7e372c36680a519de15dc240863d019e0e544c589ef1bbe309416089d70e9d0b3600d8123059e04940158a1e85371f843bb8bdd27661b6a138c2490036048c0788ce684932d940cf8035176a25f46ef8b5b1ab62a220cfcbd106ba006c09185f1059e067c12480f1002a1e5451787930eaa09c44e88a89063a0aa4341803b20fe1b2414d89891322318c4028bf7228a44bc2bb83950b52212c0d0429b8c161edc7548b3084e3006c0918bd101e224a2124cbd10036048c5b38a8703aa0054122c79316c907566c18f56833f2f4400d812301e200543ca801b024602845e880f1002a0d741678799145e067c2b38cef2862318c2df843d01723214562419f824603c400a8c770f820d7415d8391024a00b44ea9413134104967d3893c814304940504185872227ca092c005024a2f445904125800a006c16787351c864c52050c00500362c6c10c8b17014215d42bb8123163a2ba41ae89b9059e29f49ae831d10464d542d484811062033c4c5888122e9033e21d864b0c79029618e861f12fa25dc6ef88811a8a30bc4eb82d5182210ec02440a18036048c0028b1d04322c5c574835d13720b3c3cc8cef12fa25dc6ef8d45185e10ec32580a10c56105c8c58aff0cf629f49ae831d19a2275c02440a1800a2c6c00d8123163a2f4459086fb1ec2339c58f405f87222ada01dc2a71e290016052805f000a022406780a50076017c27680a1065606145998aeb165a2c0409286c30d1a0f9c6518e3d227e15c44be8ddf11da16920c2c0a501d2033c0c28ca3024a41ba0c2c0050036048c02f85bf0a52110a092c0cf014a017c002801b02461e5400a8791124e00d43aa95288143033c01d805f000a006c0c2832f0efa19d40928795002a3fa40cf945d000a006c3ca80151fd2067c052803b059e017c09185f10ee207545788a8522de22bc6178a5301410756a3d86c3058613741a6892f1aaa3674903897d12ee260c2e285c70e0624e46ef889717ea201431e833922de0f14a04884d048a07547ea419f95d62cb455c8a7f069a0c5c65d4125800a00ec197877d0cea006c02f84ed0246328c71e8571033e2bac5968ab9160226f41c886c307ce29fc89f87ff1b7e2ea418b897d0e061c042e1876b0c4618840928d490dea1fac27f8205815e0bd20cfcca30ae2001400d80a5024616fc17387930921061605280e8819f017c01d84ed014a001400d81232ad6022410c8ca30ae251f40c285bf1a7e005402f8529019d0616002805f007655ac05280e90112001400d812300be13b410c8ca328fa15c459786fb1ec2344400a40a5800a061401dc05f000a00ec77687e1011203a4124801b02461e640cf81b68077001401d8735014a) (ReplayFast.packedGroup 6 0x2d1434586c3260a25b46dd8213077a1fc418c8d0108e600a21decca3168a4c144b28bc112ce329418c8d6b058a43841d1d1e91691084e6518b450d16270443382130e02383a0d6c9c119462d1434588671c1d00a64e08ca3168a1a2c982896718c61b0c5da8a9f0f3e0d7c1a383191a02054c4b68dbb12ca2f040d690eb194a0ba4254885700522fe41e981ff05e60ef41c7874107461d221e9cca3168a1a2c982896d1b761b0c7198de9092a084a0d6cca3168a1a2c982896718c6329418c82e90d861dac15d8d010f3e18d454f8153068e070c0d68d5d123d084e6518b450d164c144b28bc1185e25b46dd896718c632944e0831905d21b0c109835d06c20d7c54f83d32ac255cc67e879d07e610f43b58635221a233c0d6443d86320bcc88989bf19961bd21f9cd6b058a0bca1e9c3191a021a2c18c930504260d7c1b0835d068e25945e0896d1b76259c65282e90d860f4c3b582c50c6a4434014c9370386357401443d38d8643ac386899d128a252c1c784a910ba0bcc1f98d6b03fd06b66518b451742259c65282530d861a2c4e0876b035a0b1c680863313264434525421392ce318c71f4143965214c45814131866604c44b38081168e050cae9919882870d246518b45063e04c44b8880507860af44b38cab05ae05241e98d0311320ce4a6492dc826304c46518b45063e27f4540413186920af41998ca3168a0c7c1098b492ba610f46d78f65190e04c41e183c106de280c13a882b0ba624440a18967091e32ac44c85c905ae204c96e819d207d050e6518b4504262d2419995d3087a36bc1a4831f1eca321c09883c104ea0f0c1b78b430ee612f42518a07110a1a1c34e852b167a2cfc581920b162d04c61a482bd116622c4440889905ae0ce496e827b02f602c40a181308947328c5a2821316920cccae9843d190e3d946d78b4306920c7c1b784bd094622c41e08a0304ea211c43982ad00b20682251c349057a226419c92dd04f624e221ec349057a0c7c4c589891322220464b8899100a340c16b877306724b741e183d30782086c0a4826f02de02c4649421396860ccc6518b45063e084c2d8843d16761f642ea85d91652123c3b985311606134c323845795021a1c59f421396860d2415e833319462d1418f84a309862aec1c284cd12ce25944b8848f02e232ac5e088051a060b5c7028d1b07a60f0460a8213015e115a266c19919462d1418f8773097a2cec3ec861b09a62c0c34e8a808987128c0cc833319462d1418f8783168e02044b38773097a2cec3ec861b099e134c3bf8b030fa21a1438b8b3e897b17ec21e44a38692328c5a2831f09461dcc33a8783168e020445883c9053212f4594833319462d1418f84c3167610f42d8851f1ec6039c4438aba8987328c5a2831f1896039c44380fd157512f66518b450a5e2cec29887d91606134c26687650e3e1764656448f891e12f426144c590e60ab2261cca3168a0c7c56a82bd0692259c65582d712e220144b28c2f11322d24ae985c707820f0c96e8149108202c47d544bd95aa128e4b3808119b910f621e8ca3168a2b541a4831f091e1dcc29a85390cea2c5c58184a310fa30bc7b28b490e321c7c8028b3f0cf2459c59e44a3857a0b5c0638c1b0bc1123e56a896712ca02046178b471eca1e0c5a4445781de0ab443b883a887b328c5a285f1023510de31387ea83d310dc5408ca3168a1dcc6be89fd0d0e2cf45a181e9167d10de6518b45080b0c8c54043f7994637ac5a243dd9bd62c5a1edc34d19462d144e0869905520c8c63387730052259c4b6897109da318c6dd880521160fcc1f387fa838b2cf43c68b6282fb1a8c210810301ca0fc41ed83dc821b03c453940d98e1e1d82037c5030a0a0fdc06c8072808f15d4023404b80962a4c0868ab2809701bc0258775080a03842c88c2115762afc3c0902915821ac43d78ac505c62b242e681c300361bf455e410d80de012c3ba8405021a393c3558f07158a2b040528abd02fa1f4c56586fb0f7a253461795951946071483c417d958a2ad455e84c518ee29d44d48ac90fce0d743c68abb0ada33bc4bf89831b7620145e98a1d14a2228c20886c9033a12a2086ca75059e01bc55f8edf159255bc5618ac50faa1f845ef404b880a012c3be406f99f21ddc5598a75152601bc55a86b11e4e2b1455f956f15921e240378ab51e4e2afc67c8a9314ea074455987770d622b14154877b061e1e0c086406f84e210b421e8abd19f22a4c53a8ab30eee10dc0be86ab158a2b0c03781d519cd01be3558ab3159601bc8f4856d19de25fc6dd848e82fb10dc21684050eee1ad4318817d0f162b2a0bec4050eee33e421b842d0d6a18c421e817c886f33e45498a75156610dc3bb443d99f22a4c53a8ab30eee007405284378d4a28f4350956f157d101655b800504e33b7c564410d95662a4c5588fe919b610da025ca7515660cbc54987771dbe2b24025843d0f1a2b2c3f08ac52ade2afc0ea867080973b7c5648a7515660cbc5498271158a55bc55f804b2876101453a832f15262acc76f8ac904e22b14ab78abf06ba2aec02580a528762b2c0ea801508ae10fc0868413157227c4105891b18e62624360915a88af50ec3b8856722fa1e84a3f897707f630bc0868793149e2472025ca75065e2a4c5598edf159209c4562956f157e0aa455d835d0eee))) (q (q (ReplayFast.packedGroup 6 0x249c7518ce110aa2f2430583f71312456c55443f78c1626244c68c631b762ed4a1143f38062001458f43e58f120f7601883db800a390a1dec02b005a0b721d1c01515c10a6e0918b7e840b179c627413183a2257c61e82d5029e1bda059c0b3040900a62938ca3168a2bb420283bd168e2bb46518b4500522cec0988a9f074614d42978b1722722a041ba85a1167a004c6be88b705362aea1e9c32900264d0486d4039840e279c63480d48017321c161803900161fca182c38b060a17cc7b243bd95da0e8c1c58029167612f41d6c34d1d161eec1828d3e871f2e643bf80fd0bc63072145c699045509e6720936c83d3150c7a18c66827f0e848a6407b84f23692014caed150201ec2f88029168e0f6c293402995021e0c3c48ad519462d14576832300f627f44b8880512ca30bc15480290a1a17c45a495d3027e0dbc1e341ad8dea0b2c3f5402987ee00a2055c6d50e1e42a462c828b0f2602ac7d9407b994606b455d802900f62d142958f63165106b65a18ca3168a00a4576852b0a6e2ca458184d303d2259c63181ad168e0e3c5a483d30fb2559c6f38ad4871f00a46518b450a6e2c0c2958b2915da07a44b28c2f0be20e443dc8cfd0df2401459f955f140e05fc1408a80835b00a46518b450a6e2c0c2958b2915da07a44b28bc1063201ec3c187891692147c5338ad480530e8c6518b45035a2aec0148b0300f63d8c2d24301939e19720d6caed162e06b45a3878915aa04c45f68a9e835b56746518b4515da0e4418c8b170be2270456a830105860d340d6877312ce0e3c63188991f290e3e4b38d6518c64d9c3fd430199462d145768319162e2b541a68c67035b16cc54040538cf2201a014c029035a014c5a08b3d167e2d0c3c28b4707ca0e8a037c40900dd014e01481ad16862c5c18080530dc22d02029c053162d0c0602983fb167e2bb46518b4515020c8c3248aed19462d140e181e1153e429c60d919d168e031c4b3835d133506b658b81ad167a1ab41fd85b6835b01ec58b80db168e12f46518b4500522cfc57685f1138219e43b9896718c62d040d6879f18ce1b3c36685670ff63cb46b287d916921e4cae941ad80f62c5c06d8b4716822bb41a688aa805306b403d8b1701b62d1c35384d30052482c59e8aed15022d043878f9f1b260c0436084870ec10c066518b45097a39e44b38c63229622aa0d6c029162e482c59e807b15da328c5a28b43074606b42cc8a81064639e4154896512e230bc402838f06021e2456a95d31b5e0f1c37c81990ce6112430a438f99462d14191920b167a39e44b68c6f03d6081caa785b903a22a7a180cca3168a2bb41918e7912ca30bc6238daf0a4d06b66518b4515da2d0c90591cf167a01ec5d98b29085a17c44e08b47097a1b0c1de87731b76259c4b28c63185e0a7ca908a8080532c5c9058b3d0c9a2bb455d81ad0d4e2d0c0148ef2835b328c5a28aed15760c6458b920b167a01ec5d98b290be227045408ef1168e06b473c8b4312ce25944b884d318c630bc4028143169255cc71487b9262e359437c83010d821b343b085a90532212c0d083c68603328c5a28a8115da2aec18c8b471cf2325c4e08b490e5e2a7c4b38c63262e55cc6528b170b6617c436c879f14960d1c23b92b31ab9050e26987d919d101ee5768ca3168a0eb40a183f3167e0f7459e838f15da16c41d6847323d22d240a183f3167e1a9c2698c7d00f625946178cfd15760fdc58b94d30a2a12c478b80191c560c34183818f01ae0c0228ac6a71f3e2d021eecca307ba2d121f9c47315da47a45a483ad0b6214541f945b988120cfa1f9c4bd19462d143b9867907e62cf20a1cca3168a0eb40a1451b8c1a420a239cb410b72328c5a28b43075a2ca425e851b0a5614c43b98ba3162e2c0c23991ce8a372bb42d8851592ca30bc7b28526875b17545a48aed0b620eb455d8cfd1316325c28a81e91605145625e8ca3168a2f8c54044578ebe18243b043ad95da01ecace8ad502622e6454f4195a28e1dca03dc5b115da328c5a28383032a145404c807b0f9e2d242f7851b0bc901ee28a838319462d1403d87c9075e0eb455d8ad50586115c58184d30c8e2a045dd8b3e88af328c5a2807b0baa169203dc515052202640ca807b0b62328c5a285ef0bfe173459e90a908ad17fe5768ca3168a2d241c185e58bca2aec18c8ca31ade2d122f2caed05220e9c56a813122e62a7a28ac3830b622bb46518b450bb2107c5a4851516860fcc59e8a810646320473c451599462d142d884bd0a2a328c5a28d6f169101ee03d85e5169101ee5408aed19462d1419186f90b6235c434c86930d0e2d0c59e8b3f00f60fca2fcc35d13e60aec981451b8a362d0a2f2c5d90e4e2d022f0c2bb21d1174626986ad0eb917366518b450d262a021eed20b07b916e63c58b488b6f21945a045b399462d1434e86870d262c0c59f920b167916962988b288b231b342544527ab3a2b52181ce7b1a460c0c635451b99462d1428ac699150113360a687fa8987432c31e892a897b328c5a28a8106462bb2251c61f182227ea247c41f1ec511ce9058b3e87e7328c5a28b290a5611cc2988b170dce0fca239cca3168a2ca4295811b0a622c5c0298b02887b4e949f043f39b6e2c0a1e9c3331c1d0ef66518b4512da0e3e6be8a80835b00a41f281ac84270e3c3a140299946) (ReplayFast.packedGroup 6 0xe2c2df89b71aaa26443618805296d047600f801500360074091815701d20d343cc90dd018e1e4401a86f122e2268c197811c82af0414187877d0d6a007c00a801b0246055c0acccb71449055e0828089003a1e6400d8123003e00543b8838b069a055c53f8a85232e52346ce8a530fb5055e00f801d0036048c187877d0d6a02243cc83170096069c0db4105803a1e6400d8123003e079c0828157061e277caa880e9064e0c5c0258c7b116e03848c3826517e2142a0abc01d0f32006c09181e702ae277caa8801f002a03a41a6838b064e32ec1548b5907824a6c3f14157865e041209ec791005104160f3801d0036048c00f8015136612dc08289df061e071c08eca73152e2a8c1c58cba820b00743cc801b014236ca060c0890fc21dec060832d009503063f0877b2316302400f8015003a006c09182e905860e6c7f6810b18c6159c81489c6817b007c00a82e92052003a010c78b15121e2c010806b8f0600c2010c02100d5024e8f38aa101022222035c01b169d008657a801f002a1e340148a71069a222476b91db01d245dc01a401f94220f9404980c1080600c408e8793004218ac01a80bd00d6012c00f810502462d3c6bc8486820b100c01887930c5600d403591c310fe40a412c401f803e03042018031023a1e4c010862b006a04146fa806b009610b409e878d00522d3c9bd91db126104f6010842d023a1e4c0828df5003e01ac0258123169e114c29f411d8182100c01881050f2602843f08a4881871e4c06140c18f26008431580c101871e2494e40c18f2613045b780bd0f260084035804b09c22a2205ec1050489024e00f8d1080431dc4010878f0535008605e806b00960e44060898b1312220463183db0042315415d8cef0622305c2b38124804300841ed8793184200d2010c0050f262c7c035804b072203044c48c63176a030c010898b012635146a4806b00960e440828aa51b5a29ca049c7930125030e3c98771149e2d6c5e88b4f23b6121a060c10500d6007c3c9925b25762d6c5e884ca812730845ad4021800a1e4c58f898918c61e7c3ce83470ace2ed40108c54804b1a2453f4021820a0854406843f0d020cfc8a780e30895007e3c9801f16b61e4c0828b650f2600843c78123020a2a24012801f080600c401a806b247a012c0fa867d15ea4af428983171112262417c8f7b257500963c9802108060fca010c789003e1e4c01881050042006c091960924b22d92010c01f0f1e121c3c984c1006200d4082842f0245007e3c483dd003e008c1fa843f1432141c0638c211ea21abc355802101261e24012409380e2122c3d340259842159c01885ab0f1a0094785401f80d650f481480c10126077497e82330f2a50f43c7801f020a01ac1088f81013202541a2842904d2147432285eb0d560082049c0930f2a00a4082806b0f1e048c3c9804b00e6477c1fe95a109161924063864303861aac55382bb15122d3c18985b505b231849944025820a01ac02581690049024e06087950f1200c4082806b0f1e048ca1e801f0f2601b450c8b9f2a6a037c514850523ae058c5f3811d061e024c1a281bd01861b0432286ab08be03a2061c10500d6048c3c9804b154e0ae40cf40c1a6da041428f8521096250f4214401f820a007c06080c31836143a00fc13d0f2a062c00f818f0a3d041603583e50a2a0414360815702b2482c350889d0c8a0ff41fa899f02b606fc1a2816129d21cb4ad8850482c3055c28a81050d8205641f286a10c8a267c035920b113a0fd40ad81bf068a1e243bb8795026a05820dfc96b076e2faa0b0c18b0182147cacb86050a09056e639841313e2082a0acc1050f2605620abc1050f26055c0acc0350179055e08286c10a2a0f94350889d0c8a0ff42b9826506e2056428241058f261e3c09183f70f1200c43ca8105098212f401441058f1e100c1f28405241628a435083f70a2a04144b593d7008a03dc6c285eb0312063ca14815b124104161f284050d4214540358cb50f960fd43c7920b1452104c4f881bf041631b463989210e963c34213809701260414a14815702c20d12202c4870f261014201803108121e744bb8c2f0a8a1a941fb806b18ae573409144098a8a0fdc202840300621e4c7444405890e1e3c3c984c107ee1e2401890bb08090fde3ca802900d6012c00d81230f260f9460484c10a2a0fdc90586a1004203a4209846b03d6262c6a4840922d62bd2204ca730d36265a1fbc4090f26145400d801d1812048c3ca8029098203a450883f716611456035878107c912f68688b4e890f1e540144473a2d203ba224c1bf24220d12217d0d127550e066ed819e82d351e40cf406b8f2a1e3c035415982d20e02035c06b017904f60ac815d0a0901ae09e87990c7601ac1f282e90f2618c2035c13d00d61aac82c4405969e249c7998e4c85cf2a845a58a831efe2bba09ec13d05ce0854350905882b7267c0ad834485cf02841738c5507ca0cac202917d2b5e475407191de880b01c461a42e7842a04f63c983e500521014050813d18462a9a09ec3e50f261014050862b0f32048c3478db305ce33842e786b50942089c808836b00320e9c09e44058c5600d40918c09098210142048b3105cf130431580350b7e182c173898b1312159c6ef8c630a061e7c1ef83470ade1ada204cc09085d101631581230cea)) (q (ReplayFast.packedGroup 6 0x533c37e846d079e009a049c0910022007c00a8a97033e024c01841058182580400d809100ee41643508eed01d21f4c01880a30a5a28045738a992ade29ea00dc01b1c02030600f8015017b0244008800e81430204a33401b8022006c04880bc8037100c01880770f1a00a42b687d52386024400f89b322ee1dec187801b1dda1e2c01a87a512fa35241dd84e518e9024608280910f5e0282048c10d020a0cbc7278cf9012248f403b8011003e005410c80290182001426f80310fa6048c2da8ec5009633541be410580ee0244082944a821f1304018929d000a248c57f410580220ada060cb1f01231e2c04840a181c20cbc3be80110c0e007c228901905c6461c285409180ee004400f8015024602446108791005216d43c28105006102460918011018202843c88eaf0f0a004400f801500620244082d541000a34fc57440a18182007c00a812300220cbc08680a1006200142658e7f1312318c0828fad20520864574954118e1041600891b88143007c025810d01820054091801100ee100c05080e9043238f47578ec5064a043a060c011065e043467c81050181043e6968b1c821b0474645956b023a100c7888157023a01dc00f8015021a337c67c94b9142a19d43e9804b02462ee44c58989131a23b44728dbb021e512c3c8802902c215a40ac416195d22bfc7cd8a7c82b316d426f8533069e3b140d98833160e04b443686f682af007c00894b9198a0ed208ec11d003e00c40028157198a2c520abccdf02ae0cac0ac8fcd0ef614743e2960482b355a4008930b02af337c3509569003e00c40088157024605640b093c90ace05a43c8925282d31a8428187912589058600f801512ee30bc717879109810566091801f00ee00a42b685b50921055ea5c8cdf14521a84ab48031000a01dc008801f0f1a00a42b6860701d22c6c36187a2823b0044086850d2975043600f8cc48217001403541058022100c141801a81831e143f340bd803e35ea03bc0111db601da052c8b3131643cc1e38c8708760cf2050c7af056d024e3e9800e80ef0044577801f002a00c40028b191506029403b88b1169a024c550831d0142012c196909b1e0e03a45048b4a81432a0c00f801522de2d443528c57001d024ea5c8091205101de0088031000a2c64326801f002a024c052888923ce0cb482c8091154201dc5828a290442132ca3187d5014203a203bc67500221ac472780e900ee0b9a048d0590022007c30380e118f628a404891870eb10296008800516322bbc00f801518c60204550832f0c0e30843be8a2916961ac449780e88127004400f80151dda33e404940a180222cac207864d0f1a00a42728aa1003e00540188081111222c4478851901ce0044577801f002a2a0c8f38f25065a0e0c183401d803628a40088b67003a02840528187154902965438af3003e00541a4831d24624e02050c01100362d9c5a68681003e005445888b51b7651ac26080a1154a02043c280308143007400895a8803b006c5b38a8715e6007c00a87711716007414d82f50d6a0284459888119be3e22050c01f002a3c9466f8aa4803b2a1c579804b062e007c00a801b16ce004400e9013154a0c6c1a5401d803e0054161948a803728a4008801f002a100c018800500361aac00e8af3163a2a1c4e6877d22ee048c050804b02160b0c2b389572b262a92050c0110db9007620180310112006c355801f002a45dc3be8011001e0cac00e4089800a004400f801515d22c6453e821912a631c44be8d4914e2091c025401b880600c40028a290022007c00a801b15d22c6453e8219163a2c6c4a98c7112fa22046a489c314e22a6c0c3804a8037100c51480112b26006a00ec0bd0095006e008801f00362a946e080210faa3bb4025401b8022007c00a801b1b221dea00dc01f002a100c0188081131222240cf8771061e0cb4025810b1b46159c14d80210faa1e2c1694011803a0014044801f002a2ba453e80111536006c091847d1162404c5908c0901490046044801d0f32028400888e28143022400e800514fa26e4574801f002a006c0918b1501420c5c02590591dda19d43f08b21163e030410c8b1d00521bac71e81688183007400280891dda1f84590801b003e0054574834d02460e2cab5879116361bac361948c81430074002808914fa2ba4050804b003a001458a801b003e00541a6812307163bb43f08b2119760aa458d83c1163e55ac3c888af163a3f6401440a181120074002801b003e0054574834d02460e2c67c87e1164232ec76b8b1b2ad62c72044c0890fc21dec19780890fc21dec00e8c090142007c00a8a73154a2a5c060914b12fa352453889f88183007c00a801d011230240508a97154a1f8464f8bd127aa29cc3bd830f0eee1b045ee80c1147e31fc4fc40898036048c00f8015020a04740ab808901e2056425b810d0d362a9c3c882a9134a006c091850d003e005400e834d071600a451f85bf136e264440283c1061e3c1c8048161154905a637d816183de3d82044c159020a007c00d8123096e05840448a7e82c3007c00a801d02ae006c091811d020a07540448a9c82b3308408e4157823a006c091801f002a3084512411d820a006c091801d003e005408e81590abd04760748157020a022400f8015003a006c091838b069a0474014816114fe32ec5964161869a) (ReplayFast.packedGroup 6 0x956203814082ab09540aa43318dc25492197ce9505350cb6749810a8657492c089432789b6056a192d28d07450c6ea6f8112862731e40b042f592c6007a178d28707450b9e866801e85c748ec07442d3a69a0e8a15cd39305350ade74b829a854f2e4c08542a19736041214bc3d70bb50a56275815a850f1e149a84283953636dc54c4277955a044c18f8afa84d312cc5208733052a0c3212cc67f0cb506c60d88c2a80634db40184249850e0c32000c00107b1091e0008a2c839700040e542458002125a11fc001097508960008224846b000450d423380024462110c00117ad086600088ac8423000419b420f80022e9a105c001278107be0008fc683cf000410741d5800249320e4c001170d071e00092b8837f000481b41bd80024a9a0dbc00126ed06a60008d5c834f000486c419f800249f20cec001236d066e000909c83170004806418780023be20bdc001151905a60008b5282c300044ec415b80022be20acc0010fd1055e000833082830004563412380022dda08ec0010fc9044e0008b7c821f0004587410d80022cd2085c001164504160008aaa81ff000435c40e980022da2069c00116bd030600086ba817b00045c440a380021e2c39a8b5316fa2c8c14d8579013a14cc5878fa116d21e4c57091191a7e0e2c1a68c71093e1c1c2d885fb0b7a25f44bb89830c7a3d8c6a48897100a21cc11293c1078a378c19c409d80022e0a048c9b90a5626f2047c5510aae05ec6d34089955a15b45504079811e0cfc613850680ef07e47248e13093a1c2a035cfe525c5012e0008b7d15c62d84a838a8e806700045c78ac68063034c062402180024c3200fc00116e100760008afd15e62bdc5598af9268a328200dc78917010056949829a80233dd435f400586ea3002000c0c1020a0014019801b012201dc00f878d005203a4000801d002218ac90586a1181e104c3e98f4f00620fd44d9815b0d82476c45894090a5a2a740898aea8023007c00a801b012200cc074804b00222a5c53c8af10626282403540118036024401980e9009651340088aa314e6042c035401180360244002801f002a00cc008878d01d201dc025944d070a00a466d834900423f2483683c114fe113c54289a1054e0a8427287830062465c2b68e77240e56dc311845c8043007c00a88b1010201aa00ec0010036024400f8015006603a45528af317162a1c79282f51961000600d8091000a007c00a80330f1a03a4014810509da012c03b864d0f0600c49938fbb136615b4040819f0a5a22c4a26800107da5362002c01d000a193407f8091003e00cc00d8015011200c43c280e90c9a28e457a4005803a03fc03b9477003a006c04880e901821e3401480210d42365425f80310e42001457a402181fe006c493878b0f1a00a400e80ff003601dc3c1810e803b008400e91f28043024400e8a97003e005400d809c803b007c00a80330096007401080bc803b03fc00e8079014618ac07f850d0022303c350896b27ae108c0868029022600c42ef8443145214042cf85a30f5a53a43334113803e0054019804b06220d241c2809119b6006c03b80810ada156c44488b128f233444f480e9033641b47b781ab0352075c178884d106a3e1a086c01b00221e347e54079814603fc00d809115522a645528c0f14e601e400d8077003e00543c287d309823e6c091407981221a844b593d7084606fc607801b00221f9c03c86ff012a52b49b68297154d028e05180911546006c554803300965134539810b00621e140488aa6821700cc025801f002a0e1404889b31975028e07f8091003e00cc66d804b002a0d24188810b0146007408982d7018e0432089c0330096007c00a877110fa30bc5e08da32b8e0a6a086c07701fe00cc02587710a0a568428385670802108c755851d01ce16c4a5a829b0f060504018410b803603a4019804b0622007c00a8349070a03fc00d80770ee23c9445988af1102352461789c31b462614336829a81ff024400f803319b6012c00d80152bfe03fc1c2944d02163c9c074810d154a2d6422a8a86821b006c082810b01d23c9c06095ff01fe13b43c6802900d60006019804b00ee0244a26801f002a0e1466d801b0ee226cc2b68c29183e0e042ad8ed728f225f400080af033a2a1444083bb09ce245a085c0910066012c06081052bfe03fca26801f002a0e143c6802919b6006c03b80110fa600c499389b30ada3c840748113223e031c5438a850a0e1a3c30f827681ff00cc0258a7901222a5c00d8af7020a2bcc1248683006208d45788be901fd0416060810502162ba2082c0c10f1a00a403580058066012c00f8015070a006c0488077000a15b45908a9b223e29f2019c0910022007c00a800f021600ca051c01b01d1024e55389c3151100ce04980a30066004482c8221089a2e92051c23f0065024e00d8091003e50d498a40338036024400f8015020a416477680e9012603043c680290fa600c40198aa5150e0bd418e8a0916b100ce03b80310ada00442658091003e26cc00a801b01d20cb46388983100a00cc9ce8a9d14fe028c154831d07923c840cc80c7244500ce03b856d003e00546388977117225fc6dd897d1bbe19d4272852d1066154c2a881c9025604b408682bd117a189431387eb0fde177401991550ac9043603b856d012229cc54c86af1546))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2643c4909f1d6206740ca81dd1532515456741dd800a02643c4909f1d62067429c8194833f0bdc3b9419d9d6216d44e2939b15de2d2c56b8aa102b206741a4877312ce25944b88899185e201419d939f078604b42a78841102a3b520cacaef15ae06540cecb4b0d222c120b2c099033d05660ac8aee820f2bbc67e8abc81b7056c1d781412afe21f204cc783020e067404c80db217e166417e901102ca037c37440db8b32140c85f8789174a39a406f83d708521ba420792fa813306743c2809903ba0c8400f4099a13e1f7c2cc80db09a618740d281a30dd2115497d8099096a11120eec785003e067485f80df0dd24bec1a380c70f1200147ed8eb121824e745968b010d22150a0e0ca9d0b7e03b20cec1070b32067485f84a10a062e9473483d70032035c10191ab051a0ae41c481dd03810ae6083819d01fa16642818ba507ae12847348019217e035c1018309061e46ac1d380c7000a0e640d3837905710e6667280c117d50de6609851f017a16c43b98c3107310cbe0e18e44833b00143c481a70f0a06742cc850307de42fc08390a7000a1e2406382b901ae427c2d9898b192e2a9c19780bd1c4a1dca197c20723564a2c3988d2325aa19aa15ccaaf15fa0ae45b195cf065e2b920cec19d030d08c61d892e2833b0de408385990f1210fc85f84430a06035c06f863f07fa06748ef81c1046246ac1dc81a323b90de60028789213e1e141bc898b0b6d0de64938c9716621dcc29894ee820f1e0c2cc80050956041c3ef878901b6134c30e81a503461ba497d850306f237e412e826507de42fc253876301ae29040e041078f0a007c2cc81070a0a12ac063842e820f1e1400f8ee30f0a00140008599154e1e2466d909f0b66262c4408505018e3d5408344ab8f0a007c255878516ea00143c28599154e14143c4800519b61f7c00080c701be1ba497d83471bf2150c16b867510fa1d7c61793648957061c3c285990a0a031c00280010f12336c2558aaf15fa2c4c5bd8ae50d2e4f3a255c5990f123fa400284ab0a06141406380010b26110c1fe86751b8639fc92d85b1000e135ca4c851e8b27336c0008927154e164c56e44ab8f0a12aa2cfd4752ba112ae2cc84ab16ea001400084430cea427c6e185ac8957001400089270ee625946178b750b5a427a197c32f279d10be002880d00022dd4553878919b63fa456e842f1316220464b82d706924f4c5d08af0885f4aec009c4ab24b5001600285a1002505665ab838b15ad006e9b88ade800b1e143c185cb030e1e6407088b7217e457400281c3227210bc2cf81db0a0e0f7c1f7815902364db46098b4f0b4a2d8c00d95ad178600522d2cfe5247a497462741598f123fa2002c0050b4a05622e5c785227216644b181868b933d9457a45b796ea16ce59885e7136d16b64d38b308b570384a9e45a58dc636da2d0c5a12271168e64b81bc862f0c5c5cb815a8b2b16d46b8438d81660342109c38d0425164e9b485428b1f16a4485458b8d4610848bf458987421c1c0fd8cb28af302046e445738ae204f22b7c4e911fe1faa2b4c0810a81157e8a887b7006e1ee22a2c41f28221d322a0c3a30a7f1e4c00f452f810a1722296c13d003d149e24383a28a331c0c4f24515883e4852155c7030555144e29981688a1f1e4c54a4045808a4d8a279c78b003d13ae3c983a289c31b2425444db8d0619fc0bd44cf8812203203dcb6f00f62b72265c11316d62de413b8c94898311d421f8490887b134c356843c888b134c3b18261056905963ef87b1217e140c0b28ba519ca0b6c2698445290d12fe8bc8d930032133caa58760897b00648bc9050881f140c250801922f2103c531905121be0a4470d44bb86524e4225bc0fd187d12ce34f94491f650b2616488f4895b01c4036844c893f183c3af440f8d3e298a206c40d081e01ca24bc0b109fd05765ce83f5173a44e42448453263205740ef803089232e9430c8f62891b0ca4a128068890b0fd4321427984f2147a01cc32917320a448b980fd1c2a00e21d7c10502820004699419b820a066c0bd412991ca2264419812929f50dceade8373024e2e621b9c7830f1656f400f83af012e0264394848506e6122e1708e5887635404545869d16190ebeade83af29ea006419490ae875f1e2c00f83b10f9a0ebc3c1878b090a0dcc85a41278efe1ca47e68126890b00d45b9447d807e259c6319575261d112e256844a88eb1de4a8142839542041429a8539050511ae26f902d22510c5e5ca8141062e05ea232c0fd174a11947b14467840e291222fc74108ea1d1a148d17305222e6222ec1a5081e1852158c5410561000e15f8002811f1db404744038d3e100a22ac5450bdd114e2a285aa88a315143cb444f8a8a17aa226c5450b59112e2a2846680531654014442f8b2600a2213c5cb0051103e2c78028881b162c01444098b1200a2203c023084645fa202c3911205000e00189e285db2ff41764315862a1782201c6d5081907c61d081f087ef008c63943f3813238221f6c56d2b090c7e18f8bbe87cb543408543dda9c6044a1edd3cd01a50f6695f8140878b17a40c243bb856e343a048c09102c10ede23c866480d30ca403443b5890a12321c0c02f13250df694b810c86eb4adc0894311862235fa1b8c02d142d0d2e35184f2868b0bf473643378e2e42a208cc1190219) (ReplayFast.packedGroup 6 0x2a8c557808b043e2a949d78aad134a0e640008a930ee616244b3896518c6145c6178aa7027a44a489f8257152e33ac067848087330014552821f27aa2abc55189a5155a03f41d78a971d6215c43b98a4712ce25b44b286cf18c624d46178c11087633ac4fd408b873213cc1cc810b020a022c06991f707ca05ec00281410536044c0b083e887cb0014087811302c203f40bd83af0d2a15c44a3815a81170e6408280d3011600140a0829b022605840bd832703aa27da045c0050732042c0868529021e1a9c26e829b0226193439a83e50e1e04f46c985710b7e022c0b681c90b5e44a21f4c1d513ee056a1f2c399003d0f5e0408adc84c71f6438b878b0d4e134c32387650eba176413189550c250f4e3b989670102200458f439987320ee658d8b1f000a2c9454d8a7d0d26116c4004399800a0e646ec8537077247dc5888b07136a099c53d43b9800a14ac1cc8dd900422cb44de8a7f04cf1a4c0e8826712ce32946318cab09ee230411d910f2a7612041c085f6875f109c28f43998a5614dc54e91f715310e362138bb286fb00145b94379800a2bc45b0803517690d6e7d08b1e863348f44af8a88841b0a4410691728607137c73342cd8b7e2c02077c8370e8603bc16642eb9ebe10dc47340058f060012144cbbd0991041e1048535020d0a0e38790a8841f444c503420996322ba46b38ab68373217c17540058f0a0012017c02f005600b46eb89a4800b001400f405595de2d340498a82800b00149978785003e1e1402a40db894a0122035c2bd069206e46814069a70e2b6c552889b0f7209d49cf405596ea2bd403487df00d61b8c06d80550f12001410782090a5614dc1818b31050619d417384d30ba21d9caea8289096e0062104c06901b601ac37187df087a0bcc2454093864623e202ac6e3000a360434f84bf09420152035c789213e024c0028209163e137c91e806b12ce2a9c76a8adc84131e2484f80db000a2c7c10482f397320ca423242098b66262c64b852b030d024e06d80690f1208241798af505fa0bdc971896716b632ac0498adc85e7036c10487890071082657a909f0f1249bc00281f996362b4458a8a7d0d26439a0cfce690411036e3c2801f0f0a036a094cc2f17820444aab8c870876557c71682f30dea07e432b86550ca610cc1764111985e2f0421d811081b72dd45618af500d2036c18b86e3033e427c3c48fe90fbe00140948cdb27c61dcc33a8b1f09be14dc1818d4d2aae262c44088bd0ca219147a28ada86071be42e88b0a825301a406d83170dc6067c3c493e30ee619d437784d081b72b0c06d83190529036e0cf923d0f123fa406d8005213e0c0c1f284df1baa04a2181c30312cd067e3c48fe901b601a45ba87df000a067c371869f1b523064a038515052e2fba190ccdb00023fb218ed1130221067e84f800504520a5456187350632067c18c864d12ce25946178bc108760c0c3b5811086072c7c26f951511cd087e8348aa2822343a444d40db8f0a0c5c5ba821f00d2036c3c48fe90dc61f7c002811109a61ab42e887670df2575414c82892aae00644c884b5100a0c9c5138db4843f01a406d800500ab1b8c3ef8e5909a6174425991790b3a015206dcb75000a1e2484f80db254a061e1be8b2c81b7259461789af1cfd01a63c2801f0f0a1e2497c81870606036c10f830907a601a437683f923750c0e3c28789030e087c06d83091fd22dd418b93010f72262c6a48c9727be490c18143098d465472181ca87258e30cc4fe413ba5b62b14545813b16cd083e0028b1e830f061c3c2820e850f0a1c1818725083d0c0e143889519350a1e2109051050d0ae60d080a8851b0f1c6b183c28313117c0c441598e8618f425486f707d229a2098cba112ce32ac652863d026221646b581591be1087e3c280db0f12087c009c01316e90a0e1418adc850f107c5d942839d6246b2009cb5b15ba179c0de8965185e004c2e4426fa622007a10fc01f041f001498840db8f0a036a102c529021507761d3820f0e461094181419d8a5204320cac3191c09062610f874682cb17c45034109a12a2c3206dc2e7000b1e14002801e81330e2c1a482bd05aa471443e8299185e43b43b040058f06001404c80db152e2bf43c481091599036e06d81890dc636dc3c481650312026484f856301b61b8c00280991d62065443e89650ee60b4c33a8f5b1a05065604c81950b6a30bc143419582122b5a0b2c0db02ca0626002809909b208fa0b2c6e3000a0264141412b8256516206dc78301b505661ad86f681b71e2406d800501324b4a06dc1870f12001404c945f000a02643c4909f1b823ac427680db131626244c88881192e22644028129057a0e2c1a48d0325ba4e7c16b833904de209c9f5882a82532b6473c8a7681b7001404c80db0f1204a484f815902ca1e1410241659d622d2c56b8f651316325c3b98ba10cf22d448fb8b4c82b33ac42d885b517664e6c5778b4b15ae2a840ac8b4d0cf2187c3b989671132239c2a792dc8253026408d40db8132036c2b1829a81b71e240b28005213e06540ad810501b60c740bd40db800a04141d182bd02b60d2404c81690a1a13b406d8ba501fa3d8c258844f0312480406382d70fea21f206dc5b502b60e8c1c58105069239fc0a080db131626244c894b51a9204a440280af071a3f242394195800a)) (q (ReplayFast.packedGroup 6 0x29e44d08fa114fe13943598a750cd63e7c103841b0236062406b847f05a2142a017c6cd0d9e19343b9896712ca25c464b8ca518c632ac4728081185e2014120802f0b3612a42408879109220f4044835d04a233bc21d83930ada1d0c2e08d71093205440d0909682a3074469d82d50b0a1db42ac40898d9e1b343b9896718c609042cd887910b625945e08c2f12da31bc6558a7900060c540444137800a014c57d804b00fb0014ad1405d800a277403e805c81131b3c3b9896718c60904366859b10f20abc2b2885b095225945e08c2f12da31bc65581d10006088c0338bcd03da1e6c3a184e90b822112001c1d104e60abc1118003040101f60a8815305b901762c7858680a7001409b8a93155e2a8c4d28aad004213b453986931cf2259c4b6896518c636ec61780890d863404027879f02a6014c98b8de919fa17d45054053800a2ab46808a731cf2259c63186c30f3e054c4d28aaf009e25946179151178225b46dd8899194a1a4c02985f10af643bc72f800f0dea23bc4618253143a38d2029c1530d86014c3b586232226056441f886b114223dc2c1805d045e0d9c1cd807d1e3502260449092837304f401a41a787360c72044caa314e639e44b28c2f0d2604dc557864d152e167ca3a80890876001c28a826d113504de557813700422a8c5398aa7000a13b455689a5027a013e68086c31742259c631879f02a62594617868b110621842b08575009e23bc2409561087618f2027cba112da31bc6dd8967194a1a2c12982a50c721d241458439009d04de55181370d2629ca09bc13718aa3702044c0050ee625946178aa10e8a25bc48c8aad011216d42ca8c4f18ce258428d83bf144104de002877312ce318c55681370f3e00145568c55136504de0028aad0ee6259401a81370279062626986a7051d04de6178a9715522abc326843b026e2a642988a9d000e128400c826d0f26226c1c58a94826f2abc17e87930381014e0a98635221a094c3fd402180a600840cd4053804213cc02982470042034c082810b00a6048c09b897d0312121c0d34189800a137c0fe8113020a1b0c0c488811bbe30940dc41fd800a044c08283652a8e05ea0dcc00502261b0c082817b03a23ebca9d8380826f001408986c3227e04da0c4c36303a63cfa0acc7430a3232bc3f84137800a044c95a852681df137c1754021877200849548021200e376409b8021200e14d40774137800a0dd4010c0210771036e61e8461008302c42e185588043014c0108aa31d620102045c8d109523044657808d10ae189c7c181fc8083091c0028b610ee60de44b3402180a6008405e80411b6256f4758877312ce318c04585710816340457b408b800a36c426f8b7916d62bec30f90f9117d010600280bd1b663ac43b9896712da259464b8ca5126a30bc67a804101165564aa88afc8117318c4608af716f62d9c28b861f1822236a020c005017a36cc758877312ce329467a8965185e25b449a895b16f22e045b5808b185a1ee430f955f18220e441ca80db0261008602981372b7a0624002853700420104588413780a604dc0ac8189848e001475887730a6e259c63181892ab2340457383272ae20e320c4c52b15ee2ccc084840b0719056600281371d62193402989dd06362de45c08afb0ee6259c4b28ca5195613dc6178bc1063e55840ac8ac929220aec8b58bcd190e3f0c31e80870902216c3d581fe82b300145b98399050e4ee209bceb1000a2ab40298aa91a0215c42958bff15390216042901f0311022e00280bd0ee6259c6528cf512ca30bc4b689351956256c5bc8b8116d630b43dc8b8d0f6e187c09b8d530302126c0ac81b91f8a22a2029c00500a6022c0ad80a3003d014e04580531ca5099e00292b080a7014c1f4808b00a637648034053800a022c1338b1915362c6c592809d06b62c9c6d8878b23ee15b401a805316390d6e0028b25163226e41ad8b1d0cf21dcc4b3896d12ca318c49a8c2f118239948b689fb0e8a2ba21adc35b0139099e04592a9000a022c803853516aa03be4e282671505022e04580ef0335022e1fc80ef0116034c074861f0216041421784ef09fa22ec43e82d903a205ea217c3f9011603bc06980e9021604140bd861f03a2411c449892509e222ea1fcc0ef07f1103e2b8848687f3041415e854087a715fc2c640cd86ca16040668f2081df03bc54d808b07d22c6c58e80050cf20f4c59243e99bb22a6a10fc36518ce05442a140ef81163f94077821f1b6215c43c580352b7a3764403421f800a3b44077c0ef16c6022c10f8fe507d10de6631808106f20fbe3c98ad887d300145b089c90a562cb46ec877312ce325c63183e9157e1cbc57843e9800a2d8407e8af108160eba1f2c005277103be0458fe50116087c1f280ef1bb20fa45b6861f13c21dcc4b38ca518c613dc97f88c10476120440b88e705820e047de863687d33764045877312ce25b44b28c97194a318c49a8c2f19ea23041338a870c3e145c60888db14f103be0028b8116d6001430f867913ba14346ec877312ce25b44b28ca509ee24d46178bc118220fa447384df09c6206c2138f6315922f3407743e9800a187c60882bb01b62b2407e8afb08760eba1f2c21f1bb2022c1cc83e50cf24a621f2c77312ce329467a826701910e66002802081b7001430f89dd151e4b7c06d421f800a) (ReplayFast.packedGroup 6 0x141bd41738d9e164202cc173073900366318cef176a11ec4b28971185e201475c8e272abe1d0c31e8901108e1b4402c82b8800700345ad80031fca00140068b6115461dcc4b3808107dd054673081fb039504de3b980c18182259a098c6cd0af6201a06dc57d0b6a139c2aa860108c214e4144400d80060034a1c86790f16036c01a878f136625e206dc0051da20032060c0812b1d021e33c877312ca30bc4b689351aa6259c28b861f194a318c0248971100a021c1b783951aca344c14640878cf2187c6088d530946021c1b088792732319a024c6cf0f3e094c31a40418cf21dcc4b28c2f12da24d44b3802106ae3412010cc63210a19e430f8c110a2e27ec40790c2801b00340208049000654144b38fe50102008489a8c63010232ac65281d114b61e4c56640498082012428740a78ee6259461780cf09020d846824049801a2abc00193d51fca2a943b9896d126a25946178c1128a229cc4b38ca5088e25c44028dbb134a0ccc54b89b302720e2c2a58d65137d01060068003154e00d418c400d800a000c5b5861f17024b7c5478aad13ba3f94a8283dd12ce25b44b28ca5195624d461790471aa630441be804116f200344ad8a651942330c4e58d71079a06040248131115101060028b6b151e4b7c8238479155a1cd43fb800513ba01047cc891480d700141954053857a3112001c00300d6014c12382f70e2e0542035c00300a6091c0a182f680a7014c00195bd0ee6259c040878b0539014e0028ed1000501061a8888480070084029800300822d8c0028b811742259c652868b1a02159c3618a911f5e04dc4af4041808204f4002806b00a6000c0e082110ee6259c6319109194a1cd401084ed253a2d3c465922b1cca15ec2b288c316b61dcc4b38ca51512074429c8e3480d70704020800300a617c409e800504221dcc4b38c632212329439a802109da4a7496088cb2456292c23b875a80bb001457d8ae31f2201aa020c00300a600842768041038208443b98883039a259c6528c630482442405386c31bda158402e848101b62a0a053c77312de24644b28c2f12ce07344e48b4b095215b42da859523b6146439c937480bb158402e404b8abe1d1a020c1c100061cd4025892700a6008406080a72ab20102053c0030e6a012c060892703820734029877312ce318c884824112ca2f04617888313922a145838b5b090214c4596800727ae029c55f94a503e2444c31e41cd8d9215d440340418ee6259c6319109048225945e08c2f12da36ec65288830be213b43618d0100ba37b42ba84a9090221d4020853101b60ac453f8741000e4f5c28c80a7179a29d206dccbf0ee6259c6528ded12ca30bc4b68c6f11ca07444af827313ae1da43b5886d01b618f2020c77312ce318c1208ca51bda120465f8965185e25b463788e515121adc0e8895f07c209cc3b4876b10da118470c80411879070600280030e6a078a053c4a1243a092a044c5bf12ce25946318c2f048244243cf829f09c20d6202ec68b00b9012e21685f100061cd4029802109da0844078804b00ba085456c405d8ee6259c6319109048225b46dd8ca5110655643618d011bda15d42cd84a90aca21e446f88c3098e38d43f8874903a20aaa025c005000608443b98965185e25b46378883085a2d8454792df00965584154843b0dea08ac405804c809700145b0800304221dcc4b38ca500a62a3c5b992df12ca30bc472889919561cd4078802109da012c1ee8faf1e761da43b586230c420f7c61e80c7029e142c2b3917d04860da4044889f08da20f47a9404b800a277421685f10d8a1b1c053805d0ed61db415d83eb0c6e2b241e7828723f61542001c0050006012c5b18b8100a62a4457e81b928a502be5778abd07220942019c033057638441ae8bb512f6446c4be8977015e35240bfcc2f072233f43dc8c8702fe14443f9404b800a000c029804b16c22a1457881c1176a25f44c18881192e20143b98487039907b61c885f8839b2bc456c9347273e086c68141c1800a06e45b0404b8006012c0dc813d090e26cc3cf85a312f904de3b581368097001457d8053090e012a0dec42701ed05e6002927082b300147d84153890e501204ccae70e5e2ad2017c96509ca16fc4224003800a014c0018b6116ba2d8c0178af1176a25f464b877305ee026405cd1f7023502660028b6115e22ed44bb8c2f18c62d7404c80b881a301640e682a3109e0b741e482c10342410406840b9965a02e41a24099936e08549a3402f800a2d745b089c90c9a1b0401a802f0cea0bdc7d08b2d09ca16fc08d84d315e2497c04c815308f611bc72b8cee81332bc454281cd01320fba0a9c5bf09ca284c36882410aee24ec4bb8c8f12861c24422402f800a2d8401a8a8508b60fba001c05300060adc017413787be409c61e402f800a2e045488b7508b605e2001c053004200bc09b8003048e1a4c17b8a79176a25f464b8a79037a3e8453f85bf1aaa44d20a8d0050235000e32684ed0ee6259c04095c5100e15dc3b98967194a37b42ba8c631182166c43c885b090212a45da8965178230bc4b68c6f11ca32ac0e8895f000609cc3b4886d179a338c3a180b10b8244546b84089800a053c4ee859b090221c4452874f06d202c49c683410f7209ec117402f80a6008427686c1026e00d40178675048e1a4c17b862d0e1e))) (q (q (ReplayFast.packedGroup 6 0x37c2b3800f03a226cc6338675059a33340e180bb05550b3656d8685159d057e34282dc8257003c0e8847502560a9400781d108ea04ac9d8812b001e074423a91930256003c0e884750d5a134c0af412b83a2037c2b382cd1e922abc5728ccd038604ac5ba42cd801e074423a8097059a078c7bb82fb11923e4c15e84df210207f41a480eb81d60f0c1e082d30d0e3dca169c4df057a1dcc2a1896712ca032c76a8f5f185e189c3f78840859b003c06f8567012e0b3455289b318ce1a1c53942cd8a1a074421685f101520af404083531b323334790898912fa26040e1802d02564d442e185c116ca0b0604089892b3e1bd447d883906a60af47c3853b103211ac313856e82571ab467640df812e037c0958fdb248e05e4234808105c6259c4c4877304f338447b28685059904ae06f809703a218ac39a812b134a2abc7bb8aa5152a2a6454b868507161dcc445896712e235942ba822b98c620145d7914a8257037c0958b6d1e922b9458980810d0a085a095c0df012e09e40f182fb210223240fe81cb057a1a143b9896712ca2264617822b0256192cacf8f650a9e04b417586f484f3037c13c82f10557060c040896729f21dca13cc9b3012e003c0e88505018e130466d8fe905ae3c8443e8c43185e225c73f85490a8e49ec3b78adb135a2b341e28ab0833314dc7c940df801e074423a80df2762037c00781d108ea025c8c981d108ea1ab4269815f033223220afc1d102be2f1419388b126220e2c89786d50e26276a06fc00f03a211d4269809701be2abc7bb8a9515362a5c4d98571071634fc160855a81bf07440078475012e037c5b68f4915ca2c9c57e82058ae2222c3438a9081bf074400780970152037c0ccc2bd08ea1ab426982fb210207f47c9834909be03ac9cf83c30532066430a837d0daa1c4c22b40eb916622bc64b88bd185e1dcc3278dae81bf003c04b81d101520af423a89b30102259c4c4877301be16c47b287b715e62ba4327846a81bf1ab42698615034a1bcc13c94e91c6e01ca054c1d108ea232456d8ad1136615c4633868714ed025e24380a90556044c08283a301020a6c00780df040a0744075809713120af40b0869f02b60e2c6d789ef0df2070c68e8668840b044c08283a30102222425083af14ce0502075c11307460204458829b0d3e134c1698567081a056c119838b225e1be414c951881bf0aac08281d1015203ac155810f0152074434f800f037a037c102810c81d745e408983a301022624458888906a60a6c34f864d0e6a40c408691d902820e6c78d8a3501d6056caab8c87182a146a169c4d3022602044c488b10536056c1c58f6524060b062d8907085570aac00780a903a20b0472c80df8ffa102405a85051f6652cc06f84308583482c09e93108557003c05481d10d3e06f20f3c7730a561a1c53f400d801a259a054c48701522db47a4829b026f2abc572808112ce2bf40498a90815302a429640cd822602044c488b106a60af40ad80cd071636bc2a583c3190e1c1c19e40a9815204dc72c81370152003c0e884d30d5a079c152c2671f25079e9d889b303a22f1404088b113120c9c1c58f651b5e0f042d886f9053211748f5415f81022f1209bc00f026e109c7b181e6826f424c0078427027a0b043b980bf16ca0a943438eb6817f2b3456d809314ed02a600780a9053614fc089815b020a058420483a3057a0e2c7d389868153003c0e8847501522db47a48aaf16261a1409b40a9890e003c0e884750be218ac39a80a9004a3f6c0bc896701022b3456d800d15a502a6007840903a2141421380c71ec6336c7f480a9017e057c5528a7317762a4a0afc1bf1366336c2a1867529d20e2205fc6f302be1d5a054c409087e109c28280bf0a3d00963b9802505c614c4a7b400f8556003c054834103a1003e05481d1063a02a40e8920b20020744054920b05fa0744054920b0ffa003c08e869f023630641f984d528d21be486886c109664f82007c0a906560744054920b001e121c1694341863e2d3a195c09d23ee394a18fcc59133e3eda18ec09d062b1c7472940a9801e1504007831503a218ac39a80a9063a2d345508f3515ae2bbc541835d0d0e103c633431d8e6a074431583150a6a02a20f3c27b03cd02a654d8f9313722c6458e8ae914fa0d74049868712ce25c46338c63100a15f42bd85fd122602a4509431b9f26020456843199c8614d4abc4043954e4af40218af4862b003c0e883150f260bd66c582f4862b2b7436a8db705a50bf629c81ca85bb0a9455a42c187ae259a158ca190f7d074600184f30e6a000c14d810501a6044c0b0815b039207420e9c7510c2907462a082bd01020e2c45889890f7644bc3dc89ef0a96280c13a81d103a61312157c56902250aae0078540854b020444485790ca628d2002c00509950a8e00284ac82bb00140ae429f800a114214ec00508a50a3e002844c84ef001413b40a3800a028a146c00514090a2e0029186851300144ad427b800a5242139c00514d908ce002823284db00145fd4253800a55c2125c005225908be00294d684570014a764223800a461210dc00525e108560028416842300149d541e7800a079a0e3c005038d08060029396837f00140df41ff800a4d220fec0051f2107ee0028e0283c700144ee411d800a0472089c0050225072e0028b108383) (ReplayFast.packedGroup 6 0x1dcc10f896712ca318c6558c2f178244240169151179a04920b3c57109be1dcc441896712ca30e46318c2f178206cc0819151179a1d0a0afc71d0211055e81881570df24b820abc4210d4634840be852482931c741d84137a1de1d0c84884a882570aec0408eb4824b220c0e68a2a822b04f45b240fb8102218a016c02b005a338c4d440859746259c63182410cfe07348848965185e25b449a8c6f1b76239465586fb194256d444187b7030226f425484810b3615944538743107a32fc429915114ae07dc13e808509d209640eb876b0c4a0b5416c84610f363d4a046c8a70109012e650867f0df635c40c08ba312ce318c8848965185e25b449a8dbb1956441411d80fb05760e8460b8825009607d404640fb935203ec081d109220a08ec25440fb8302229c487852f0749021633f86fb194235c42e183a50b4e07cc0428e21086a197a07bc9fd17462a1a025c67f0df64544025407b8f1601ea075c4271ec5037e3c78b7a819b003c5549609019903462e3839f0f7503365b38adf15161a1c22d404b8952204402540bb85f602d6650901a81432b64a9f8ad6801f003c0cd8eb1001d027e0508540804b318c84790f50945003e01284f3001d0096012809f00c6003a02ecc63225200c2012c02503a211d402e809f801e3b4c007802503a2027c38b869f066e30647bc80650322312a04fc00f004a1f643c789b30baa56f43c58db103a23a1c66d80b505ce1ab47968c4d0ace0a8c0d28cd10386027a05ac00f0baa1f643c78e87076626cc0e88475016a14742148ce529fa0a5421f85070cea159c063825b180902a62b68b18804b003c3c58025265d027e3798e6b00e5018e3c5931080bb003c3c590b4804b0744007878b05e900661818a9b162a2ba44dc8ab700ba0aec2df81850d660e444408cfd036a3cbc7ce400f8032003c01281d1063e09ba029c1fd136e3bda018c31b1535003e00c81d1004a003c0298157241628a403181a30061018e3fe869f22f23bec0d286f3124201cca74825f1756127ca59405383a2009400c800f0d3e482c05a84851f660fdc07a84bf01ae068c9004031812a482c34f8a29006231b420940318d3e2484031805280330744012800f006200642eb80950d3e47dc0d180fb0a8a148c04f8a290376045485490a302ce074c30b401983a21a7c60c9179003212bc6469031288a52b40e8869f01521b941ff8f508153074404bc69f0ec20a5c6d440318d3e306401880950a29014e34f8fb301761d5a018c69f18320064a569179016a115c07b402580a614fc04b800f006202a40bc8fdb248e0b8c70885f1004a0d744b3896512e2318c6558c2f100a09046778bb5077a10ecaaf80cf0aea211c15c8480815300c404b800f03a211d49d88475232611d41cc847525421cd423a83270be218ac054840b18ca079a054c327162a29f400680928063003c22c80308133040c1d4830680d31b04403403180a656340298c550062025c00781d100d2273417d8af316122a1c1ae8be30d3a319c64b85670ae2094458e84c1258d01a60188053012e003c0e8807d0be2026403485710c520d74633853729ed02661c4824301521e4c57a835d01321a143b98c6712ce25942ba8cab185e0ef4aaf80a681530e2405a8ba51ec603f4260879304d2107c3018605056502664da8ab507220d7404c8c97024a06143b985670ca610aa018c03118aa014a018c00f03a211d43568053012e02a44e682fb163a2bcc543857109be102c4f58977158222e407e8c3f00320e9c290830d1ec610641498203050a16c422b85530de6047c01840a980a601f40e8800f012e11d402985f100d202a43b986872b8502a62b8896718c6073a034cae9137229f41ae86870126319c4b3896512e215d46558c2f100a557c21d80d1014d017657489b90e5e2ada029c097001e1cd402e805302260584082829b01d20e8c15e808106a62224458898902b636bc1c589ef0e0e0f044db824d019e043443982ad0942082a029c05316da04dc7a4405380ba05b404b80a900d2078c7bb82fb210207f415e80cd03961a143b9896712ca32ac44c8f5f185e340c029822f2b3e192c0d5812d148503360348f77015242041a482bd03fa0bec0f18097001e074423a8f9309be03aa034c0a9012e003c0e8862b0e6a26cc03489a5154a2a5c1c580cd15321a143b9888b12ce25c46b2857518c620145d793b6819b0e2c0e884d30d5a11d454d857122523d844c186f9154e201436a89db078101a6054805d02da025c00781d10c5602044b389890ee601a406684a104f20b8a066c08111623fa406689cd15e62b04128888103d90336040896702be1dca034c081131226cc2f881d10e6a10b423a8069019a14342df8f65064d01a60408989116201a457940cd8102262415e959f0c96174c47e853b0ae244a4790897d130200ac16040a980ba025c00788c9152a26b456680a9059a11a43b98c9709423fa4128405d812e003c2f881d100ba044c0b08105053603a41d182bd01020d4c45889890382056c066838b1eca10ec6d7810b130e27bc90183c1049a007c06381c302920a6450184810daa475c1358575045a27a202ec0970256037c7a48f7705f6072c34288c90ee6259c4b28cab113230bcacf864b2102017421d878681bf04ac06f856705562a9454a8a990d0a222c54b42ab8256)) (q (ReplayFast.packedGroup 6 0x1763d9803100463ac4007877300ce325c4ea92db04a100de0188eb1006e00ac34b8ab502562b3a015c03119b61ecc7f4802306ba3ac43b98543192e00ac1284037801e2b140958ade806300dc03a807b00621e3c8c9403180ea00dc018802306ba3ac4007805d035501ee0078031004600dc03a90b706ba3ac40338699007e04644d0808880eb00dc0008eb10006482c03a807b0f1e491a03dc0751d62000c000920b001e03ec4b3823080eb3ac40018001241600c4007807b006e003c0c040378062008c1ae8eb1000600040078037011a027c0578699076201d454840bb9f9a3d8a057c77318ce259c2b88e4700b9027e04680310002003c0338f710761023601b8001001e3dc408440379d62000c000800f241600dc0d2808110c61e3cac640379d62000c000920b0062003c01b807b8762019e011835d1d621dcc633896712ca25c42bb8c63195630bc4029109077a152c025d561024900de75880030002482c00783b1001e275475880010062008c1ae877318ce325c2b6825116a20e0c0cf4031806e012c018817d0d320324018804b006e05f434c8a7c806300dc02584871d621dcc4b38081047a00c2025cdb10096019c34c84871522003cae040679b62003c0a9404b806e008c1ae8eb10ee6319c4b38081090e03ac10040379d62000c000800f24160ec475884871b62008c1ae877312ce325c6558081077a2b94128813d0bcd008e0078af700461a6453c40239d621dcc4b380811fbd00162ba8577090222440da4001800a13cc000401d8f1e0172002c0011da60004ade8eb10f1e03340028adb0102259c07b4005800256f4758878f001e01ea000c0010536003c09180e90df6056c00289891b5e1502002c2af0209000600780050002000c315801d1e922abc5b68b7b13c22bf4565867f233a0d7415d896712da25944b8817118ce019c10f8c631b7624d45e0880522122ed420e86c9001a15942548e4910a21d0c0eb81f5179e3e0a00ec0050002027c2f881c701760074011803715d214ac02540378046007400280010176071c001862b013e17c401b89cd163a2b0496382bb01171cbc49e88811a92032c0f68d0b010b05fc457403786ba000437d867f233a00ec65080851ae2319c4b3896d07220e4c2bf858118c632ac6dd893513521594254881f176a214401b86591f06055479c404b8002003c5798ab31fa62ba433f857902ce012a00ec02309da001400080bb038e000c04f85f1003a02144e68ac10e5e24f464b80c70ee6306ca72408586ba000433f919d00763284633896712da25944b8839118c624d46178805135202bc3648bb48047001400081c7001e04ea00ec005000202ec0e3800f15e62bdc559801d0cfe4af40b6813c800b003c0028f49155e2db45bd8afd01824672006c8a3082205342544005801e003401182fb05123e4c002826704ee003c80d8ca121023ddc8ce896d126a16c41c1867f01fa0c34827852280473ac400682e9001e022c011817d010a1dcca9182a6810b022c0be809f0be24a844b38c63221225c44028965185e25b449a8dbb1956325c37d867f19421edc193835d19de2ed4aaf83bd08f602bc675810311b600dc042408b801e26941508aa5152e2aa48048a9b0ee600ec650839312ce25b44b28c631b7624d4617910519d6022a011c00d013e008c07b896712da25944b88c9718c636ec6178805221202344e68af3163a2a1c128835d0a96441408182a90d32234428c8caf0e8d02364b38c63221225c44028965185e25b449a8dbb19560ba42f886fb0cfe3284046835d19de2ed41de847b015e23446758caf010b30447c18084811b003c4b38c6322122594617896d126a31bc6dd80f105d217c44d88a7915d208ec081808d01d502161b88f388047003c5b39243001e2bdc0068b21013e259c631840b01d50036007800d04ee0bec80d8ca100fa07f2006ceb1001e00345548aa5154e2a5c650838b0a1d003627682e9013e17c47588023010a0d7400680f712ce25b44b2897118c632ac49a8c2f100a44246778bb5077a11ec0578b2f2702022426640af86ba152cab086fb0cfe029c05787fb05520f9a006ceb1000618ac0078b67166600349214085801e03c40118eb1000618ac04f85f115e62bdc7088085099d02be05387fb043e1dac15f825918222162011ceb10045027e007823f015e044c0b0810502b6072409180e90df6027c0a081d5080a24f421580c709ea159c282810a813f003c11f80af05d205a4089815b020a062c04f40af801e08fc75881af015e02ee007827b017502be007823f1d6206bc0e3813b01ee259c4b28c9718c632ac6179109005a49840578e650b7a04dc8a895611565071e0078aa528ea328455441af82363ac4007823f004606bc0ddcf971e6906be758800f035e0a84804853c835f003c98f81af1d62003c3b9896712da325c6318dbb1226073c88486c9037627145778ec716323e0c6b8849311b506ee3b9896718c614f400781c71fa5008e001800f1ec616c401181d105120012011cf63174a12c42488ce5004606ea0e8c003001e20342b391670cea35c46338fd306ba40220e7c00f16a22bdc8788b20838f43c482541c189e6071a0ddc00f01fe3d420dac869103906ae4b3803e834b259c0cdc3b10ee506461cf90c283032ccc2988b0c82fb003c85b416d8576) (ReplayFast.packedGroup 6 0xc401b8fe90032003c5b68b2715ca2bf4565861f0cf20d34161846b0ee6259c4b289711aca3294631889913562f04402804906720cec0d88eac801f00c401b8fe90032003c01689cd00ea2bca016c031006e003c7f480190a1a19e43b9896712da25946528c63126a30bc5e08cf5210a5144016802500f601dc0218ab2801f3fa456d89ad159a2ac433c800f0ee64d54140896712da25946b28935185e4444251407787360b0c6178bc11be643a4643807680f72adc94182c3041d01de8898824806300c401bcf0105f619e430f80191f263d2446481e30ee6259c4b68965194a24d4617959f182242040fe837d006e46841f1813d09be06445fa81ad11cd00de0018f0105f619e43b98965185e0df4650861f12da24d4608959f12e220144b38c39194a3e4c0f19141027a137c0c880cf17ea239c3a1882b12760b2c3f786d307c6016c88689ba806300640188b5916c62bc456c89c9268e00ce58d8fe519421dcc445896712e235942bf822a806300c42f88019006e2db459389e115ca2bf433c8033111615cc01a4037803200dc4e68adb15e64e1c03acb1d1fca010e1a687731116259c4b289711aca15fc6318c2f100a42147b28daf0a9630dc1e04037806217c433c877312ce329428b8cf5006e010a033c88b0c51010e30f86790ee625b449a8965185e51444b38ca518c6012467a851700622b3405380ea8067187c33c877312ce329497f88070ae200ca01bc041037200ce33c877312ce329430f8c6300922594403879f23420d5c52583e30902120c1644031803206ec00c92ab0032487c7f2950512ce329467a896512da24d400c83251fc2318c8428c2f004a010483b4023842214d410a401980320bec4648f491ee6008413881ff250900667f2877312ca2f0401095ad00423f943b98967194a33d44b28bc1185e226463180190a1a39fc0118033005a00c4560937f069a152471840239fca008a019cfe512ce329467a8965185e25b449a8adb14ee2b64566851728a2111c053403193622bcc0208af0805b06440208abf245a0e6c005402b881244e2011c4090a060f7c09e8035247a256200cc0030a1a008401595051fca259c4b6896512de325c6528c6311ca24d4617891919ea00b400c8ec315b62ac45728a7715ae2b6439a864b0a2e111c72f8c291ace15b42da89fb02960514011402d9fca54144b38ca519ea25945e0896d126a318c016803116da2b2c5ab81c515220eec30f82c30262423c2238d5117b212a424e839680633f94a828967194a33d44b28bc1185e25b449a803116b22a1404d8abe8063318c8428031169a2b040ec8131211e43d416190e90b7628aa018cc63210a0094541809b157900b67f2950512ce329467a8965185e25b449a8adb15622b9453b8ad715b2111c72f916d13f615f46338361159900ae17d88c91e923c0479a827103fe19e43b9896712ca30bc5e087b921ea002a00cc77312ca30bc00c8b6316964bd455f40198ee6259c6528cf512ca2f04617896d126a00641aa835700562db4565823f16ae187c16187350262054447385650b3613a44a48076805701045a685b503b1008e06d8950804300041068c7a80331dcc633896712da25942b68577126a30bc5a689c516ae00845a5400f9d862b6c4d68ae515b21cd40434003859e00060008219000205ec00184eb001e0004091815b020a044c0408f568007007c000ceb10002003c55480030d3229ca001c77312ca30bc4b88805000229cc00c87930005006600095bd155e003c5548a971eee03b409c89b30f6a484a001caa7000300640008f930006099a00ec5351e69000e00c80011f2600dc1f240018002006400e878f1e91000600c802304e20aec758800f2036000c000920b03961a5c3b98971100a25945e08967113232ac840862b0c9a232414681fb069241b4a888d02803b006400e402380323ac40018001241605e4000801d01763d2200ec07d001e086a00cc033003a0064031919280330074019803100463ac40be8043003222c44c4825507221ee439e912e8033010c00e803302fa00c40118eb1000618ac000864d18c632ac6778bb522121b2439b802b0ae20062015c02d06ba09541c883110616020c27d87fa803b003c01b83b1006e00ac019803100460d74758877312ce019c00e8db080cf003cac6805c806f0004758871d000500ae01b80330062008c75880030c560004326806700561a5c57f8ab5136a0aec1c8808a80cf0004019803100463ac400186a32062108437c866f03d6019c184855c80cf0aeca50402b805600dc033848680571ecc01b803300623ac4001800100563fa434b831d06122ad45678081064100de0198eb100060004007815e806701ec3c78033006e3ac400180012416491a019c0371d62000c000920b0062008c03a80430cea1a5c55a89b505760e444f781c30c8a1b04019404380ea00c4758877300ce259c64b8cab005a04f4021403780f61e3c04280371d62000c000920b0062008c1ae8b1315961a5c15d81e8810b01ec01b800f01bd01ee0008eb10006482c00783b1004600c47588cdb06ba07a202ecb7b13c22c4c5658ae50d2e219a01bceb100060004905800f006e121c1d8805c80eb1ecc018802306ba3ac4001862b0002193400789d525b62b1412882bb127a06144408d491be23e7468580b30109)))) (q (q (q (ReplayFast.packedGroup 6 0xfc4b38c631b622f14a1a8cd9064d006e21680330032003c6d88049003603dc4b38c63011a024c2b8878b261d024e04d8b1c811b00cc00d80f712da31bc4b38c6300322b6c4d68acd15a22ac453b867f19d6441469b81f506ee022e254888e80372d9c56f801b15164a1456240198002022c019808d29e61dcc4b38c6300d244e400c94f0811b022c03483fb011a03dc4b38c63101a00042b3917d29fe4c3a046c08b00662d9c56f8af71d0630ec445408b806602f4043c77312ce318c04093c8810744e4000407b8ee63194960406f95be222c57b406980d23cd400782fd037e012403540698066003c034806f29e61dcc4b28bc11ca600046d8815d010e4ffa037c03300d2003c01b8fe1248625945e0808b00f6479a034c033001e36c4a82896718c6019e9e480a10ada2d44577892f169500ce007878b00660df2024c38f000100ce0338041001e00cc03380690cea1e2c23a808300924a82034c0670066003c3c5811b0002003c6d8815d00923f82033c00f0f1601bc85a8093011a01bc00780690306003c6d882f1013615c4033409b94fa2adc9b5928481270004007808d00de00cc1708e871cb10236000806f0066003c3c58db10ee625945e0808b1ca6057417f8b4e8117021408d408780020ca463d88b701c2077c14591170a120fd407a4085a41e0002037c033001e1e2c356806f08ea4c44041c4d30fb236c42ea9567189a0ed40b1828e80df00cc007878b1b621dcc4b3896518c62f0403791e71c1630a2037c0010d5a0ca471b93a5284a04cc1a38223225230a40378b1880f714d49e2832480ef1a1c5b240339fca085c019800f0f16318c01a8db115ba201c8a5825280eb259c631938e80d3000401d87d90baa2e7428e83b319c900ee00080e118f622dc13291d68067003c3c58035006300046549138801f00c417d8f4903fa02d401888c9001e00cc0df8f491f2614ac77b908105f63dcc04981bb12ca30bc6d7837d0df248cc1f280010d5a134c43283310c8a1d841f881df056a0a140728248806700c40078089037d00c6007807b006200cc5b689e115ca2bf45bd867f10ce222c565857101122c9a019c03100f600cc4e68adb16ce218407b4033806201ec007862b006600ec1c58ca113aa3a04042403b935a2b7c33f8ca1039a00ec1c980a680672b344d88af710c22e8a018c07b001e00c45b68ae501062bf40448205164d00c639a807b001e01a47f4803115b62bcc5608077069a0b0c0198b1d225204444bb4033858611d4584873502222a1c4b28be2806301a47f4807b001e00cc03a808b069a1cd43158031012629d453e82c3225204a44bb407580d23fa4019808d011500ce00080691fd201ec007809b013e00cc03a87730cea021c4bb914b18e21b042b384852a3e0cfa019c62b0daa36dc0208773006625b44d489b5134231bc67d409f95ba01a455889ad01363fa403d800f0daa36dc05f8a7700822b3c4b28bbb05020484617876b0eda0b1416382ed0e0e10ec4e7409b80d23fa4045cacd15660b0c8504069800201ec007806915b62bcc03b808b163a15c4295888b165e19d4246408b95e611d4543804121ce222c5978567098101a603d806915ea022c03a80931511022e034808b011a2bd2045c06900f6003c0458add07da01d43b9809329f211d454140758716259c4b2897100ea318c6178805229631c432581912b3e450423d8e1881172bd4034c0010e6a01ec007862b0daa01a4045808d00621dcc049867514fa191410681e680630e2c1a6896712e201d463188052252452c63889b90061023603d89ad15a202fc53b857109be259c4b28c970d0e319c4038c39185e0d7c1b0864b0876557c05385d3008e11e44218497025d022e56689b115d229e412984df0d0e319c403877306aa0d5c4b38965192e284c61780470c960644acf812d066a03bc37a408985c2000203dc07b18b5021e6178bc12aae2bd43298add032a2b0a03dc115027a01ec3438f1e80f7003c31585e700f502161c5803281072b2c7f482c317762a42040d3ad000101ee56e89d100662bd203bcadb15e64e1c1d68b4c80d30004170800e803300049d3952f00d2006407f406980e21b7c16d800101fe4eea024c6871511010e0bb8a8a808353e4584869d150d006600083fb101a006460d403792d2000200cca6b0ace01a2007c00f00320bec7a48f010cf21dcc4b28c2f00a6056200cc00f00322ce494f801916c62db433c877312ce32945728afd111625945e0856700022db433c861f01c256b4285832f2625006600c8b5915e22b644e493471fca00ce65087731116259c4b8807518c620148a58031a282009623d8a128033003c00c89cd15b62bcc9c38b2f1fca0d343b9888b0086259c4b28075060a318c6179085229626dc36687fa8033003c30f86790ee6259c4b6896512e232946318935185e201467a804928a200c45e28041004a00dc06884a3003201d45744031800219e43b98965185e187c4b6893528a2259c6528c63009233d44b88805001e00cc0208025006e03442518357006101d61c58d64806f2bac595834d0716152c0b24033800219e43b98965185e187c4b6893512ce3294631804919ea003c5698acd1c4e128c1b08031a75a319a016c5b9000100662c0908c801f00c400c80371fd2003c5ac8b6315e22b644e48032801f) (ReplayFast.packedGroup 6 0x53d2017c79305cd006600189b914fa2c9c58d802f009d002624380078012001c5cb8019001a14dc007804921720c8c53d401180220002004c0070032003c0038009172d00360068ae880a319fc8f0402fa6a629f200bc0170235007629b826d1625006e00080d501e6045a00cc001000e0c3c13940119e820a449458e1501fa31a400d400fa36214ac193800d864629f2005c0010522123a004c00105222e6470a8f62800f002c769800b000e406c00481cb1e9223247b98019210207f46b682a912ca30bc8658c4f192e0292004c00b1e922324006800924161a8c007827103fe0b0c1528421149a40c2007c00d0012002c003901b1e923dcc34c920b02ae0e62004c00b000e406c7a488c9001a3c045d08965185e2f0400c800f04e207fc5dc8a35136e1be40f580091ded003e00680190016001c80d8f01174225946178f491ee2014a003c00b001a001c028837c800f002c00781cb0332002c46490811e923c0400781cb0d221dcc4b28c2f001a004400c80531dca09c4003829e803304f4005837c80233d247b28f350b6a0562007c00b001a00440078f928023002c00680110032026c1be4011a3ee01aa007c01d0452099a005c011001e0204017879f00161e2c705402f80060044006800b1b62003c1b9878b15860ec41278add15ea0e141618773069a222c6b2896712ca25c46318899178220147ca83390676346c756854d05de305445d848110d208e2008c001001a002c008800f0d3e1c5c19b802f1ca6511c72c82f324223de2017c001001a004434f80bb0ffa01cc07191d70002002c6d8801102ba046a005c00f0016019c0cd896718c601d401791290bda003c00580670336259c03a802f0ae20ec40378c3909be06cc03c4075801e002c09e82e680cf00440068051053e0044007800b001a1a7c03d81bd1cb100fe08e8909176d002e007800b010e0ec4018401388760492005c001001e021c00883b10ee625c44028965178230bc64b896700ea0dfc1948fe9007e004c03389b72aae39fc62791510e76170c052800b1599021e03a8011001a014414f408192fa325c0cd407580ea04f400783b10ee6259c6318081261d01d6000800d00221a7c05d87fd00e6038c03a407990c20bc203ac0290a09014634f80bb18b202b414140398e2e049c7bc4011801e0bdc008803500ea1dca019c8b7000100463c58011001e249c3b9896718c604f49e485670ae2020c017c9b90065004600780111cb200443c5800f248e003c09e801105ee1cd4006864d08d202043b98965185e06444b38c63005e499a008c00d0f161cd409e800f0c9a00447f482f70ee6259c4b2897118c622646178bc1100a0a5401c89e115ca2d8c5488acb22960d34367805105863ab44388339182a440a01cd5571cfe321c21d85b10a36147c13f827501ce0be412583c0802300043c580390019001e000870f000e4e9c25086db097a108c03c823705a20042009c00d0c9a2dec0098ade80f7003c729405d8ae202a201fc05d15f9004e0098ac4803700045cc9173040e019406a818c80270b0c0d3400f801a003c009920b003636c43c5847d001a1c74009401b801a004c905803f00364c4201fc01b053e0034009800f00361a8c21094a3206212d4905838d0441006e00680132416003c09e801b007e259c631809100660c9c66c8bc48037003400986a32416003c21090310cde1be490e801b0b16198c3609565047e4cec6ce832480cf092c1ec4013801e019c3c5800f0026019e123807a8027003c043801300ce259c4b28c63185e4f2404a813c80cf1dcc85b832d1742493a009c00d00263fa400784211766304c9b180e7032619d414a921d07b61dcc004896712ca07ac6318bc122ae52f44978ab08027003c04380a100ce00d400982470126201a033c0a1010e003c00682470ee6259c4b28c63185e4f2403382870129021e0078247010d02860078247027a01ee705807a80672c9c0198ad0811b091c403403390c22c82007c00d001e050c05a800d0066023400784d323ee4c443608fe90daa028404980b30f39028636d86d50d8211742d88327178a452c6aa80a081774e9400040b5801e00348fb80af00664c42059c80712fa25dc15b8c97185e26dc0c340af89a61a9c38780d91f3e0624a56847080670034007808d01360a7c015402d89a61a9c905809f0ec21be48bc81a3016600b42b38032805b0004016861503b616c4057915c816700040d1917d0b56185403985b1031e05ac057c3470f3e5234050c97d16c6325c00a409f800203849fd91d6805700ac000409b8002134c353809b01b2089c130825f0351026e00093a70db502561298571164e2b44adf8b148127094c2b881f9164d0236000800d001e134c353832900ae119c04a81a329ea03e41c18e15022e185406a856708360d2c7cf8669006a1be4019c8070ffe0ada00cc00124161a9c00c401b9ee2003200cc0e10652119c4f3400f817200360068ed3001d003600d80191cb200cc00d94f3001e36c400c877312ce318c006857126f101a600080ff09190036034800f0baa00cc00c801b29e61dcc4b8880512da36ec4b38c6314fa02340078db10d32073400c806915d22c744dc8ad122960d34154888b211600341e48567281a3e0a046c0190066003c6d88b6716421a1c2b8806e803700cc00c800f0036)) (q (ReplayFast.packedGroup 6 0x30bc009402d805a2bf2019c77312ca30bc5598acb06c210ec0254023800e0034000800f002e016c315804716f5008612b8ae913722c8455b8a7d163a0d84364808b1a6d00665cb80010be200342b885750aee094c3cd89b916422adc53e82a7260a1b2c15489710b5220144258058802f0204034400f801a001c0078009002e008c010857116421e3c00c40298f1e51ba00ec43b06c245440924017801e00040068007002a02040298f4101fa01cc04c83ab00ca107c2918425003a0852007c001001a001c024850523ae159c01f803301860082000c11b0002003c00b8314801f005c004805d001e0084011c00d0186001a010c00d172e023200bc009002e01dc08d4017801e2e5c0068007048e01e43b9400f8002005c0008007006600fc08d806d0112014c10381e48003046c006800700021e3c11f40018002003c5cb800d0042262c64b80f723060152000c00f001201740068007002a02147a08001047e0e0c0228793068e4c042154021801a4cec2ae83910f72412c29a8ec6801f003c0068049006e01dc0108505172e1a0407f80290ace201c3608060801f001c007878f001a008a007c00d000e0084061800e80030834000407b85e6000203bc15d000101ce14880008007000c1b9406fa7ba0002036cc7b000101ae5cc800080c34eec000405f83520002029d173000101260708000808b0b7c000404185ca000201fc36b000100d60f08000802b0ca4000400d801a1e3c003400f800203842828b970ace291a006c00700fa001c006800f002a2c4c01a853700b62c9a00ac001001e001c0068a29002a19d4020804500020034003800f002a19d405d803f0de61b9406e93090c820ac472940158002003c003800d1452005434f8035008b012402994471cb2000434f8c19080e151402293d701aa1c6ca568d2b0de6025a029c0010d3e4e941c3404980021a7c19484bb21ee1b9402484be802b00240078007001a18ac39a803500a6016c5cb877312ca2f04617896d126a011c57489b914fa2bfc55b8b1d002a10ec09f81f5235e2f643b582c70601016e00080e1173a0e241fe91c080a700040078007001a0ca41708e59041a0d0c7a040358012003c006811b00020574729401580be2ba2007c0072b1a001c006801509a6016c004800f006e18ac39a805300c200d202dc001001e1ab405d834b1c6e43fc03980dd229e04d422491a700b641d462e80c480b7000487f8e1f20e900d65cb903d00b614ac01a81e7165d01868fb806080cf06840ba816f069d018600380530f2601dc5444035800615c426f80070666259c64b8c3918c623940d9913f225233ac12b803480b729f43438b1c80a7002400a800d000e003c5cb80370c561cd43b9896712ca318c617805300b644fc02386c1015e4c4202dcae9156e419458a4053801a001c0078b970ee625945e08c2f001200dc31587350a1a47dc0238ae914fa2adc58e843b072204fc5ec864b00d60a02023c0030ee6259c4728c631872325c003833309be15c40d9913f2252095c0168ceb006b284c023847908de13fc7a980b11e3900b6001896718c644fc894825709be15c461c81b312ca30bc4728c97000e0ccc5598af3006a254409f864b00b6170c3a188a106cd0056006803700cd003e0008e3709750036003807d001a00549d08015001a0bdc0078b970ee625c44028965185e259c63180530be2001c004821d0ae215dc129857513722c6c55b9317087616a4240839119fa212c3dc81a119e10056000800d05ee003c5cb877312ce318c0378006801f0034029803b005e001a006c053000e0ccc216800900f62e5c016800d13c22d8c15b801515fa2c9c4b3896d09be15c42958c6311ca24d4810880719d601d4366817316da0eec2d488c70c3e210c20a88e707a2023a006cb97085a1cd400691f7001e01d40368806801f2e5c2b8825314fa2c6c55b8b151cf20e442b5400d80022e5c7f29505001a003c4b3896d12ca325c523850d194a31bc49a8c2f178233d40308af1150a2d6455f91c7087604fc325839121c2455c035c5d3058e576a030cb9718ce095c4728c390d9a00d421d836102e6128c40492c7150e226c02690870f7100d60018257000e0ccc5748af3156623bc26f813f0c9625440a781450b8613fc2ab83b70e8500b6000807b01c201ac00080e100f62e5c02984d3000e1a9c04f94d3010645f42cb8061261202bc3b0876703b600d48bc86110c0a00b408080f30706065a035cb97000e54144b38c6300d501ee0048053000e013c03d8081001e464a040c001065245cc7a080fd01324732007c00d1fca003c19392a1012254144038c6706c2259c4b6896504ae24d4617843b09464a02006cfe50ae2094c2ba89b914fa2c6c0068b1d26aa208c053407b800231ec45b826506da0b6a03ac6c1015e00d2036c06d0a5646ca036ca7d0d262c6a027c04f0001014e0298e530012014c00080e1000e14145ce8489053a4c24200806d14bd014e003805316c600544b38c6300ea487a029c00900a601ec05c805d172e3f94a828a4718ce259c4b6896504ae329449a8c2f19ea082408392a90a6a170c99d8b4d06c2128a03dc05301722e5c003950500f3259c6318075800201be070806b8a0a159c10e405380a6019a027c6a7009d019e18c800680a700041949053000d013e02b80498752) (ReplayFast.packedGroup 5 0x56c0098c711a7e028c4be85bf02f63524086800b0415005e00083a3002e0a6c074801d02b60e2c6d7898b131235246a28c631132004c00c810d0002056c007801702f6082c03b802109421c4a00ec0010746003c00b829b02f6056c1c5801d021a26dc4c58d490112082a00ec001003e005c36a86f9001e01dc1c48071006a1f5c010805f04ba1afca9c801c8043005c36a8389006a1f5c7da8071001e1304280804104ba0b4435f801d8896147200cc001001200341a6862b0e6a1b546db817b021e11043b58c7122963e5419d81470049005e00b8001001205ec00c85f10746056c069829b003a002c086803b021627b4004800d0002043426e80e90cfa187c14d83d302b6208c1d18021046634fc63887050b8e25f44bf89770c1a07bc5fa88d9059620a411a846307c60f52010c00100120034074867d0c3e0a6c1e9810d10464d542c084a90042171c2e2874280430034004800101d219f430f829b07a64d542c08481197e043426e8f651316262427c8ddf1a8a07bc82393570596009c2318820803b0024000815b01d205ec411838b069a050418b820b0dae22246a48705113222cc5378e308033004c00080090746056c14d816907da04f200bc7930027000400f400f800214b2006c00102c100260008112800f1a7c387840310ca0a5c334400180020df43c9800680030024000800f001a00f2004c001001a091c01b83b0800300042f88019002e007400980090a560c4c5748ab7260a259c4b68c631b7629f48a18de9092a14c47a3401d802e00645cb8030802f001c00b80090a56390a004c0190012003c58a91b10ae2201a00cc00f0002001c00c801d00b6018c003800f253e344200ec007001a00a400cc0190012003c0038b970ee6259461787930b590066007801700fe001a00bc03b0001004e007800d216d003e006800f002e05240038001001e01ec243801300b600345cb88070ee6159c2b885750aee094c4b3896d12ca25c44dc8b21156e29f46318dbb185e201415491431bd21e7c25c849506be12a400e82130baa41c41e34017801a0064003800d0002003c00b801300b62e5c403877312ca30bc243857116421e3c010401380260004007871d000e016c017401d95d226e455b801d164d004e0068013003301440214013800e1e3c003800d0002003c00b805b003204245cb877312ca30bc009853700432ba455b8b1d120e2c9a00cc007085a1e3c009c007001a00040078017090e016c5cb801918ce1dcc4b68c6f0042137c4b38c39036625c440288e504ae17c401186c9006600b41b085650b52202c425804d00ce49940098b6d1a6e2a42009c77312ca))) (q (q (ReplayFast.packedGroup 4 0x7d418b84db02b60a6c0ea86fb0d7a57c2003c001003e1e2c0028001053603a4003810b0df6002a003c089000d002e0048001003e04f43c985710465001e00180010381001600180010245000e000800300160014003801e80070004279800100060a6c002815b001e007c18b80150b82170c3c980010012000c0ad8141000a042c00785710016193439a83a3044a08cc638851b12fa352473040158002002408585711a7e13aa001c001000a042c001810f033a00040028003021e005400580390022007a00ac0010a26042a001c001002a000c0ad800500160274131801705350056684800a80070024000815b000a042c005801f0006028c03a810f033a0046000801500d6077400840178002002400586a7002a013c23380570746068c00d8d9d0836392a002c001003e002c055800109e6000400f879300020024006801700560a6c0ad80d307460d341c580190282089418b801d021a16fc6cf90651a7e3554310862313121b3c44c8004803b00241c58083237a3fb200cc03b002f000429f8001001205a414d815b07460fb40048001002e0c5c0a0829b02b60e8c1c5834d0372452ca4689771dca091200bc00100120e8c0b4829b02b60ba40c58d3f1aaa15b40dc400b800213cc000801f0f260004004800f05360e8c00b810b0ae2) (ReplayFast.packedGroup 3 0x444c07381eb023e02dc261806f046a042c1e580d70189001e0048001000e0a6c1d1800b02b60e2c09e8011021633644bb8c2f136e003a005c001074605a4005810f002214cc08540118112000a005c0090002001c0b4829b0006482c09e810b0b6a056c66c809d12ee40c461786f919a5000e3c58793000600240028001000e0e8c14d80d30d86091c0bd800b021e04f40ad838b125e0d34154897f12ee32ec6dd8c2f062e34544db8169001f0044086400b800a0024003800107460a6c069817b027a056c1c5892f069a25dc65d8c2f062e26dc7b8810c800f000c0048001000e06dc3c78001000a03a4003814102f6)) (q (ReplayFast.packedGroup 1 0x14004800d00020e8c001817b0536001c0a082250736056c18b834d055245bc0f8903b116622c4457822d1a92318c44c8c2f235e346c8708e31190e) (ReplayFast.packedGroup 0 0x987930f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h84 h96 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z3956,Z924,Z924⟩,Z1742,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1130 7),(R Z4039 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨Z516,Z3733,Z516,Z516⟩,⟨Z1356,Z4103,Z1356,Z1356⟩,Z2161,Z2814⟩,⟨⟨(R u7 Z706 7),Z3878,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1533 u96 96),Z4167,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2348,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z3972,Z972,Z972⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3599,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1172,Z4055,Z1172,Z1172⟩,Z1979,Z2675⟩,⟨⟨Z581,Z3773,Z581,Z581⟩,⟨Z1390,Z4119,Z1390,Z1390⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2843⟩,⟨⟨(R Z761 u12 12),(R Z3905 u84 84),(R Z761 u12 12),(R Z761 u12 12)⟩,Z1552,Z2372,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),(R Z3990 u96 96),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1822,Z2586⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1226 57),Z4071,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2023,Z2753⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1454 u61 61),(R Z4135 u53 53),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 (R Z2248 u12 12) 44),(R Z2881 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3921,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1609 u64 64),Z2396,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),(R Z4006 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1875 u5 5) u53 53),Z2626⟩,⟨⟨(R u76 Z463 76),Z3691,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2786⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1497,Z4151,Z1497,Z1497⟩,(R u125 Z2318 125),Z2908⟩,⟨⟨Z889,Z3937,Z889,Z889⟩,Z1696,Z2421,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z3960,Z942,Z942⟩,Z1746,Z2469⟩,⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),(R (R Z4043 u53 53) u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨(R u76 Z555 76),Z3743,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4107,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2168 u105 105) u122 122),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1537,Z2356,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3408,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z3976,Z976,Z976⟩,Z1795,(R Z2511 u53 53)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1181,Z4059,Z1181,Z1181⟩,(R u71 Z1994 71),Z2681⟩,⟨⟨Z590,Z3778,Z590,Z590⟩,⟨(R u76 Z1404 76),Z4123,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u44 Z2225 44),Z2849⟩,⟨⟨(R u1 Z795 1),Z3909,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2378,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1831,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z427,Z3645,Z427,Z427⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2034,Z2767⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1482,Z4139,Z1482,Z1482⟩,Z2280,(R Z2885 u64 64)⟩,⟨⟨Z852,Z3925,Z852,Z852⟩,(R Z1613 u64 64),Z2404,Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1103 70),Z4010,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨Z1322,(R Z4091 u96 96),Z1322,Z1322⟩,(R u57 Z2083 57),Z2793⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1505,Z4155,Z1505,Z1505⟩,Z2330,(R u57 Z2926 57)⟩,⟨⟨(R Z897 u84 84),Z3942,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1710,Z2431,(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z949 u84 84),Z3964,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1760,Z2477⟩,⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),(R Z4047 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨(R u76 Z565 76),Z3754,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1376,Z4111,Z1376,Z1376⟩,(R u44 Z2177 44),Z2834⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1541,Z2360,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1031,(R Z3982 u84 84),Z1031,Z1031⟩,Z1803,Z2560⟩,⟨⟨(R u1 Z373 1),Z3615,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1189,Z4063,Z1189,Z1189⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨(R Z602 u5 5),Z3786,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1423 u84 84) u96 96),(R Z4127 u53 53),(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R u44 Z2231 44),Z2856⟩,⟨⟨(R u1 Z804 1),(R Z3913 u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,Z2382,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1841,Z2598⟩,⟨⟨(R Z443 u12 12),Z3656,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1270,Z4079,Z1270,Z1270⟩,Z2051,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z651 6),Z3828,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1487,Z4143,Z1487,Z1487⟩,(R Z2297 u61 61),Z2893⟩,⟨⟨Z860,(R Z3929 u53 53),Z860,Z860⟩,(R u1 Z1653 1),Z2412,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),Z4014,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R Z498 u12 12),Z3718,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1343,(R Z4095 u96 96),Z1343,Z1343⟩,(R u44 Z2121 44),Z2800⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1516,(R Z4159 u53 53),Z1516,Z1516⟩,Z2335,Z3052⟩,⟨⟨Z903,Z3948,Z903,Z903⟩,Z1722,Z2435,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z3968,Z962,Z962⟩,Z1774,Z2485⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4051,Z1163,Z1163⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3762,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1382,Z4115,Z1382,Z1382⟩,(R Z2196 u59 59),Z2838⟩,⟨⟨Z739,Z3899,Z739,Z739⟩,Z1546,Z2367,Z3158⟩⟩,⟨⟨⟨Z88,Z3425,Z88,Z88⟩,⟨(R Z1051 u69 69),Z3986,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1812,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3620,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1215 u84 84) u96 96),Z4067,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,Z2011,(R Z2698 u84 84)⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,⟨(R Z1450 u61 61),Z4131,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2240 44),Z2862⟩,⟨⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1584 u96 96),Z2388,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3501,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u108 108),(R Z2615 u59 59)⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨(R Z1293 u58 58),Z4083,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2061,Z2782⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1492,Z4147,Z1492,Z1492⟩,(R Z2302 u61 61),Z2902⟩,⟨⟨Z870,Z3933,Z870,Z870⟩,(R u65 Z1673 65),Z2416,Z3298⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1124 7),(R (R Z4035 u84 84) u96 96),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u76 Z506 76),Z3725,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1347 u59 59),(R Z4099 u96 96),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u44 Z2128 44),Z2806⟩,⟨⟨(R u7 Z700 7),Z3874,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1528 u96 96),Z4163,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2341,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z913,Z3952,Z913,Z913⟩,Z1731,(R u44 Z2440 44),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z3957,Z935,Z935⟩,Z1743,Z2463⟩,⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1139 71),(R Z4040 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2654⟩,⟨⟨Z519,Z3735,Z519,Z519⟩,⟨Z1365,Z4104,Z1365,Z1365⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2815⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2351,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z3973,Z973,Z973⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3602,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1174,Z4056,Z1174,Z1174⟩,(R u71 Z1988 71),Z2676⟩,⟨⟨Z583,Z3774,Z583,Z583⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,(R (R Z2221 u108 108) u123 123),Z2844⟩,⟨⟨(R u76 Z772 76),(R Z3906 u84 84),(R u76 Z772 76),(R u76 Z772 76)⟩,Z1553,Z2374,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,Z1826,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3635,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1229 57),(R Z4072 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2025,Z2764⟩,⟨⟨(R u6 Z638 6),Z3818,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u125 Z1458 125),Z4136,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u44 (R Z2249 u12 12) 44),Z2882⟩,⟨⟨Z845,Z3922,Z845,Z845⟩,(R Z1610 u64 64),Z2398,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1099 70),Z4007,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1876 u5 5) u53 53),Z2627⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2790⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1499,Z4152,Z1499,Z1499⟩,(R u125 Z2322 125),Z2909⟩,⟨⟨(R Z892 u84 84),Z3938,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1701,Z2425,(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u84 84),Z3961,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1749,Z2470⟩,⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1148 71),(R Z4044 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u76 Z556 76),Z3746,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1373 u123 123),(R Z4108 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2169 u108 108) u122 122),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1538,Z2357,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z3977,Z977,Z977⟩,Z1798,Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1184,Z4060,Z1184,Z1184⟩,(R u71 Z1997 71),Z2684⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,⟨Z1405,Z4124,Z1405,Z1405⟩,(R u44 Z2226 44),Z2850⟩,⟨⟨(R u1 Z798 1),Z3910,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1573,Z2379,(R u125 Z3187 125)⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1832,(R Z2593 u122 122)⟩,⟨⟨Z431,Z3651,Z431,Z431⟩,⟨(R u57 Z1235 57),Z4076,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2042,Z2768⟩,⟨⟨(R u6 Z647 6),Z3825,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1484,Z4140,Z1484,Z1484⟩,Z2281,Z2887⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1640,Z2409,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1105,Z4011,Z1105,Z1105⟩,(R u6 Z1909 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z493,Z3708,Z493,Z493⟩,⟨Z1333,(R Z4092 u96 96),Z1333,Z1333⟩,Z2086,Z2794⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,Z2331,(R u57 Z2927 57)⟩,⟨⟨Z898,(R Z3945 u84 84),Z898,Z898⟩,Z1715,Z2432,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1763,(R Z2482 u108 108)⟩,⟨⟨(R u71 Z310 71),Z3581,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R u76 Z567 76),Z3756,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1377,Z4112,Z1377,Z1377⟩,(R u44 Z2179 44),Z2835⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1543,Z2361,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3418,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,(R u44 Z1804 44),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3616,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1193,(R Z4064 u96 96),Z1193,Z1193⟩,(R u71 Z2003 71),(R Z2695 u84 84)⟩,⟨⟨Z607,Z3787,Z607,Z607⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,(R u44 Z2234 44),Z2858⟩,⟨⟨(R u1 Z806 1),(R Z3914 u96 96),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1581 u96 96),Z2383,Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1846 u108 108),Z2601⟩,⟨⟨(R u76 Z448 76),Z3661,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1277,Z4080,Z1277,Z1277⟩,Z2054,(R Z2777 u53 53)⟩,⟨⟨(R u6 Z653 6),Z3829,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1488,Z4144,Z1488,Z1488⟩,(R Z2299 u61 61),Z2896⟩,⟨⟨Z863,(R Z3930 u53 53),Z863,Z863⟩,(R u1 Z1659 1),Z2413,Z3291⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1118 7),(R Z4032 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z501 76),Z3719,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1344 u59 59),(R Z4096 u96 96),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2122,Z2801⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1517,(R Z4160 u53 53),Z1517,Z1517⟩,Z2336,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z905,Z3949,Z905,Z905⟩,Z1725,(R u44 Z2436 44),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,(R Z3969 u53 53),Z964,Z964⟩,Z1775,(R Z2486 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1167,Z4052,Z1167,Z1167⟩,(R u7 Z1976 7),Z2666⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3763,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1384,Z4116,Z1384,Z1384⟩,Z2214,Z2839⟩,⟨⟨Z749,Z3900,Z749,Z749⟩,Z1547,Z2368,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z3987,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u44 Z1814 44),Z2579⟩,⟨⟨(R u1 Z386 1),Z3623,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1220 57),Z4068,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2013,(R Z2699 u84 84)⟩,⟨⟨(R Z627 u69 69),Z3810,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1451 u61 61),Z4132,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 (R Z2245 u12 12) 44),Z2863⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u96 96),Z2390,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3505,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u108 108),(R Z2616 u59 59)⟩,⟨⟨Z457,Z3680,Z457,Z457⟩,⟨(R Z1294 u58 58),Z4084,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2063,Z2783⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1493,(R Z4148 u53 53),Z1493,Z1493⟩,(R u125 Z2305 125),Z2903⟩,⟨⟨Z876,Z3934,Z876,Z876⟩,(R u65 Z1679 65),Z2418,Z3301⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3559,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1126 7),(R Z4036 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u76 Z507 76),Z3727,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1348 u59 59),(R Z4100 u96 96),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u44 Z2130 44),Z2811⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1529 u96 96),Z4164,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2343,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z916,(R Z3953 u96 96),Z916,Z916⟩,Z1733,(R u44 Z2442 44),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z3958,Z937,Z937⟩,Z1744,Z2464⟩,⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),(R Z4041 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨Z526,Z3737,Z526,Z526⟩,⟨(R (R Z1370 u89 89) u123 123),Z4105,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2823⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1535,Z2354,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z974,Z3974,Z974,Z974⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3603,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1176,Z4057,Z1176,Z1176⟩,(R u71 Z1991 71),Z2678⟩,⟨⟨Z584,Z3775,Z584,Z584⟩,⟨(R Z1399 u12 12),Z4121,(R Z1399 u12 12),(R Z1399 u12 12)⟩,(R (R Z2222 u105 105) u123 123),Z2845⟩,⟨⟨(R u76 Z778 76),Z3907,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1555,Z2376,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3456,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3641,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1231 57),Z4073,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2028,Z2765⟩,⟨⟨(R u6 Z641 6),Z3820,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1475 u89 89),Z4137,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2276,(R Z2883 u64 64)⟩,⟨⟨Z847,Z3923,Z847,Z847⟩,(R Z1611 u64 64),Z2399,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),Z4008,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,Z2630⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,⟨(R (R Z1320 u89 89) u122 122),Z4089,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2076 57),Z2791⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1500,(R Z4153 u53 53),Z1500,Z1500⟩,(R Z2324 u105 105),Z2910⟩,⟨⟨(R Z894 u84 84),Z3939,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1705,Z2427,(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u84 84),Z3962,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1752,Z2471⟩,⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),(R Z4045 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨(R u76 Z559 76),Z3749,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4109,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2170,(R Z2832 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1539,Z2358,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1799,Z2542⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1186,Z4061,Z1186,Z1186⟩,(R u71 Z1999 71),Z2685⟩,⟨⟨Z599,Z3783,Z599,Z599⟩,⟨(R u76 Z1411 76),Z4125,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u44 Z2228 44),Z2853⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1575,Z2380,Z3198⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3488,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1835,Z2594⟩,⟨⟨Z440,Z3653,Z440,Z440⟩,⟨Z1237,(R Z4077 u96 96),Z1237,Z1237⟩,Z2043,Z2770⟩,⟨⟨(R u6 Z648 6),Z3826,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1485,Z4141,Z1485,Z1485⟩,Z2283,Z2890⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,(R u1 Z1644 1),Z2410,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4012,Z1110,Z1110⟩,(R u6 Z1912 6),(R Z2643 u113 113)⟩,⟨⟨(R Z495 u12 12),Z3710,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1336,(R Z4093 u96 96),Z1336,Z1336⟩,Z2117,Z2796⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,Z2332,(R u57 Z2928 57)⟩,⟨⟨Z900,(R Z3946 u84 84),Z900,Z900⟩,Z1716,Z2433,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z3966,Z953,Z953⟩,Z1768,(R Z2483 u108 108)⟩,⟨⟨(R u71 Z311 71),Z3582,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),Z2663⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3757,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1379,Z4113,Z1379,Z1379⟩,Z2181,Z2836⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1544,Z2362,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3422,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,Z1806,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3617,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4065,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u71 Z2004 71),(R Z2696 u84 84)⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,⟨Z1434,Z4129,Z1434,Z1434⟩,(R u44 Z2235 44),Z2859⟩,⟨⟨(R u1 Z808 1),Z3915,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1582 u96 96),Z2385,Z3231⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1847 u108 108),Z2607⟩,⟨⟨(R u76 Z450 76),Z3663,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R Z1291 u58 58),Z4081,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2059,Z2780⟩,⟨⟨Z656,Z3830,Z656,Z656⟩,⟨Z1490,Z4145,Z1490,Z1490⟩,(R Z2300 u61 61),Z2897⟩,⟨⟨Z866,Z3931,Z866,Z866⟩,Z1661,Z2414,Z3295⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1120 7),(R Z4033 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u76 Z503 76),Z3721,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R Z1345 u59 59),(R (R Z4097 u53 53) u96 96),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2124,Z2803⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1525,(R Z4161 u53 53),Z1525,Z1525⟩,Z2337,Z3096⟩,⟨⟨Z907,Z3950,Z907,Z907⟩,Z1727,Z2437,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z3970 u53 53),Z966,Z966⟩,Z1777,(R Z2487 u108 108)⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨Z1168,Z4053,Z1168,Z1168⟩,(R u7 Z1977 7),Z2667⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3765,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1386,Z4117,Z1386,Z1386⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2840⟩,⟨⟨Z755,Z3901,Z755,Z755⟩,Z1549,Z2369,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),Z3988,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u44 Z1817 44),Z2580⟩,⟨⟨Z391,Z3627,Z391,Z391⟩,⟨(R u57 Z1223 57),Z4069,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2017,(R u125 Z2728 125)⟩,⟨⟨(R Z628 u69 69),Z3811,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1452 u61 61),Z4133,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 (R Z2246 u12 12) 44),Z2866⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2392,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3506,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1854,(R Z2618 u59 59)⟩,⟨⟨(R u76 Z459 76),Z3689,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1295 u58 58),(R Z4085 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u57 Z2067 57),Z2784⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1494,Z4149,Z1494,Z1494⟩,(R u125 Z2312 125),Z2906⟩,⟨⟨Z878,Z3935,Z878,Z878⟩,(R (R Z1687 u105 105) u113 113),Z2419,Z3302⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3563,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1127 7),(R Z4037 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨(R u76 Z510 76),Z3729,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1353,(R Z4101 u96 96),Z1353,Z1353⟩,(R u44 Z2132 44),Z2812⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1530 u96 96),Z4165,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2345,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z919,(R Z3954 u96 96),Z919,Z919⟩,Z1736,(R u44 Z2448 44),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z3959,Z939,Z939⟩,Z1745,Z2465⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),(R Z4042 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u76 Z554 76),Z3742,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4106,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2824⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1536,Z2355,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z35,Z3405,Z35,Z35⟩,⟨Z975,Z3975,Z975,Z975⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3608,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1178,(R Z4058 u53 53),Z1178,Z1178⟩,(R u71 Z1993 71),Z2679⟩,⟨⟨Z587,Z3776,Z587,Z587⟩,⟨(R Z1400 u12 12),Z4122,(R Z1400 u12 12),(R Z1400 u12 12)⟩,(R u44 Z2224 44),Z2847⟩,⟨⟨(R Z789 u96 96),Z3908,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1571,Z2377,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,⟨(R u57 Z1232 57),Z4074,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2033,Z2766⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1481,Z4138,Z1481,Z1481⟩,Z2277,(R Z2884 u64 64)⟩,⟨⟨Z849,Z3924,Z849,Z849⟩,(R Z1612 u64 64),Z2401,Z3245⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1102 70),Z4009,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z474,Z3703,Z474,Z474⟩,⟨(R Z1321 u122 122),(R Z4090 u96 96),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2081 57),Z2792⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1502,Z4154,Z1502,Z1502⟩,Z2329,Z2911⟩,⟨⟨(R Z895 u84 84),Z3941,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1707,Z2429,(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z948 u84 84),Z3963,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1754,Z2475⟩,⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),(R Z4046 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨(R u76 Z564 76),Z3752,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1375,Z4110,Z1375,Z1375⟩,(R u44 Z2175 44),Z2833⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1540,Z2359,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z3981 u84 84),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1800,Z2548⟩,⟨⟨(R u1 Z370 1),Z3614,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1187,Z4062,Z1187,Z1187⟩,(R u71 Z2000 71),Z2687⟩,⟨⟨(R Z601 u5 5),Z3784,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u76 Z1417 76),Z4126,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u44 Z2229 44),Z2854⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1578,Z2381,Z3200⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3489,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2595⟩,⟨⟨(R Z442 u12 12),Z3654,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1269,Z4078,Z1269,Z1269⟩,Z2045,Z2771⟩,⟨⟨(R u6 Z650 6),Z3827,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1486,(R Z4142 u53 53),Z1486,Z1486⟩,Z2289,Z2891⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,(R u1 Z1647 1),Z2411,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1113 7),Z4013,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z496 u12 12),Z3716,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1339,(R Z4094 u96 96),Z1339,Z1339⟩,(R u44 Z2119 44),Z2797⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1514,(R Z4158 u53 53),Z1514,Z1514⟩,Z2333,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z902,Z3947,Z902,Z902⟩,Z1721,Z2434,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z955,Z3967,Z955,Z955⟩,Z1769,(R Z2484 u108 108)⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,(R Z4050 u96 96),Z1158,Z1158⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3761,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1380,Z4114,Z1380,Z1380⟩,Z2188,Z2837⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1545,Z2366,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,(R u44 Z1810 44),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3619,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1214 u84 84) u96 96),Z4066,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z2005,(R Z2697 u84 84)⟩,⟨⟨Z618,Z3791,Z618,Z618⟩,⟨Z1440,Z4130,Z1440,Z1440⟩,(R u44 Z2237 44),Z2860⟩,⟨⟨(R u1 Z809 1),Z3916,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1583 u96 96),Z2386,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3500,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u108 108),Z2613⟩,⟨⟨(R u76 Z451 76),Z3665,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R Z1292 u58 58),Z4082,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2060,Z2781⟩,⟨⟨(R u70 Z661 70),Z3832,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1491,Z4146,Z1491,Z1491⟩,(R Z2301 u61 61),Z2899⟩,⟨⟨Z868,Z3932,Z868,Z868⟩,(R u65 Z1670 65),Z2415,Z3296⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3548,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1122 7),(R Z4034 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1923 6),Z2648⟩,⟨⟨(R u76 Z504 76),Z3722,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1346 u59 59),(R Z4098 u96 96),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2126,Z2804⟩,⟨⟨(R u7 Z697 7),Z3873,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1526,Z4162,Z1526,Z1526⟩,Z2339,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z911,Z3951,Z911,Z911⟩,Z1730,Z2439,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z3971,Z969,Z969⟩,Z1778,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,(R u7 Z1978 7),Z2674⟩,⟨⟨Z580,Z3771,Z580,Z580⟩,⟨Z1388,(R Z4118 u53 53),Z1388,Z1388⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2841⟩,⟨⟨(R Z760 u12 12),Z3902,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1550,Z2371,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1055 u69 69),(R Z3989 u96 96),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u44 Z1819 44),Z2583⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1225 57),Z4070,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2019,(R Z2749 u113 113)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,⟨(R Z1453 u61 61),Z4134,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 (R Z2247 u12 12) 44),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3920,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1590,Z2394,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),(R Z4005 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1857,(R Z2619 u59 59)⟩,⟨⟨(R u76 Z460 76),Z3690,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4086,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2785⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1496,Z4150,Z1496,Z1496⟩,(R u125 Z2316 125),Z2907⟩,⟨⟨Z880,Z3936,Z880,Z880⟩,Z1693,Z2420,Z3304⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3564,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1129 7),(R Z4038 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2652⟩,⟨⟨Z513,Z3730,Z513,Z513⟩,⟨Z1354,Z4102,Z1354,Z1354⟩,(R Z2142 u58 58),Z2813⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1531 u96 96),Z4166,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2346,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z921,Z3955,Z921,Z921⟩,Z1741,(R u44 Z2453 44),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
